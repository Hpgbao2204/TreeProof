package treeproof

import (
	"fmt"
	"math/big"
	"time"

	"github.com/consensys/gnark-crypto/ecc/bn254/fr"
)

// The deviation catalogue. Every case has an identifier that the paper's
// appendix table uses, the attack of the problem statement it instantiates, the
// layer at which it must be stopped, and the outcome that counts as a pass.
//
//	P  prover side: the deviating witness does not satisfy the step relation,
//	   so the Groth16 prover cannot produce a proof from it
//	V  verifier side: an honest proof is checked against a modified statement
//	   and the pairing check fails
//	S  protocol side: the verifier state machine (bulletin order, deadlines,
//	   own state, checkpoints) rejects or halts
//	O  out of scope: deviations the protocol is not meant to stop; they are
//	   listed to show where the guarantee ends
type Case struct {
	ID, Threat, Desc string
	Layer            string
	Expect           string
	run              func(k *Keys) (observed, detail string, err error)
}

// Result is the outcome of one case.
type Result struct {
	Case
	Observed, Detail string
	Pass             bool
	Ms               float64
}

// Run executes the case with keys for its parameters.
func (c Case) Run(k *Keys) Result {
	t0 := time.Now()
	obs, det, err := c.run(k)
	r := Result{Case: c, Observed: obs, Detail: det, Ms: float64(time.Since(t0).Microseconds()) / 1000}
	if err != nil {
		r.Observed, r.Detail = "error", err.Error()
	}
	r.Pass = err == nil && obs == c.Expect
	return r
}

// AttackWitness produces an honest witness at step t = 7 = 111b, where the
// slots 1 and 2 hold reused nodes.
func AttackWitness(p Params) Witness { return attackWitnessAt(p, 7) }

func attackWitnessAt(p Params, t int) Witness {
	c := NewCurator(p)
	var w Witness
	for step := 1; step <= t; step++ {
		w = c.Step(NewBatch(p.B, 1+step%3), RandBeacon())
	}
	return w
}

func ptr(e fr.Element) *fr.Element { return &e }

// topSlot returns a slot above nu(t) that is live, i.e. a reused node.
func topSlot(w *Witness) int {
	for i := len(w.ANew) - 1; i > Nu(w.St.T); i-- {
		if (w.St.T>>uint(i))&1 == 1 {
			return i
		}
	}
	return len(w.ANew) - 1
}

func recommit(w *Witness) { w.St.SNext = StateDigest(w.St.T, w.ANew, w.ENew, w.ZNew) }

// signBit returns the sign bit b of the noise of the witness' step.
func signBit(w *Witness) int64 {
	u := HD(DomPRF, w.K, w.St.Beta, feUint(w.St.T))
	var ub big.Int
	u.BigInt(&ub)
	return int64(ub.Bit(0))
}

// setNoise rewrites the new noise term of the witness to e and makes the public
// output and the committed state consistent with it, so that only the sampler
// constraints can reject the witness.
func setNoise(w *Witness, e int64) {
	nu := Nu(w.St.T)
	w.St.Y += e - w.ENew[nu]
	w.ENew[nu], w.Noise = e, e
	recommit(w)
}

// tamper is the magnitude a cheating prover supplies to the sampler, or nil.
type tamper = func(m int64, tau int) int64

func proverCase(id, threat, desc string, t int, mutate func(w *Witness, p Params) tamper) Case {
	return Case{ID: id, Threat: threat, Desc: desc, Layer: "P", Expect: "no proof", run: func(k *Keys) (string, string, error) {
		w := attackWitnessAt(k.P, t)
		hook := mutate(&w, k.P)
		var err error
		prove := func() { _, err = k.Prove(w.Assign(k.P)) }
		if hook != nil {
			WithSamplerTamper(hook, prove)
		} else {
			prove()
		}
		if err != nil {
			return "no proof", "prover: constraint system not satisfied", nil
		}
		return "proof", "a proof was produced", nil
	}}
}

func samplerCase(id, desc string, target func(m int64, tau int) int64) Case {
	return proverCase(id, "Grind", desc, 7, func(w *Witness, p Params) tamper {
		m := w.Noise
		if m < 0 {
			m = -m
		}
		m2 := target(m, p.Tau())
		setNoise(w, (1-2*signBit(w))*m2)
		return target
	})
}

func verifierCase(id, threat, desc string, mutate func(st *Statement, k *Keys) (keysForCheck *Keys, err error)) Case {
	return Case{ID: id, Threat: threat, Desc: desc, Layer: "V", Expect: "rejected", run: func(k *Keys) (string, string, error) {
		w := AttackWitness(k.P)
		proof, err := k.Prove(w.Assign(k.P))
		if err != nil {
			return "", "", fmt.Errorf("honest proof failed: %w", err)
		}
		if VerifyStatement(k.VK, w.St, proof) != nil {
			return "", "", fmt.Errorf("honest proof does not verify")
		}
		st := w.St
		kc, err := mutate(&st, k)
		if err != nil {
			return "", "", err
		}
		if kc == nil {
			kc = k
		}
		if VerifyStatement(kc.VK, st, proof) != nil {
			return "rejected", "verifier: pairing check fails", nil
		}
		return "accepted", "proof verified against the modified statement", nil
	}}
}

// ---------- protocol-level harness ----------

type stream struct {
	k   *Keys
	sch Schedule
	bul *Bulletin
	bcn *Beacon
	cur *Curator
	ver *Verifier
}

func newStream(k *Keys) *stream {
	s := &stream{k: k, sch: DefaultSchedule(), bul: NewBulletin(), bcn: NewBeacon(), cur: NewCurator(k.P)}
	s.ver = NewVerifier(k.VK, s.cur.Ck, k.P, s.sch, s.bul, s.bcn)
	return s
}

// commit posts the root of b for the next step and lets the beacon publish
// that step's round `delay` seconds after its nominal time.
func (s *stream) commit(b Batch, delay int64) (uint64, fr.Element) {
	t := s.cur.T + 1
	s.bul.PostRoot(t, b.Root(), s.sch.Tau(t)-10)
	return t, s.bcn.Publish(t, s.sch.Nominal(t)+delay)
}

// prove runs the curator's step on b and returns the release it would post.
func (s *stream) prove(b Batch, beta fr.Element) (Release, Witness, error) {
	w := s.cur.Step(b, beta)
	proof, err := s.k.Prove(w.Assign(s.k.P))
	if err != nil {
		return Release{}, w, err
	}
	at := s.bcn.Rounds[w.St.T].Time + 5
	return Release{T: w.St.T, Y: w.St.Y, SNext: w.St.SNext, Proof: proof, Time: at}, w, nil
}

// honest runs n complete steps and fails if any is not accepted.
func (s *stream) honest(n int) error {
	for i := 0; i < n; i++ {
		b := NewBatch(s.k.P.B, 1+int(s.cur.T)%3)
		_, beta := s.commit(b, 0)
		r, _, err := s.prove(b, beta)
		if err != nil {
			return err
		}
		if o, why := s.ver.Process(r); o != Accepted {
			return fmt.Errorf("honest step %d: %s (%s)", r.T, o, why)
		}
	}
	return nil
}

func protocolCase(id, threat, desc, expect string, run func(s *stream) (string, string, error)) Case {
	return Case{ID: id, Threat: threat, Desc: desc, Layer: "S", Expect: expect, run: func(k *Keys) (string, string, error) {
		s := newStream(k)
		if err := s.honest(3); err != nil {
			return "", "", err
		}
		return run(s)
	}}
}

func scopeCase(id, desc, expect string, run func(s *stream) (string, string, error)) Case {
	c := protocolCase(id, "Scope", desc, expect, run)
	c.Layer = "O"
	return c
}

// Catalogue returns every deviation in the order of the appendix table.
func Catalogue() []Case {
	one := fr.One()
	return []Case{
		// ---------- prover side ----------
		proverCase("P1", "Re-roll", "fresh noise for a reused node", 7, func(w *Witness, p Params) tamper {
			i := topSlot(w)
			w.ENew[i]++
			recommit(w)
			return nil
		}),
		proverCase("P2", "Re-roll", "open S_{t-1} with other noise", 7, func(w *Witness, p Params) tamper { w.E[topSlot(w)]++; return nil }),
		proverCase("P3", "Rewrite", "flip a committed record", 7, func(w *Witness, p Params) tamper { w.Batch.Flag[0] ^= 1; return nil }),
		proverCase("P4", "Rewrite", "change an absorbed partial sum", 7, func(w *Witness, p Params) tamper {
			i := topSlot(w)
			w.ANew[i] += 5
			recommit(w)
			return nil
		}),
		proverCase("P5", "Rewrite", "keep a closed slot instead of resetting it (t=8)", 8, func(w *Witness, p Params) tamper {
			w.ANew[0], w.ENew[0] = w.A[0], w.E[0]
			recommit(w)
			return nil
		}),
		proverCase("P6", "Grind", "noise not equal to Samp(F_k(beta_t,t))", 7, func(w *Witness, p Params) tamper {
			setNoise(w, w.ENew[Nu(w.St.T)]+3)
			return nil
		}),
		proverCase("P7", "Grind", "another beacon value in the statement", 7, func(w *Witness, p Params) tamper { w.St.Beta.Add(&w.St.Beta, ptr(one)); return nil }),
		proverCase("P8", "Grind", "another key than the committed one", 7, func(w *Witness, p Params) tamper { w.K.Add(&w.K, ptr(one)); return nil }),
		samplerCase("P9", "sampler: magnitude m+1", func(m int64, tau int) int64 { return m + 1 }),
		samplerCase("P10", "sampler: magnitude m-1", func(m int64, tau int) int64 { return m - 1 }),
		samplerCase("P11", "sampler: index outside the table (m=tau+1)", func(m int64, tau int) int64 { return int64(tau) + 1 }),
		proverCase("P12", "Skip", "step index t+1", 7, func(w *Witness, p Params) tamper { w.St.T++; return nil }),
		proverCase("P13", "Fork", "previous digest of another history", 7, func(w *Witness, p Params) tamper { w.St.SPrev.Add(&w.St.SPrev, ptr(one)); return nil }),
		proverCase("P14", "Bias", "shifted output y_t", 7, func(w *Witness, p Params) tamper { w.St.Y++; return nil }),

		// ---------- verifier side ----------
		verifierCase("V1", "Fork", "verifier's own S* differs", func(st *Statement, k *Keys) (*Keys, error) { st.SPrev.Add(&st.SPrev, &one); return nil, nil }),
		verifierCase("V2", "Skip", "another step index", func(st *Statement, k *Keys) (*Keys, error) { st.T++; return nil, nil }),
		verifierCase("V3", "Grind", "the real beacon value differs", func(st *Statement, k *Keys) (*Keys, error) { st.Beta.Add(&st.Beta, &one); return nil, nil }),
		verifierCase("V4", "Rewrite", "another batch root", func(st *Statement, k *Keys) (*Keys, error) { st.R.Add(&st.R, &one); return nil, nil }),
		verifierCase("V5", "Bias", "shifted output", func(st *Statement, k *Keys) (*Keys, error) { st.Y++; return nil, nil }),
		verifierCase("V6", "Grind", "another key commitment", func(st *Statement, k *Keys) (*Keys, error) { st.Ck.Add(&st.Ck, &one); return nil, nil }),
		verifierCase("V7", "Fork", "S_{t-1} and S_t swapped in the public input", func(st *Statement, k *Keys) (*Keys, error) {
			st.SPrev, st.SNext = st.SNext, st.SPrev
			return nil, nil
		}),
		verifierCase("V8", "Setup", "verification key of an independent setup", func(st *Statement, k *Keys) (*Keys, error) { return Setup(k.P) }),

		// ---------- protocol side ----------
		protocolCase("S1", "Grind", "batch root posted after tau_t", "rejected", func(s *stream) (string, string, error) {
			b := NewBatch(s.k.P.B, 2)
			t := s.cur.T + 1
			beta := s.bcn.Publish(t, s.sch.Nominal(t))
			s.bul.PostRoot(t, b.Root(), s.sch.Nominal(t)+1) // after the beacon
			r, _, err := s.prove(b, beta)
			if err != nil {
				return "", "", err
			}
			o, why := s.ver.Process(r)
			return o.String(), why, nil
		}),
		protocolCase("S2", "Grind", "release after the deadline, then a valid next step", "halted", func(s *stream) (string, string, error) {
			b := NewBatch(s.k.P.B, 2)
			_, beta := s.commit(b, 0)
			r, _, err := s.prove(b, beta)
			if err != nil {
				return "", "", err
			}
			r.Time += s.sch.Grace + 1
			o1, _ := s.ver.Process(r)
			b2 := NewBatch(s.k.P.B, 1)
			_, beta2 := s.commit(b2, 0)
			r2, _, err := s.prove(b2, beta2)
			if err != nil {
				return "", "", err
			}
			o2, why := s.ver.Process(r2)
			if o1 != Halted {
				return o1.String(), "late release was not refused", nil
			}
			return o2.String(), why, nil
		}),
		protocolCase("S3", "Re-roll", "second release for an accepted step", "rejected", func(s *stream) (string, string, error) {
			snap := s.cur.Marshal()
			b := NewBatch(s.k.P.B, 2)
			_, beta := s.commit(b, 0)
			r, _, err := s.prove(b, beta)
			if err != nil {
				return "", "", err
			}
			if o, why := s.ver.Process(r); o != Accepted {
				return o.String(), why, nil
			}
			// the curator restores its state and proves the same step again
			c2, err := UnmarshalCurator(s.k.P, snap)
			if err != nil {
				return "", "", err
			}
			s.cur = c2
			r2, _, err := s.prove(b, beta)
			if err != nil {
				return "", "", err
			}
			o, why := s.ver.Process(r2)
			return o.String(), fmt.Sprintf("%s; second value equal to the first: %v", why, r2.Y == r.Y), nil
		}),
		protocolCase("S4", "Grind", "release computed with a beacon value other than the round", "rejected", func(s *stream) (string, string, error) {
			b := NewBatch(s.k.P.B, 2)
			s.commit(b, 0)
			r, _, err := s.prove(b, RandBeacon())
			if err != nil {
				return "", "", err
			}
			o, why := s.ver.Process(r)
			return o.String(), why, nil
		}),
		protocolCase("S5", "Fork", "late verifier from a stale, then the correct checkpoint", "rejected, accepted", func(s *stream) (string, string, error) {
			staleT, staleS := s.ver.T-1, fr.One()
			goodT, goodS := s.ver.T, s.ver.S
			b := NewBatch(s.k.P.B, 2)
			_, beta := s.commit(b, 0)
			r, _, err := s.prove(b, beta)
			if err != nil {
				return "", "", err
			}
			stale := FromCheckpoint(s.k.VK, s.cur.Ck, staleT+1, staleS, s.sch, s.bul, s.bcn)
			good := FromCheckpoint(s.k.VK, s.cur.Ck, goodT, goodS, s.sch, s.bul, s.bcn)
			o1, _ := stale.Process(r)
			o2, why := good.Process(r)
			return o1.String() + ", " + o2.String(), why, nil
		}),
		protocolCase("S6", "Grind", "curator re-commits to a fresh key mid-stream", "rejected", func(s *stream) (string, string, error) {
			fresh := NewCurator(s.k.P)
			s.cur.K, s.cur.RK, s.cur.Ck = fresh.K, fresh.RK, fresh.Ck
			b := NewBatch(s.k.P.B, 2)
			_, beta := s.commit(b, 0)
			r, _, err := s.prove(b, beta)
			if err != nil {
				return "", "", err
			}
			o, why := s.ver.Process(r)
			return o.String(), why, nil
		}),
		protocolCase("S7", "Abort", "withhold a release after seeing its noise, publish it late", "halted", func(s *stream) (string, string, error) {
			b := NewBatch(s.k.P.B, 2)
			t, beta := s.commit(b, 0)
			r, _, err := s.prove(b, beta)
			if err != nil {
				return "", "", err
			}
			dl, _ := s.ver.Deadline(t)
			s.ver.Expire(dl + 1) // the verifier's clock passes the deadline
			r.Time = dl + 2
			o, why := s.ver.Process(r)
			return o.String(), why, nil
		}),
		protocolCase("S8", "Grind", "release posted before the beacon round", "rejected", func(s *stream) (string, string, error) {
			b := NewBatch(s.k.P.B, 2)
			_, beta := s.commit(b, 0)
			r, _, err := s.prove(b, beta)
			if err != nil {
				return "", "", err
			}
			r.Time = s.bcn.Rounds[r.T].Time - 1
			o, why := s.ver.Process(r)
			return o.String(), why, nil
		}),
		protocolCase("S9", "Recovery", "crash between commitment and release, restart from disk", "accepted", func(s *stream) (string, string, error) {
			disk := s.cur.Marshal()
			b := NewBatch(s.k.P.B, 2)
			_, beta := s.commit(b, 0)
			ref, err := UnmarshalCurator(s.k.P, disk)
			if err != nil {
				return "", "", err
			}
			want := ref.Step(b, beta).St.Y
			s.cur = nil // crash: the process and its memory are gone
			c, err := UnmarshalCurator(s.k.P, disk)
			if err != nil {
				return "", "", err
			}
			s.cur = c
			r, _, err := s.prove(b, beta)
			if err != nil {
				return "", "", err
			}
			r.Time += s.sch.Grace / 2
			o, why := s.ver.Process(r)
			return o.String(), fmt.Sprintf("%s; value equal to an uninterrupted run: %v", why, r.Y == want), nil
		}),
		protocolCase("S10", "Recovery", "beacon round published three periods late", "accepted", func(s *stream) (string, string, error) {
			b := NewBatch(s.k.P.B, 2)
			_, beta := s.commit(b, 3*s.sch.Period)
			r, _, err := s.prove(b, beta)
			if err != nil {
				return "", "", err
			}
			o, why := s.ver.Process(r)
			return o.String(), why, nil
		}),

		// ---------- out of scope ----------
		scopeCase("O1", "fabricated record in a committed batch", "accepted", func(s *stream) (string, string, error) {
			b := NewBatch(s.k.P.B, 1)
			b.Flag[s.k.P.B-1] = 1 // a record nobody submitted
			_, beta := s.commit(b, 0)
			r, _, err := s.prove(b, beta)
			if err != nil {
				return "", "", err
			}
			o, _ := s.ver.Process(r)
			return o.String(), "the proof certifies the committed batch, not its origin", nil
		}),
		scopeCase("O2", "one user contributes two flagged records", "accepted", func(s *stream) (string, string, error) {
			b := NewBatch(s.k.P.B, 2)
			b.ID[1] = b.ID[0]
			_, beta := s.commit(b, 0)
			r, _, err := s.prove(b, beta)
			if err != nil {
				return "", "", err
			}
			o, _ := s.ver.Process(r)
			return o.String(), "contribution bounds belong to the ingestion layer", nil
		}),
		scopeCase("O3", "a submitted record is dropped from the batch", "accepted, receipt fails", func(s *stream) (string, string, error) {
			submitted := NewBatch(s.k.P.B, 2)
			leaf, path := submitted.MerklePath(0)
			b := submitted
			b.ID = append([]fr.Element{}, submitted.ID...)
			b.ID[0] = RandFe() // the curator replaces the user's record
			_, beta := s.commit(b, 0)
			r, _, err := s.prove(b, beta)
			if err != nil {
				return "", "", err
			}
			o, _ := s.ver.Process(r)
			rec := "receipt ok"
			if !VerifyPath(s.bul.Roots[r.T].V, leaf, 0, path) {
				rec = "receipt fails"
			}
			return o.String() + ", " + rec, "dropping is visible to the user who holds the receipt", nil
		}),
	}
}
