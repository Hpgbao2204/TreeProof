package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"math"
	mrand "math/rand/v2"
	"runtime"
	"runtime/debug"
	"time"

	"github.com/consensys/gnark-crypto/ecc/bn254/fr"
	"github.com/consensys/gnark-crypto/ecc/bn254/fr/poseidon2"

	tp "treeproof/treeproof"
)

// ---------- selective abort ----------

// expAbort measures what a curator obtains by refusing to publish after it has
// seen the noise. It uses the real sampler and PRF at the calibrated scale of
// the full-stream experiment. No proofs are needed: by conformance an accepted
// release equals the value computed here.
func expAbort() {
	p := tp.DefaultParams()
	p.Sigma = *yearSigma
	trials := 200000
	yearTrials := 400
	if *quick {
		trials, yearTrials = 20000, 20
	}
	var rows []row
	add := func(strategy, event string, n, completed, evIdeal, evCompleted int, meanAbortStep float64) {
		vs := float64(completed) / float64(n)
		pIdeal := float64(evIdeal) / float64(n)
		pCond := 0.0
		if completed > 0 {
			pCond = float64(evCompleted) / float64(completed)
		}
		joint := float64(evCompleted) / float64(n)
		bound, cond := "n/a", "n/a" // undefined when no stream completed
		if completed > 0 {
			bound, cond = f(math.Min(1, pIdeal/vs)), f(pCond)
		}
		rows = append(rows, row{"strategy": strategy, "event": event, "trials": d(n), "completion": f(vs),
			"pr_event_ideal": f(pIdeal), "pr_event_and_completed": f(joint), "pr_event_given_completed": cond,
			"bound_pideal_over_completion": bound, "tv_given_completed": f(1 - vs), "mean_abort_step": f(meanAbortStep)})
		fmt.Printf("  %-40s completion %.4f  Pr[E]=%.4f  Pr[E and done]=%.4f  Pr[E|done]=%s  bound %s\n", strategy, vs, pIdeal, joint, cond, bound)
	}

	// (a) T = 1: publish only if the noise is positive
	pos, done := 0, 0
	for i := 0; i < trials; i++ {
		c := tp.NewCurator(p)
		e := c.Noise(tp.RandBeacon(), 1)
		if e > 0 {
			pos++
			done++
		}
	}
	add("publish only if E_1 > 0", "E_1 > 0", trials, done, pos, done, 1)

	// (b) T = 1: honest curator, for reference
	pos = 0
	for i := 0; i < trials; i++ {
		c := tp.NewCurator(p)
		if c.Noise(tp.RandBeacon(), 1) > 0 {
			pos++
		}
	}
	add("honest", "E_1 > 0", trials, trials, pos, pos, 0)

	// (c) one year: abort at the first release whose error is below -2 sigma sqrt(wt)
	// (a curator that never wants to visibly over-state a drop)
	// (d) one year: complete only if the final error is non-negative
	T := *yearT
	if *quick {
		T = 512
	}
	doneC, evIdealC, evDoneC := 0, 0, 0
	doneD, evIdealD, evDoneD := 0, 0, 0
	var abortSum float64
	aborts := 0
	for i := 0; i < yearTrials; i++ {
		c := tp.NewCurator(p)
		noise := make([]int64, T+1)
		aborted := 0
		allAbove := true
		var final int64
		for t := 1; t <= T; t++ {
			noise[t] = c.Noise(tp.RandBeacon(), uint64(t))
			var err int64
			wt := 0
			for s := t; s > 0; s -= s & -s {
				err += noise[s]
				wt++
			}
			if float64(err) < -2*p.Sigma*math.Sqrt(float64(wt)) {
				allAbove = false
				if aborted == 0 {
					aborted = t
				}
			}
			final = err
		}
		if allAbove {
			evIdealC++
			doneC++
			evDoneC++
		} else {
			abortSum += float64(aborted)
			aborts++
		}
		if final >= 0 {
			evIdealD++
			doneD++
			evDoneD++
		}
	}
	mean := 0.0
	if aborts > 0 {
		mean = abortSum / float64(aborts)
	}
	add("abort at first error < -2 sigma sqrt(wt)", "all errors >= -2 sigma sqrt(wt)", yearTrials, doneC, evIdealC, evDoneC, mean)
	add("complete only if final error >= 0", "y_T - X_T >= 0", yearTrials, doneD, evIdealD, evDoneD, float64(T))
	writeCSV("abort.csv", []string{"strategy", "event", "trials", "completion", "pr_event_ideal", "pr_event_and_completed", "pr_event_given_completed",
		"bound_pideal_over_completion", "tv_given_completed", "mean_abort_step"}, rows)
}

// ---------- fault injection ----------

// expFaults runs a stream with real proofs at the default parameters and
// injects operational faults at random steps: a curator crash between the
// commitment and the release (restart from the persisted state), a late beacon
// round, a duplicate release, records that arrive after the commitment
// deadline, and verifiers that join from a checkpoint. At the end a crash that
// outlasts the grace period halts the stream. Every accepted value is compared
// with the reference mechanism on the committed stream.
func expFaults() {
	p := tp.DefaultParams()
	steps := 64
	if *quick {
		p = tp.Params{L: 6, B: 8, Kappa: 64, Sigma: 8, TailMult: 12}
		steps = 16
	}
	k, err := tp.Setup(p)
	must(err)
	sch := tp.DefaultSchedule()
	bul, bcn := tp.NewBulletin(), tp.NewBeacon()
	cur := tp.NewCurator(p)
	ver := tp.NewVerifier(k.VK, cur.Ck, p, sch, bul, bcn)
	rng := mrand.New(mrand.NewPCG(7, 11))
	faults := []string{"none", "crash-restart", "late-beacon", "duplicate", "late-records", "checkpoint-join"}
	var xs, noise []int64
	var rows []row
	carry := 0 // records that missed the previous deadline
	var joiners []*tp.Verifier
	submitted, committed := 0, 0
	for t := uint64(1); t <= uint64(steps); t++ {
		fault := "none"
		if t > 2 {
			if u := rng.Float64(); u >= 0.5 {
				fault = faults[1+int((u-0.5)/0.1)]
			}
		}
		if t == uint64(steps) {
			fault = "crash-beyond-grace"
		}
		arrivals := rng.IntN(p.B/2 + 1)
		submitted += arrivals
		late := 0
		if fault == "late-records" {
			late = 1 + rng.IntN(max(1, arrivals))
			late = min(late, arrivals)
		}
		queue := carry + arrivals - late // records that arrived before tau_t
		ones := min(p.B, queue)
		carry = queue - ones + late // what does not fit, or arrived late, waits for the next batch
		committed += ones
		b := tp.NewBatch(p.B, ones)
		bul.PostRoot(t, b.Root(), sch.Tau(t)-10)
		delay := int64(0)
		if fault == "late-beacon" {
			delay = int64(1+rng.IntN(3)) * sch.Period
		}
		beta := bcn.Publish(t, sch.Nominal(t)+delay)
		pubAt := bcn.Rounds[t].Time + 5

		recoveryMs := 0.0
		crash := fault == "crash-restart" || fault == "crash-beyond-grace"
		t0 := time.Now()
		if crash {
			disk := cur.Marshal()
			cur = nil
			t0 = time.Now()
			cur, err = tp.UnmarshalCurator(p, disk)
			must(err)
			if fault == "crash-restart" {
				pubAt += sch.Grace / 2
			} else {
				pubAt += sch.Grace + 60
			}
		}
		w := cur.Step(b, beta)
		proof, err := k.Prove(w.Assign(p))
		must(err)
		proveMs := float64(time.Since(t0).Microseconds()) / 1000
		if crash {
			recoveryMs = proveMs // restore + witness + proof
		}
		xs, noise = append(xs, w.X), append(noise, w.Noise)
		rel := tp.Release{T: t, Y: w.St.Y, SNext: w.St.SNext, Proof: proof, Time: pubAt}
		o, why := ver.Process(rel)
		extra := ""
		if fault == "duplicate" && o == tp.Accepted {
			o2, _ := ver.Process(rel)
			extra = "second copy " + o2.String()
		}
		for _, j := range joiners {
			if oj, _ := j.Process(rel); oj != o {
				panic(fmt.Sprintf("checkpoint verifier disagrees at step %d", t))
			}
		}
		if fault == "checkpoint-join" && o == tp.Accepted {
			joiners = append(joiners, tp.FromCheckpoint(k.VK, cur.Ck, ver.T, ver.S, sch, bul, bcn))
			extra = fmt.Sprintf("%d verifiers joined so far", len(joiners))
		}
		ref := tp.TreeReference(xs, noise, t)
		rows = append(rows, row{"t": fmt.Sprint(t), "fault": fault, "outcome": o.String(), "reason": why, "extra": extra,
			"matches_reference": fmt.Sprint(ref == w.St.Y), "prove_ms": f(proveMs), "recovery_ms": f(recoveryMs),
			"beacon_delay_s": fmt.Sprint(delay), "late_records": d(late)})
		fmt.Printf("  t=%2d %-18s %-8s %s %s\n", t, fault, o, why, extra)
		if ref != w.St.Y {
			panic("release differs from the reference mechanism")
		}
	}
	fmt.Printf("  records submitted %d, committed %d, still queued %d\n", submitted, committed, carry)
	writeCSV("faults.csv", []string{"t", "fault", "outcome", "reason", "extra", "matches_reference", "prove_ms", "recovery_ms", "beacon_delay_s", "late_records"}, rows)
}

// ---------- keys, dependencies, digests ----------

// expKeys records what an auditor needs to pin the artifact: dependency
// versions, the Poseidon2 instance, the domain IVs, the digest of the compiled
// constraint system and the sizes of the keys.
func expKeys() {
	p := tp.DefaultParams()
	if *quick {
		p = tp.Params{L: 4, B: 4, Kappa: 64, Sigma: 8, TailMult: 12}
	}
	t0 := time.Now()
	k, err := tp.Setup(p)
	must(err)
	setupS := time.Since(t0).Seconds()
	var buf bytes.Buffer
	_, err = k.CS.WriteTo(&buf)
	must(err)
	csDigest := sha256.Sum256(buf.Bytes())
	csBytes := buf.Len()
	buf.Reset()
	_, err = k.PK.WriteTo(&buf)
	must(err)
	pkBytes := buf.Len()
	pkDigest := sha256.Sum256(buf.Bytes())
	buf.Reset()
	_, err = k.VK.WriteTo(&buf)
	must(err)
	vkBytes := buf.Len()
	vkDigest := sha256.Sum256(buf.Bytes())
	bi, _ := debug.ReadBuildInfo()
	mods := map[string]string{}
	if bi != nil {
		for _, m := range bi.Deps {
			mods[m.Path] = m.Version
		}
	}
	pp := poseidon2.GetDefaultParameters()
	rows := []row{
		{"item": "go", "value": runtime.Version()},
		{"item": "github.com/consensys/gnark", "value": mods["github.com/consensys/gnark"]},
		{"item": "github.com/consensys/gnark-crypto", "value": mods["github.com/consensys/gnark-crypto"]},
		{"item": "curve", "value": "BN254 (Groth16 with commitment extension for log-derivative lookups)"},
		{"item": "poseidon2", "value": fmt.Sprintf("width %d, %d full rounds, %d partial rounds, x^5 S-box, Merkle-Damgard over the width-2 compression", pp.Width, pp.NbFullRounds, pp.NbPartialRounds)},
		{"item": "params", "value": fmt.Sprintf("L=%d B=%d kappa=%d sigma=%g tau=%d", p.L, p.B, p.Kappa, p.Sigma, p.Tau())},
		{"item": "constraints", "value": d(k.CS.GetNbConstraints())},
		{"item": "public_inputs", "value": d(k.CS.GetNbPublicVariables() - 1)},
		{"item": "cs_bytes", "value": d(csBytes)},
		{"item": "cs_sha256", "value": hex.EncodeToString(csDigest[:])},
		{"item": "pk_bytes", "value": d(pkBytes)},
		{"item": "vk_bytes", "value": d(vkBytes)},
		{"item": "pk_sha256_this_setup", "value": hex.EncodeToString(pkDigest[:])},
		{"item": "vk_sha256_this_setup", "value": hex.EncodeToString(vkDigest[:])},
		{"item": "setup_s", "value": f(setupS)},
	}
	for dm := tp.Domain(0); dm < tp.DomChunks+1; dm++ {
		iv := tp.DomainIV(dm)
		b := iv.Bytes()
		rows = append(rows, row{"item": "iv_" + tp.DomainName(dm), "value": hex.EncodeToString(b[:8]) + "..."})
	}
	for _, r := range rows {
		fmt.Printf("  %-28s %s\n", r["item"], r["value"])
	}
	writeCSV("keys.csv", []string{"item", "value"}, rows)
	_ = fr.Bytes
}
