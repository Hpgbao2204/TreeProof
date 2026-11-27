package treeproof

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"

	"github.com/consensys/gnark-crypto/ecc"
	"github.com/consensys/gnark-crypto/ecc/bn254/fr"
	"github.com/consensys/gnark/backend/groth16"
	"github.com/consensys/gnark/constraint"
	"github.com/consensys/gnark/frontend"
	"github.com/consensys/gnark/frontend/cs/r1cs"
)

// ---------- public schedule, bulletin and beacon ----------

// Schedule fixes the public timing of a stream (logical seconds). The batch
// root of step t must be on the bulletin before Tau(t) = t*Period; the beacon
// round assigned to step t is due at Tau(t)+Delta; the release of step t must
// appear within Grace of the moment the beacon round was actually published.
// Tying the deadline to the publication of the round, and not to its nominal
// time, makes a late beacon delay a release without giving the curator a
// choice: the value of a round is fixed by its index.
type Schedule struct{ Period, Delta, Grace int64 }

func DefaultSchedule() Schedule        { return Schedule{Period: 3600, Delta: 60, Grace: 600} }
func (s Schedule) Tau(t uint64) int64  { return int64(t) * s.Period }
func (s Schedule) Nominal(t uint64) int64 { return s.Tau(t) + s.Delta }

// Posted is a value with the time at which the bulletin recorded it.
type Posted struct {
	V    fr.Element
	Time int64
}

// Bulletin is the append-only, timestamped public record. Only the first root
// posted for a step counts.
type Bulletin struct{ Roots map[uint64]Posted }

func NewBulletin() *Bulletin { return &Bulletin{Roots: map[uint64]Posted{}} }

func (b *Bulletin) PostRoot(t uint64, r fr.Element, now int64) {
	if _, ok := b.Roots[t]; !ok {
		b.Roots[t] = Posted{r, now}
	}
}

// Beacon is a public randomness beacon whose round for step t has a fixed value
// and a publication time (which may be later than nominal).
type Beacon struct {
	Rounds map[uint64]Posted
}

func NewBeacon() *Beacon { return &Beacon{Rounds: map[uint64]Posted{}} }

// Publish fixes round t with a fresh value at time now (idempotent).
func (b *Beacon) Publish(t uint64, now int64) fr.Element {
	if r, ok := b.Rounds[t]; ok {
		return r.V
	}
	v := RandBeacon()
	b.Rounds[t] = Posted{v, now}
	return v
}

// Release is what the curator posts for step t.
type Release struct {
	T     uint64
	Y     int64
	SNext fr.Element
	Proof groth16.Proof
	Time  int64
}

// ---------- verifier ----------

type Outcome int

const (
	Accepted Outcome = iota
	Rejected         // this message is ignored; the stream continues
	Halted           // the stream is over for this verifier
)

func (o Outcome) String() string { return [...]string{"accepted", "rejected", "halted"}[o] }

// Verifier is the state machine of Figure 2: it keeps (ck, t', S*) and builds
// every statement from its own state, the bulletin and the beacon.
type Verifier struct {
	VK     groth16.VerifyingKey
	Ck     fr.Element
	T      uint64
	S      fr.Element
	Halted bool
	Sched  Schedule
	Bul    *Bulletin
	Bcn    *Beacon
}

// NewVerifier starts at S_0 for the key commitment ck.
func NewVerifier(vk groth16.VerifyingKey, ck fr.Element, p Params, sch Schedule, bul *Bulletin, bcn *Beacon) *Verifier {
	n := p.Slots()
	s0 := StateDigest(0, make([]int64, n), make([]int64, n), make([]fr.Element, n))
	return &Verifier{VK: vk, Ck: ck, S: s0, Sched: sch, Bul: bul, Bcn: bcn}
}

// FromCheckpoint starts a late-joining verifier at a trusted (t, S_t).
func FromCheckpoint(vk groth16.VerifyingKey, ck fr.Element, t uint64, s fr.Element, sch Schedule, bul *Bulletin, bcn *Beacon) *Verifier {
	return &Verifier{VK: vk, Ck: ck, T: t, S: s, Sched: sch, Bul: bul, Bcn: bcn}
}

// Deadline of step t, or ok=false if its beacon round is not out yet.
func (v *Verifier) Deadline(t uint64) (int64, bool) {
	r, ok := v.Bcn.Rounds[t]
	if !ok {
		return 0, false
	}
	return r.Time + v.Sched.Grace, true
}

// Expire halts the stream if the next step's deadline has passed at time now.
func (v *Verifier) Expire(now int64) {
	if dl, ok := v.Deadline(v.T + 1); ok && now > dl {
		v.Halted = true
	}
}

// Process checks one release and returns the outcome with the reason.
func (v *Verifier) Process(r Release) (Outcome, string) {
	v.Expire(r.Time)
	if v.Halted {
		return Halted, "stream halted: a deadline was missed"
	}
	t := v.T + 1
	if r.T != t {
		return Rejected, fmt.Sprintf("unexpected step index %d (expected %d)", r.T, t)
	}
	bcn, ok := v.Bcn.Rounds[t]
	if !ok || r.Time < bcn.Time {
		return Rejected, "release precedes the beacon round of its step"
	}
	root, ok := v.Bul.Roots[t]
	if !ok || root.Time >= v.Sched.Tau(t) || root.Time >= bcn.Time {
		return Rejected, "batch root not on the bulletin before tau_t"
	}
	st := Statement{Ck: v.Ck, SPrev: v.S, SNext: r.SNext, R: root.V, Beta: bcn.V, T: t, Y: r.Y}
	if err := VerifyStatement(v.VK, st, r.Proof); err != nil {
		return Rejected, "pairing check failed"
	}
	v.T, v.S = t, r.SNext
	return Accepted, "accepted"
}

// ---------- proving helpers ----------

// Keys holds a compiled step circuit and its Groth16 keys.
type Keys struct {
	P  Params
	CS constraint.ConstraintSystem
	PK groth16.ProvingKey
	VK groth16.VerifyingKey
}

// Setup compiles the step circuit of p and runs a (local) Groth16 setup.
func Setup(p Params) (*Keys, error) {
	cs, err := frontend.Compile(ecc.BN254.ScalarField(), r1cs.NewBuilder, NewStepCircuit(p))
	if err != nil {
		return nil, err
	}
	pk, vk, err := groth16.Setup(cs)
	if err != nil {
		return nil, err
	}
	return &Keys{P: p, CS: cs, PK: pk, VK: vk}, nil
}

// Prove produces a proof for an assignment; it fails if the assignment does
// not satisfy the constraint system.
func (k *Keys) Prove(as *StepCircuit) (groth16.Proof, error) {
	wit, err := frontend.NewWitness(as, ecc.BN254.ScalarField())
	if err != nil {
		return nil, err
	}
	return groth16.Prove(k.CS, k.PK, wit)
}

// VerifyStatement checks a proof against a public statement.
func VerifyStatement(vk groth16.VerifyingKey, st Statement, proof groth16.Proof) error {
	pub, err := frontend.NewWitness(st.PublicOnly(), ecc.BN254.ScalarField(), frontend.PublicOnly())
	if err != nil {
		return err
	}
	return groth16.Verify(proof, vk, pub)
}

// ---------- curator persistence (crash recovery) ----------

// Marshal serialises the persistent secret state (k, r_k, ck, t, F_t, z, S_t).
// Records and per-step randomness are not part of it.
func (c *Curator) Marshal() []byte {
	var buf bytes.Buffer
	put := func(e fr.Element) { b := e.Bytes(); buf.Write(b[:]) }
	put(c.K)
	put(c.RK)
	put(c.Ck)
	put(c.S)
	binary.Write(&buf, binary.BigEndian, c.T)
	binary.Write(&buf, binary.BigEndian, uint32(len(c.A)))
	for i := range c.A {
		binary.Write(&buf, binary.BigEndian, c.A[i])
		binary.Write(&buf, binary.BigEndian, c.E[i])
		put(c.Z[i])
	}
	return buf.Bytes()
}

// UnmarshalCurator restores a curator from Marshal's output.
func UnmarshalCurator(p Params, data []byte) (*Curator, error) {
	r := bytes.NewReader(data)
	get := func() (fr.Element, error) {
		var b [fr.Bytes]byte
		if _, err := r.Read(b[:]); err != nil {
			return fr.Element{}, err
		}
		var e fr.Element
		return e, e.SetBytesCanonical(b[:])
	}
	c := &Curator{P: p}
	var err error
	for _, dst := range []*fr.Element{&c.K, &c.RK, &c.Ck, &c.S} {
		if *dst, err = get(); err != nil {
			return nil, err
		}
	}
	var n uint32
	if err = binary.Read(r, binary.BigEndian, &c.T); err != nil {
		return nil, err
	}
	if err = binary.Read(r, binary.BigEndian, &n); err != nil {
		return nil, err
	}
	if int(n) != p.Slots() {
		return nil, errors.New("state has a different number of slots")
	}
	c.A, c.E, c.Z = make([]int64, n), make([]int64, n), make([]fr.Element, n)
	for i := 0; i < int(n); i++ {
		binary.Read(r, binary.BigEndian, &c.A[i])
		binary.Read(r, binary.BigEndian, &c.E[i])
		if c.Z[i], err = get(); err != nil {
			return nil, err
		}
	}
	sd, ck := StateDigest(c.T, c.A, c.E, c.Z), HD(DomKey, c.K, c.RK)
	if !sd.Equal(&c.S) || !ck.Equal(&c.Ck) {
		return nil, errors.New("persisted state does not open its own commitments")
	}
	return c, nil
}
