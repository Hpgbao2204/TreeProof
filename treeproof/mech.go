package treeproof

import (
	"crypto/rand"
	"math/big"
	"math/bits"

	"github.com/consensys/gnark-crypto/ecc/bn254/fr"
	"github.com/consensys/gnark-crypto/ecc/bn254/fr/poseidon2"
)

// H is the algebraic hash used everywhere: Poseidon2 in Merkle-Damgard mode,
// identical to the in-circuit gadget.
func H(xs ...fr.Element) fr.Element {
	h := poseidon2.NewMerkleDamgardHasher()
	for i := range xs {
		b := xs[i].Bytes()
		h.Write(b[:])
	}
	var r fr.Element
	r.SetBytes(h.Sum(nil))
	return r
}

func feInt(v int64) fr.Element   { var e fr.Element; e.SetInt64(v); return e }
func feUint(v uint64) fr.Element { var e fr.Element; e.SetUint64(v); return e }

// RandFe returns a uniform field element.
func RandFe() fr.Element {
	var e fr.Element
	if _, err := e.SetRandom(); err != nil {
		panic(err)
	}
	return e
}

// RandBeacon stands in for a public beacon output in experiments.
func RandBeacon() fr.Element {
	var buf [32]byte
	rand.Read(buf[:])
	var e fr.Element
	e.SetBytes(buf[:])
	return e
}

// Nu returns the index of the lowest set bit of t (t > 0).
func Nu(t uint64) int { return bits.TrailingZeros64(t) }

// Batch is one period of records. Flag is the predicate value q(d) in {0,1}.
type Batch struct {
	ID   []fr.Element
	Flag []uint8
	Salt []fr.Element
}

// NewBatch builds a padded batch of size B with `ones` records that satisfy q.
func NewBatch(B, ones int) Batch {
	b := Batch{ID: make([]fr.Element, B), Flag: make([]uint8, B), Salt: make([]fr.Element, B)}
	for j := 0; j < B; j++ {
		b.ID[j] = RandFe()
		b.Salt[j] = RandFe()
		if j < ones {
			b.Flag[j] = 1
		}
	}
	return b
}

func (b Batch) Count() int64 {
	var x int64
	for _, f := range b.Flag {
		x += int64(f)
	}
	return x
}

// Root is the Merkle root of the salted leaves H(id, flag, salt).
func (b Batch) Root() fr.Element {
	lvl := make([]fr.Element, len(b.ID))
	for j := range b.ID {
		lvl[j] = H(b.ID[j], feUint(uint64(b.Flag[j])), b.Salt[j])
	}
	for len(lvl) > 1 {
		nxt := make([]fr.Element, len(lvl)/2)
		for j := range nxt {
			nxt[j] = H(lvl[2*j], lvl[2*j+1])
		}
		lvl = nxt
	}
	return lvl[0]
}

// Statement is the public input of one release.
type Statement struct {
	Ck, SPrev, SNext, R, Beta fr.Element
	T                         uint64
	Y                         int64
}

// Curator holds the secret state of the mechanism.
type Curator struct {
	P     Params
	K, RK fr.Element
	Ck    fr.Element
	T     uint64
	A, E  []int64
	Z     []fr.Element
	S     fr.Element
}

// StateDigest computes S = H(t, c_0, ..., c_L) with c_i = H(a_i, e_i, z_i).
func StateDigest(t uint64, a, e []int64, z []fr.Element) fr.Element {
	in := make([]fr.Element, 0, len(a)+1)
	in = append(in, feUint(t))
	for i := range a {
		in = append(in, H(feInt(a[i]), feInt(e[i]), z[i]))
	}
	return H(in...)
}

// NewCurator runs Setup: sample the key, commit to it, initialise S_0.
func NewCurator(p Params) *Curator {
	c := &Curator{P: p, K: RandFe(), RK: RandFe()}
	c.Ck = H(c.K, c.RK)
	n := p.Slots()
	c.A, c.E, c.Z = make([]int64, n), make([]int64, n), make([]fr.Element, n)
	c.S = StateDigest(0, c.A, c.E, c.Z)
	return c
}

// Noise derives e_t = Samp(H(k, beta, t)).
func (c *Curator) Noise(beta fr.Element, t uint64) int64 {
	u := H(c.K, beta, feUint(t))
	var ub big.Int
	u.BigInt(&ub)
	return c.P.SampleFromU(&ub)
}

// Witness carries everything needed to assign the step circuit.
type Witness struct {
	St         Statement
	K, RK      fr.Element
	Batch      Batch
	A, E       []int64
	Z, ZNew    []fr.Element
	ANew, ENew []int64
	X, Noise   int64
}

// Step advances the mechanism by one release and returns the public statement
// together with the witness of the transition.
func (c *Curator) Step(b Batch, beta fr.Element) Witness {
	n := c.P.Slots()
	t := c.T + 1
	nu := Nu(t)
	x := b.Count()
	e := c.Noise(beta, t)

	w := Witness{K: c.K, RK: c.RK, Batch: b, X: x, Noise: e}
	w.A, w.E, w.Z = append([]int64{}, c.A...), append([]int64{}, c.E...), append([]fr.Element{}, c.Z...)

	an, en, zn := make([]int64, n), make([]int64, n), make([]fr.Element, n)
	p := x
	for i := 0; i < n; i++ {
		switch {
		case i < nu:
			p += c.A[i]
			zn[i] = RandFe()
		case i == nu:
			an[i], en[i] = p, e
			zn[i] = RandFe()
		default:
			an[i], en[i], zn[i] = c.A[i], c.E[i], RandFe()
		}
	}
	var y int64
	for i := 0; i < n; i++ {
		if (t>>uint(i))&1 == 1 {
			y += an[i] + en[i]
		}
	}
	sNext := StateDigest(t, an, en, zn)
	w.St = Statement{Ck: c.Ck, SPrev: c.S, SNext: sNext, R: b.Root(), Beta: beta, T: t, Y: y}
	w.ANew, w.ENew, w.ZNew = an, en, zn

	c.T, c.A, c.E, c.Z, c.S = t, an, en, zn, sNext
	return w
}

// TreeReference recomputes y_t directly from the definition
// y_t = sum over the query path of (A_s + E_s); used to cross-check Step.
func TreeReference(xs []int64, noise []int64, t uint64) int64 {
	var y int64
	for s := t; s > 0; s -= s & -s {
		lo := s - (s & -s)
		for j := lo + 1; j <= s; j++ {
			y += xs[j-1]
		}
		y += noise[s-1]
	}
	return y
}
