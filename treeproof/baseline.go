package treeproof

import (
	"github.com/consensys/gnark-crypto/ecc/bn254/fr"
	"github.com/consensys/gnark/frontend"
)

// ---------- gadget-only circuits, used for the constraint breakdown ----------

type InCircuit struct {
	R, X           frontend.Variable `gnark:",public"`
	ID, Flag, Salt []frontend.Variable
}

func (c *InCircuit) Define(api frontend.API) error {
	root, x := gadgetIn(api, c.ID, c.Flag, c.Salt)
	api.AssertIsEqual(root, c.R)
	api.AssertIsEqual(x, c.X)
	return nil
}

type RngCircuit struct {
	Ck, Beta, T, E frontend.Variable `gnark:",public"`
	K, RK          frontend.Variable
	P              Params `gnark:"-"`
}

func (c *RngCircuit) Define(api frontend.API) error {
	ck, e := gadgetRng(api, c.P, c.K, c.RK, c.Beta, c.T)
	api.AssertIsEqual(ck, c.Ck)
	api.AssertIsEqual(e, c.E)
	return nil
}

// HashOnlyRng is R_rng without the sampler (two hashes), to isolate its cost.
type HashOnlyRng struct {
	Ck, Beta, T, U frontend.Variable `gnark:",public"`
	K, RK          frontend.Variable
}

func (c *HashOnlyRng) Define(api frontend.API) error {
	api.AssertIsEqual(hashD(api, DomKey, c.K, c.RK), c.Ck)
	api.AssertIsEqual(hashD(api, DomPRF, c.K, c.Beta, c.T), c.U)
	return nil
}

type StateCircuit struct {
	SPrev, SNext, T, X, E0, Y frontend.Variable `gnark:",public"`
	A, E, Z, ZNew             []frontend.Variable
	P                         Params `gnark:"-"`
}

func (c *StateCircuit) Define(api frontend.API) error {
	sp, sn, y := gadgetState(api, c.P, c.T, c.X, c.E0, c.A, c.E, c.Z, c.ZNew)
	api.AssertIsEqual(sp, c.SPrev)
	api.AssertIsEqual(sn, c.SNext)
	api.AssertIsEqual(y, c.Y)
	return nil
}

// ---------- baseline 1: one-shot repeat ----------
// Each release adds fresh noise to the running count. The state is a single
// committed running sum, which is the most favourable way to instantiate a
// single-release protocol repeatedly.

type OneShotCircuit struct {
	Ck    frontend.Variable `gnark:",public"`
	SPrev frontend.Variable `gnark:",public"`
	SNext frontend.Variable `gnark:",public"`
	R     frontend.Variable `gnark:",public"`
	Beta  frontend.Variable `gnark:",public"`
	T     frontend.Variable `gnark:",public"`
	Y     frontend.Variable `gnark:",public"`

	K, RK          frontend.Variable
	ID, Flag, Salt []frontend.Variable
	X, Z, ZNew     frontend.Variable
	P              Params `gnark:"-"`
}

func NewOneShotCircuit(p Params) *OneShotCircuit {
	return &OneShotCircuit{P: p, ID: make([]frontend.Variable, p.B), Flag: make([]frontend.Variable, p.B), Salt: make([]frontend.Variable, p.B)}
}

func (c *OneShotCircuit) Define(api frontend.API) error {
	root, x := gadgetIn(api, c.ID, c.Flag, c.Salt)
	api.AssertIsEqual(root, c.R)
	ck, e := gadgetRng(api, c.P, c.K, c.RK, c.Beta, c.T)
	api.AssertIsEqual(ck, c.Ck)
	api.AssertIsEqual(hashD(api, DomSumState, api.Sub(c.T, 1), hashD(api, DomSum, c.X, c.Z)), c.SPrev)
	xn := api.Add(c.X, x)
	api.AssertIsEqual(hashD(api, DomSumState, c.T, hashD(api, DomSum, xn, c.ZNew)), c.SNext)
	api.AssertIsEqual(api.Add(xn, e), c.Y)
	return nil
}

// OneShotAssign builds a satisfying assignment for step t with running sum xPrev.
func OneShotAssign(p Params, k, rk fr.Element, t uint64, xPrev int64, b Batch, beta fr.Element) *OneShotCircuit {
	c := NewOneShotCircuit(p)
	z, zn := RandFe(), RandFe()
	cur := &Curator{P: p, K: k, RK: rk}
	e := cur.Noise(beta, t)
	xn := xPrev + b.Count()
	c.Ck, c.R, c.Beta, c.T = HD(DomKey, k, rk), b.Root(), beta, t
	c.SPrev = HD(DomSumState, feUint(t-1), HD(DomSum, feInt(xPrev), z))
	c.SNext = HD(DomSumState, feUint(t), HD(DomSum, feInt(xn), zn))
	c.Y = feInt(xn + e)
	c.K, c.RK, c.X, c.Z, c.ZNew = k, rk, feInt(xPrev), z, zn
	for j := 0; j < p.B; j++ {
		c.ID[j], c.Flag[j], c.Salt[j] = b.ID[j], b.Flag[j], b.Salt[j]
	}
	return c
}

// ---------- baseline 2: prefix re-proof ----------
// Proves the tree mechanism at step t without any committed state: all t
// batches are re-opened and every live node's noise is re-derived.

type PrefixCircuit struct {
	Ck   frontend.Variable   `gnark:",public"`
	R    []frontend.Variable `gnark:",public"` // t batch roots
	Beta []frontend.Variable `gnark:",public"` // beacon values of the live nodes
	Y    frontend.Variable   `gnark:",public"`

	K, RK          frontend.Variable
	ID, Flag, Salt [][]frontend.Variable

	P    Params `gnark:"-"`
	Step uint64 `gnark:"-"`
}

// QueryPath lists the closing steps of the live nodes at step t.
func QueryPath(t uint64) []uint64 {
	var out []uint64
	for s := t; s > 0; s -= s & -s {
		out = append(out, s)
	}
	return out
}

func NewPrefixCircuit(p Params, t uint64) *PrefixCircuit {
	c := &PrefixCircuit{P: p, Step: t, R: make([]frontend.Variable, t), Beta: make([]frontend.Variable, len(QueryPath(t)))}
	c.ID, c.Flag, c.Salt = make([][]frontend.Variable, t), make([][]frontend.Variable, t), make([][]frontend.Variable, t)
	for s := range c.ID {
		c.ID[s], c.Flag[s], c.Salt[s] = make([]frontend.Variable, p.B), make([]frontend.Variable, p.B), make([]frontend.Variable, p.B)
	}
	return c
}

func (c *PrefixCircuit) Define(api frontend.API) error {
	api.AssertIsEqual(hashD(api, DomKey, c.K, c.RK), c.Ck)
	y := frontend.Variable(0)
	for s := range c.ID {
		root, x := gadgetIn(api, c.ID[s], c.Flag[s], c.Salt[s])
		api.AssertIsEqual(root, c.R[s])
		y = api.Add(y, x)
	}
	for i, s := range QueryPath(c.Step) {
		u := hashD(api, DomPRF, c.K, c.Beta[i], s)
		y = api.Add(y, gadgetSampler(api, c.P, u))
	}
	api.AssertIsEqual(y, c.Y)
	return nil
}

// PrefixAssign builds a satisfying assignment from t batches and all beacons.
func PrefixAssign(p Params, k, rk fr.Element, batches []Batch, betas []fr.Element) *PrefixCircuit {
	t := uint64(len(batches))
	c := NewPrefixCircuit(p, t)
	cur := &Curator{P: p, K: k, RK: rk}
	c.Ck, c.K, c.RK = HD(DomKey, k, rk), k, rk
	var y int64
	for s, b := range batches {
		c.R[s] = b.Root()
		y += b.Count()
		for j := 0; j < p.B; j++ {
			c.ID[s][j], c.Flag[s][j], c.Salt[s][j] = b.ID[j], b.Flag[j], b.Salt[j]
		}
	}
	for i, s := range QueryPath(t) {
		c.Beta[i] = betas[s-1]
		y += cur.Noise(betas[s-1], s)
	}
	c.Y = feInt(y)
	return c
}
