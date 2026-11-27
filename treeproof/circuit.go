package treeproof

import (
	"fmt"
	"math/big"
	"sync"

	"github.com/consensys/gnark/constraint/solver"
	"github.com/consensys/gnark/frontend"
	"github.com/consensys/gnark/std/lookup/logderivlookup"
	"github.com/consensys/gnark/std/rangecheck"
)

func init() { solver.RegisterHint(magnitudeHint) }

// table registry so that the magnitude hint can find the CDT of a circuit
var (
	regMu  sync.Mutex
	regTab = map[int][]*big.Int{}
	regKey = map[string]int{}
)

func registerTable(p Params) int {
	regMu.Lock()
	defer regMu.Unlock()
	if id, ok := regKey[p.key()]; ok {
		return id
	}
	id := len(regTab) + 1
	regTab[id] = p.CDT()
	regKey[p.key()] = id
	return id
}

// magnitudeHint(tableID, v) -> m with Theta[m] <= v < Theta[m+1].
func magnitudeHint(_ *big.Int, in []*big.Int, out []*big.Int) error {
	regMu.Lock()
	tab, ok := regTab[int(in[0].Int64())]
	regMu.Unlock()
	if !ok {
		return fmt.Errorf("unknown sampler table %v", in[0])
	}
	m := int64(Magnitude(tab, in[1]))
	if samplerTamper.set {
		m = samplerTamper.f(m, len(tab)-2)
	}
	out[0].SetInt64(m)
	return nil
}

// samplerTamper lets the deviation catalogue model a prover that supplies a
// magnitude other than the one the table prescribes. It is only set while a
// deviation is evaluated and never during honest proving.
var samplerTamper struct {
	set bool
	f   func(m int64, tau int) int64
}

// WithSamplerTamper runs fn while the magnitude hint returns f(m, tau).
func WithSamplerTamper(f func(m int64, tau int) int64, fn func()) {
	regMu.Lock()
	samplerTamper.set, samplerTamper.f = true, f
	regMu.Unlock()
	defer func() { regMu.Lock(); samplerTamper.set = false; regMu.Unlock() }()
	fn()
}

// gadgetIn recomputes the batch root and the count x = sum of flags (R_in).
func gadgetIn(api frontend.API, id, flag, salt []frontend.Variable) (root, x frontend.Variable) {
	lvl := make([]frontend.Variable, len(id))
	x = frontend.Variable(0)
	for j := range id {
		api.AssertIsBoolean(flag[j])
		x = api.Add(x, flag[j])
		lvl[j] = hashD(api, DomLeaf, id[j], flag[j], salt[j])
	}
	for len(lvl) > 1 {
		nxt := make([]frontend.Variable, len(lvl)/2)
		for j := range nxt {
			nxt[j] = hashD(api, DomNode, lvl[2*j], lvl[2*j+1])
		}
		lvl = nxt
	}
	return lvl[0], x
}

// gadgetSampler maps the field element u to a discrete Gaussian sample:
// sign bit b, kappa-bit value v, magnitude m from the CDT by one lookup pair
// and two kappa-bit range checks, output (1-2b) m.
func gadgetSampler(api frontend.API, p Params, u frontend.Variable) frontend.Variable {
	tab := p.CDT()
	id := registerTable(p)
	ubits := api.ToBinary(u) // canonical decomposition (modulus check included)
	b := ubits[0]
	v := frontend.Variable(0)
	c := big.NewInt(1)
	for i := 0; i < p.Kappa; i++ {
		v = api.Add(v, api.Mul(new(big.Int).Set(c), ubits[1+i]))
		c.Lsh(c, 1)
	}
	out, err := api.Compiler().NewHint(magnitudeHint, 1, id, v)
	if err != nil {
		panic(err)
	}
	m := out[0]
	t := logderivlookup.New(api)
	for _, th := range tab {
		t.Insert(th)
	}
	th := t.Lookup(m, api.Add(m, 1)) // theta_lo = Theta[m], theta_hi = Theta[m+1]
	rc := rangecheck.New(api)
	rc.Check(api.Sub(v, th[0]), p.Kappa)             // theta_lo <= v
	rc.Check(api.Sub(api.Sub(th[1], 1), v), p.Kappa) // v < theta_hi
	return api.Mul(api.Sub(1, api.Mul(2, b)), m)
}

// gadgetRng opens the key commitment and derives the noise (R_rng).
func gadgetRng(api frontend.API, p Params, k, rk, beta, t frontend.Variable) (ck, e frontend.Variable) {
	ck = hashD(api, DomKey, k, rk)
	u := hashD(api, DomPRF, k, beta, t)
	return ck, gadgetSampler(api, p, u)
}

func stateDigest(api frontend.API, t frontend.Variable, a, e, z []frontend.Variable) frontend.Variable {
	in := make([]frontend.Variable, 0, len(a)+1)
	in = append(in, t)
	for i := range a {
		in = append(in, hashD(api, DomSlot, a[i], e[i], z[i]))
	}
	return hashD(api, DomState, in...)
}

// gadgetState opens S_{t-1}, applies the frontier transition and commits S_t
// (R_state); it also returns the released value (R_out).
func gadgetState(api frontend.API, p Params, t, x, e frontend.Variable, a, en, z, zNew []frontend.Variable) (sPrev, sNext, y frontend.Variable) {
	n := p.Slots()
	sPrev = stateDigest(api, api.Sub(t, 1), a, en, z)
	tb := api.ToBinary(t, n)
	aN, eN := make([]frontend.Variable, n), make([]frontend.Variable, n)
	g := frontend.Variable(1) // g_i = [all bits of t below i are zero]
	pre := x                  // carry chain p_i
	y = frontend.Variable(0)
	for i := 0; i < n; i++ {
		gNext := api.Mul(g, api.Sub(1, tb[i]))
		isNew := api.Sub(g, gNext)
		keep := api.Sub(1, g)
		aN[i] = api.Add(api.Mul(isNew, pre), api.Mul(keep, a[i]))
		eN[i] = api.Add(api.Mul(isNew, e), api.Mul(keep, en[i]))
		y = api.Add(y, api.Mul(tb[i], api.Add(aN[i], eN[i])))
		pre = api.Add(pre, a[i])
		g = gNext
	}
	api.AssertIsEqual(g, 0) // t != 0
	sNext = stateDigest(api, t, aN, eN, zNew)
	return sPrev, sNext, y
}

// StepCircuit is the relation R_step proven at every release.
type StepCircuit struct {
	Ck    frontend.Variable `gnark:",public"`
	SPrev frontend.Variable `gnark:",public"`
	SNext frontend.Variable `gnark:",public"`
	R     frontend.Variable `gnark:",public"`
	Beta  frontend.Variable `gnark:",public"`
	T     frontend.Variable `gnark:",public"`
	Y     frontend.Variable `gnark:",public"`

	K, RK          frontend.Variable
	ID, Flag, Salt []frontend.Variable
	A, E, Z, ZNew  []frontend.Variable

	P Params `gnark:"-"`
}

// NewStepCircuit allocates a circuit skeleton for compilation.
func NewStepCircuit(p Params) *StepCircuit {
	n := p.Slots()
	return &StepCircuit{P: p,
		ID: make([]frontend.Variable, p.B), Flag: make([]frontend.Variable, p.B), Salt: make([]frontend.Variable, p.B),
		A: make([]frontend.Variable, n), E: make([]frontend.Variable, n), Z: make([]frontend.Variable, n), ZNew: make([]frontend.Variable, n)}
}

func (c *StepCircuit) Define(api frontend.API) error {
	root, x := gadgetIn(api, c.ID, c.Flag, c.Salt)
	api.AssertIsEqual(root, c.R)
	ck, e := gadgetRng(api, c.P, c.K, c.RK, c.Beta, c.T)
	api.AssertIsEqual(ck, c.Ck)
	sPrev, sNext, y := gadgetState(api, c.P, c.T, x, e, c.A, c.E, c.Z, c.ZNew)
	api.AssertIsEqual(sPrev, c.SPrev)
	api.AssertIsEqual(sNext, c.SNext)
	api.AssertIsEqual(y, c.Y)
	return nil
}

// Assign fills a circuit with the values of a witness.
func (w Witness) Assign(p Params) *StepCircuit {
	c := NewStepCircuit(p)
	c.Ck, c.SPrev, c.SNext, c.R, c.Beta = w.St.Ck, w.St.SPrev, w.St.SNext, w.St.R, w.St.Beta
	c.T, c.Y = w.St.T, feInt(w.St.Y)
	c.K, c.RK = w.K, w.RK
	for j := 0; j < p.B; j++ {
		c.ID[j], c.Flag[j], c.Salt[j] = w.Batch.ID[j], w.Batch.Flag[j], w.Batch.Salt[j]
	}
	for i := 0; i < p.Slots(); i++ {
		c.A[i], c.E[i], c.Z[i], c.ZNew[i] = feInt(w.A[i]), feInt(w.E[i]), w.Z[i], w.ZNew[i]
	}
	return c
}

// PublicOnly returns an assignment holding only the public statement.
func (s Statement) PublicOnly() *StepCircuit {
	return &StepCircuit{Ck: s.Ck, SPrev: s.SPrev, SNext: s.SNext, R: s.R, Beta: s.Beta, T: s.T, Y: feInt(s.Y)}
}
