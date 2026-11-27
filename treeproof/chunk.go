package treeproof

import (
	"github.com/consensys/gnark-crypto/ecc/bn254/fr"
	"github.com/consensys/gnark/frontend"
)

// Chunked input: a large batch is split into chunks of Bc records. Every chunk
// gets its own proof that a hidden count x_i, committed as cx_i = H(x_i, z_i),
// is the number of flagged records under the chunk root. The step circuit then
// opens the C count commitments instead of hashing the records itself, and its
// public batch commitment is r_t = H(cx_1, ..., cx_C).

// ChunkCircuit proves one chunk.
type ChunkCircuit struct {
	Root frontend.Variable `gnark:",public"`
	Cx   frontend.Variable `gnark:",public"`

	ID, Flag, Salt []frontend.Variable
	Zx             frontend.Variable
}

func NewChunkCircuit(bc int) *ChunkCircuit {
	return &ChunkCircuit{ID: make([]frontend.Variable, bc), Flag: make([]frontend.Variable, bc), Salt: make([]frontend.Variable, bc)}
}

func (c *ChunkCircuit) Define(api frontend.API) error {
	root, x := gadgetIn(api, c.ID, c.Flag, c.Salt)
	api.AssertIsEqual(root, c.Root)
	api.AssertIsEqual(hashD(api, DomCount, x, c.Zx), c.Cx)
	return nil
}

// ChunkAssign returns the assignment and the public pair (root, cx).
func ChunkAssign(b Batch, zx fr.Element) (*ChunkCircuit, fr.Element, fr.Element) {
	c := NewChunkCircuit(len(b.ID))
	root, cx := b.Root(), HD(DomCount, feInt(b.Count()), zx)
	c.Root, c.Cx, c.Zx = root, cx, zx
	for j := range b.ID {
		c.ID[j], c.Flag[j], c.Salt[j] = b.ID[j], b.Flag[j], b.Salt[j]
	}
	return c, root, cx
}

// AggStepCircuit is the step circuit with the input gadget replaced by the
// opening of C chunk-count commitments.
type AggStepCircuit struct {
	Ck    frontend.Variable `gnark:",public"`
	SPrev frontend.Variable `gnark:",public"`
	SNext frontend.Variable `gnark:",public"`
	R     frontend.Variable `gnark:",public"`
	Beta  frontend.Variable `gnark:",public"`
	T     frontend.Variable `gnark:",public"`
	Y     frontend.Variable `gnark:",public"`

	K, RK         frontend.Variable
	XI, ZI        []frontend.Variable
	A, E, Z, ZNew []frontend.Variable

	P Params `gnark:"-"`
}

func NewAggStepCircuit(p Params, chunks int) *AggStepCircuit {
	n := p.Slots()
	return &AggStepCircuit{P: p, XI: make([]frontend.Variable, chunks), ZI: make([]frontend.Variable, chunks),
		A: make([]frontend.Variable, n), E: make([]frontend.Variable, n), Z: make([]frontend.Variable, n), ZNew: make([]frontend.Variable, n)}
}

func (c *AggStepCircuit) Define(api frontend.API) error {
	cx := make([]frontend.Variable, len(c.XI))
	x := frontend.Variable(0)
	for i := range c.XI {
		cx[i] = hashD(api, DomCount, c.XI[i], c.ZI[i])
		x = api.Add(x, c.XI[i])
	}
	api.AssertIsEqual(hashD(api, DomChunks, cx...), c.R)
	ck, e := gadgetRng(api, c.P, c.K, c.RK, c.Beta, c.T)
	api.AssertIsEqual(ck, c.Ck)
	sPrev, sNext, y := gadgetState(api, c.P, c.T, x, e, c.A, c.E, c.Z, c.ZNew)
	api.AssertIsEqual(sPrev, c.SPrev)
	api.AssertIsEqual(sNext, c.SNext)
	api.AssertIsEqual(y, c.Y)
	return nil
}

// StepChunked advances the mechanism with a batch given as chunk counts and
// blinders; it returns the assignment of the aggregated step circuit.
func (c *Curator) StepChunked(counts []int64, zs []fr.Element, beta fr.Element) (*AggStepCircuit, Statement) {
	cxs := make([]fr.Element, len(counts))
	var x int64
	for i := range counts {
		cxs[i] = HD(DomCount, feInt(counts[i]), zs[i])
		x += counts[i]
	}
	r := HD(DomChunks, cxs...)
	n := c.P.Slots()
	t := c.T + 1
	nu := Nu(t)
	e := c.Noise(beta, t)
	as := NewAggStepCircuit(c.P, len(counts))
	for i := range counts {
		as.XI[i], as.ZI[i] = feInt(counts[i]), zs[i]
	}
	an, en, zn := make([]int64, n), make([]int64, n), make([]fr.Element, n)
	p := x
	for i := 0; i < n; i++ {
		as.A[i], as.E[i], as.Z[i] = feInt(c.A[i]), feInt(c.E[i]), c.Z[i]
		zn[i] = RandFe()
		switch {
		case i < nu:
			p += c.A[i]
		case i == nu:
			an[i], en[i] = p, e
		default:
			an[i], en[i] = c.A[i], c.E[i]
		}
		as.ZNew[i] = zn[i]
	}
	var y int64
	for i := 0; i < n; i++ {
		if (t>>uint(i))&1 == 1 {
			y += an[i] + en[i]
		}
	}
	sNext := StateDigest(t, an, en, zn)
	st := Statement{Ck: c.Ck, SPrev: c.S, SNext: sNext, R: r, Beta: beta, T: t, Y: y}
	as.Ck, as.SPrev, as.SNext, as.R, as.Beta, as.T, as.Y = st.Ck, st.SPrev, st.SNext, st.R, st.Beta, st.T, feInt(st.Y)
	as.K, as.RK = c.K, c.RK
	c.T, c.A, c.E, c.Z, c.S = t, an, en, zn, sNext
	return as, st
}

// MerklePath returns the authentication path of leaf j and VerifyPath checks
// it; this is the inclusion receipt a user keeps.
func (b Batch) MerklePath(j int) (leaf fr.Element, path []fr.Element) {
	lvl := make([]fr.Element, len(b.ID))
	for i := range b.ID {
		lvl[i] = HD(DomLeaf, b.ID[i], feUint(uint64(b.Flag[i])), b.Salt[i])
	}
	leaf = lvl[j]
	for len(lvl) > 1 {
		path = append(path, lvl[j^1])
		nxt := make([]fr.Element, len(lvl)/2)
		for i := range nxt {
			nxt[i] = HD(DomNode, lvl[2*i], lvl[2*i+1])
		}
		lvl, j = nxt, j/2
	}
	return leaf, path
}

func VerifyPath(root, leaf fr.Element, j int, path []fr.Element) bool {
	cur := leaf
	for _, sib := range path {
		if j&1 == 0 {
			cur = HD(DomNode, cur, sib)
		} else {
			cur = HD(DomNode, sib, cur)
		}
		j /= 2
	}
	return cur.Equal(&root)
}
