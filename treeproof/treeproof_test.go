package treeproof

import (
	"math"
	"math/big"
	"testing"

	"github.com/consensys/gnark-crypto/ecc"
	"github.com/consensys/gnark-crypto/ecc/bn254/fr"
	"github.com/consensys/gnark/test"
)

var small = Params{L: 4, B: 4, Kappa: 64, Sigma: 8, TailMult: 12}

func TestCDT(t *testing.T) {
	tab := small.CDT()
	if len(tab) != small.Tau()+2 || tab[0].Sign() != 0 || tab[len(tab)-1].BitLen() != small.Kappa+1 {
		t.Fatal("malformed table")
	}
	for i := 1; i < len(tab); i++ {
		if tab[i].Cmp(tab[i-1]) < 0 {
			t.Fatalf("table not monotone at %d", i)
		}
	}
	// Pr[m = 0] must match 1 / sum_z exp(-z^2 / 2 sigma^2) to float precision
	var z float64
	for i := -small.Tau(); i <= small.Tau(); i++ {
		z += math.Exp(-float64(i*i) / (2 * small.Sigma * small.Sigma))
	}
	p0, _ := new(big.Float).Quo(new(big.Float).SetInt(tab[1]), new(big.Float).SetInt(tab[len(tab)-1])).Float64()
	if math.Abs(p0-1/z) > 1e-12 {
		t.Fatalf("Pr[0] = %v, want %v", p0, 1/z)
	}
}

func TestMechanismMatchesReference(t *testing.T) {
	c := NewCurator(small)
	var xs, noise []int64
	for step := uint64(1); step <= 31; step++ {
		b := NewBatch(small.B, int(step%5))
		beta := RandBeacon()
		w := c.Step(b, beta)
		xs, noise = append(xs, w.X), append(noise, w.Noise)
		if want := TreeReference(xs, noise, step); w.St.Y != want {
			t.Fatalf("step %d: y = %d, reference = %d", step, w.St.Y, want)
		}
	}
}

func TestStepCircuit(t *testing.T) {
	c := NewCurator(small)
	for step := 1; step <= 9; step++ {
		w := c.Step(NewBatch(small.B, step%4), RandBeacon())
		if err := test.IsSolved(NewStepCircuit(small), w.Assign(small), ecc.BN254.ScalarField()); err != nil {
			t.Fatalf("step %d: honest witness rejected: %v", step, err)
		}
	}
}

func TestAttacksRejected(t *testing.T) {
	for _, a := range Attacks() {
		w := AttackWitness(small)
		a.Do(&w, small)
		// the assignment mirrors what a cheating prover would feed the circuit
		as := w.Assign(small)
		if err := test.IsSolved(NewStepCircuit(small), as, ecc.BN254.ScalarField()); err == nil {
			t.Fatalf("attack accepted: %s", a.Name)
		}
	}
}

func TestBaselines(t *testing.T) {
	k, rk := RandFe(), RandFe()
	b := NewBatch(small.B, 2)
	if err := test.IsSolved(NewOneShotCircuit(small), OneShotAssign(small, k, rk, 5, 40, b, RandBeacon()), ecc.BN254.ScalarField()); err != nil {
		t.Fatalf("one-shot: %v", err)
	}
	var bs []Batch
	var betas []fr.Element
	for s := 0; s < 6; s++ {
		bs, betas = append(bs, NewBatch(small.B, s%3)), append(betas, RandBeacon())
	}
	if err := test.IsSolved(NewPrefixCircuit(small, 6), PrefixAssign(small, k, rk, bs, betas), ecc.BN254.ScalarField()); err != nil {
		t.Fatalf("prefix: %v", err)
	}
}

func TestChunkedInput(t *testing.T) {
	const bc, chunks = 4, 3
	counts, zs := make([]int64, chunks), make([]fr.Element, chunks)
	for i := 0; i < chunks; i++ {
		b := NewBatch(bc, i+1)
		zs[i], counts[i] = RandFe(), b.Count()
		as, _, _ := ChunkAssign(b, zs[i])
		if err := test.IsSolved(NewChunkCircuit(bc), as, ecc.BN254.ScalarField()); err != nil {
			t.Fatalf("chunk %d: %v", i, err)
		}
		// a chunk proof must not open to another count
		bad, _, _ := ChunkAssign(b, zs[i])
		bad.Cx = H(feInt(b.Count()+1), zs[i])
		if err := test.IsSolved(NewChunkCircuit(bc), bad, ecc.BN254.ScalarField()); err == nil {
			t.Fatalf("chunk %d: wrong count accepted", i)
		}
	}
	c := NewCurator(small)
	for step := 1; step <= 5; step++ {
		c.Step(NewBatch(small.B, 1), RandBeacon())
	}
	as, st := c.StepChunked(counts, zs, RandBeacon())
	if err := test.IsSolved(NewAggStepCircuit(small, chunks), as, ecc.BN254.ScalarField()); err != nil {
		t.Fatalf("aggregated step: %v", err)
	}
	as.XI[0] = feInt(counts[0] + 1) // a count that does not match its commitment
	if err := test.IsSolved(NewAggStepCircuit(small, chunks), as, ecc.BN254.ScalarField()); err == nil {
		t.Fatalf("aggregated step accepted a wrong chunk count (t=%d)", st.T)
	}
}

func TestReceipt(t *testing.T) {
	b := NewBatch(16, 5)
	root := b.Root()
	leaf, path := b.MerklePath(11)
	if !VerifyPath(root, leaf, 11, path) || VerifyPath(root, leaf, 10, path) {
		t.Fatal("inclusion receipt check is wrong")
	}
}
