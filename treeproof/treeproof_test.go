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

// TestCatalogue runs every deviation of the appendix table with real Groth16
// proofs at small parameters: prover-side cases must not yield a proof,
// verifier-side and protocol-side cases must be rejected or halt, and the
// out-of-scope cases document what the proof does not cover.
func TestCatalogue(t *testing.T) {
	k, err := Setup(small)
	if err != nil {
		t.Fatal(err)
	}
	seen := map[string]bool{}
	for _, c := range Catalogue() {
		if seen[c.ID] {
			t.Fatalf("duplicate case id %s", c.ID)
		}
		seen[c.ID] = true
		r := c.Run(k)
		t.Logf("%-4s %-8s %-62s expect=%-24q observed=%-24q %s", r.ID, r.Threat, r.Desc, r.Expect, r.Observed, r.Detail)
		if !r.Pass {
			t.Errorf("%s (%s): expected %q, observed %q: %s", r.ID, r.Desc, r.Expect, r.Observed, r.Detail)
		}
	}
}

// TestPersistence checks that a restored curator continues the same stream.
func TestPersistence(t *testing.T) {
	c := NewCurator(small)
	for i := 0; i < 5; i++ {
		c.Step(NewBatch(small.B, i%3), RandBeacon())
	}
	d, err := UnmarshalCurator(small, c.Marshal())
	if err != nil {
		t.Fatal(err)
	}
	b, beta := NewBatch(small.B, 2), RandBeacon()
	if c.Step(b, beta).St.Y != d.Step(b, beta).St.Y {
		t.Fatal("restored curator releases a different value")
	}
	bad := c.Marshal()
	bad[len(bad)-1] ^= 1
	if _, err := UnmarshalCurator(small, bad); err == nil {
		t.Fatal("corrupted state was accepted")
	}
}

// TestDomainSeparation checks that equal inputs hash differently per domain.
func TestDomainSeparation(t *testing.T) {
	a, b := RandFe(), RandFe()
	seen := map[fr.Element]Domain{}
	for d := Domain(0); d < numDomains; d++ {
		h := HD(d, a, b)
		if e, ok := seen[h]; ok {
			t.Fatalf("domains %s and %s collide", DomainName(e), DomainName(d))
		}
		seen[h] = d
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
		bad.Cx = HD(DomCount, feInt(b.Count()+1), zs[i])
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
