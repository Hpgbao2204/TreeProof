// Command bench runs the TreeProof experiments and writes one CSV per experiment.
//
//	go run ./cmd/bench -exp all -out ../experiments/results
package main

import (
	"bytes"
	"encoding/csv"
	"flag"
	"fmt"
	"math"
	"math/big"
	mrand "math/rand/v2"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"time"

	"github.com/consensys/gnark-crypto/ecc"
	"github.com/consensys/gnark-crypto/ecc/bn254/fr"
	"github.com/consensys/gnark/backend/groth16"
	"github.com/consensys/gnark/constraint"
	"github.com/consensys/gnark/frontend"
	"github.com/consensys/gnark/frontend/cs/r1cs"
	"github.com/consensys/gnark/logger"
	"github.com/consensys/gnark/test"
	"github.com/rs/zerolog"

	tp "treeproof/treeproof"
)

var (
	outDir = flag.String("out", "../experiments/results", "directory for CSV files")
	exp    = flag.String("exp", "all", "comma list: breakdown,step,grid,sampler,prefix,oneshot,attacks,e2e,chunked,accuracy,year or all (all excludes year)")
	runs   = flag.Int("runs", 5, "proofs per configuration")
	quick  = flag.Bool("quick", false, "small sweeps for a smoke test")
)

var field = ecc.BN254.ScalarField()

type row map[string]string

func writeCSV(name string, cols []string, rows []row) {
	os.MkdirAll(*outDir, 0o755)
	f, err := os.Create(filepath.Join(*outDir, name))
	must(err)
	defer f.Close()
	w := csv.NewWriter(f)
	w.Write(cols)
	for _, r := range rows {
		rec := make([]string, len(cols))
		for i, c := range cols {
			rec[i] = r[c]
		}
		w.Write(rec)
	}
	w.Flush()
	fmt.Printf("  wrote %s (%d rows)\n", name, len(rows))
}

func must(err error) {
	if err != nil {
		panic(err)
	}
}

func compile(c frontend.Circuit) (constraint.ConstraintSystem, float64) {
	t0 := time.Now()
	cs, err := frontend.Compile(field, r1cs.NewBuilder, c)
	must(err)
	return cs, time.Since(t0).Seconds()
}

func meanStd(xs []float64) (float64, float64) {
	var m float64
	for _, x := range xs {
		m += x
	}
	m /= float64(len(xs))
	var v float64
	for _, x := range xs {
		v += (x - m) * (x - m)
	}
	if len(xs) > 1 {
		v /= float64(len(xs) - 1)
	}
	return m, math.Sqrt(v)
}

// measurement of one circuit: compile, setup, prove (n runs), verify.
type meas struct {
	constraints                                  int
	compileS, setupS, proveMs, proveSd, verifyMs float64
	proofBytes, vkBytes                          int
	heapMB                                       float64
	proof                                        groth16.Proof
	vk                                           groth16.VerifyingKey
}

func measure(skeleton, assignment frontend.Circuit, n int) meas {
	var m meas
	cs, cs_s := compile(skeleton)
	m.constraints, m.compileS = cs.GetNbConstraints(), cs_s
	t0 := time.Now()
	pk, vk, err := groth16.Setup(cs)
	must(err)
	m.setupS = time.Since(t0).Seconds()
	wit, err := frontend.NewWitness(assignment, field)
	must(err)
	pub, err := wit.Public()
	must(err)
	// peak live heap while proving, sampled every 20 ms
	runtime.GC()
	stop, peak := make(chan struct{}), make(chan uint64)
	go func() {
		var ms runtime.MemStats
		var pk uint64
		for {
			select {
			case <-stop:
				peak <- pk
				return
			case <-time.After(20 * time.Millisecond):
				runtime.ReadMemStats(&ms)
				if ms.HeapInuse > pk {
					pk = ms.HeapInuse
				}
			}
		}
	}()
	var ts []float64
	for i := 0; i < n; i++ {
		t0 = time.Now()
		m.proof, err = groth16.Prove(cs, pk, wit)
		must(err)
		ts = append(ts, float64(time.Since(t0).Microseconds())/1000)
	}
	close(stop)
	m.heapMB = float64(<-peak) / (1 << 20)
	m.proveMs, m.proveSd = meanStd(ts)
	const nv = 50
	t0 = time.Now()
	for i := 0; i < nv; i++ {
		must(groth16.Verify(m.proof, vk, pub))
	}
	m.verifyMs = float64(time.Since(t0).Microseconds()) / 1000 / nv
	var buf bytes.Buffer
	m.proof.WriteTo(&buf)
	m.proofBytes = buf.Len()
	buf.Reset()
	vk.WriteTo(&buf)
	m.vkBytes = buf.Len()
	m.vk = vk
	runtime.GC()
	return m
}

func f(x float64) string { return fmt.Sprintf("%.4f", x) }
func d(x int) string     { return fmt.Sprintf("%d", x) }

var measCols = []string{"constraints", "compile_s", "setup_s", "prove_ms", "prove_sd_ms", "verify_ms", "proof_bytes", "vk_bytes", "prove_heap_mb"}

func (m meas) fill(r row) row {
	r["constraints"], r["compile_s"], r["setup_s"] = d(m.constraints), f(m.compileS), f(m.setupS)
	r["prove_ms"], r["prove_sd_ms"], r["verify_ms"] = f(m.proveMs), f(m.proveSd), f(m.verifyMs)
	r["proof_bytes"], r["vk_bytes"], r["prove_heap_mb"] = d(m.proofBytes), d(m.vkBytes), f(m.heapMB)
	return r
}

// honest witness at a step whose index has several set bits
func stepWitness(p tp.Params) tp.Witness {
	c := tp.NewCurator(p)
	var w tp.Witness
	for s := 1; s <= 7; s++ {
		w = c.Step(tp.NewBatch(p.B, 1+s%3), tp.RandBeacon())
	}
	return w
}

// ---------- experiments ----------

func expBreakdown() {
	p := tp.DefaultParams()
	n := p.Slots()
	mk := func(k int) []frontend.Variable { return make([]frontend.Variable, k) }
	parts := []struct {
		name string
		c    frontend.Circuit
	}{
		{"R_in (batch root + count)", &tp.InCircuit{ID: mk(p.B), Flag: mk(p.B), Salt: mk(p.B)}},
		{"R_rng: key opening + PRF", &tp.HashOnlyRng{}},
		{"R_rng: full (with sampler)", &tp.RngCircuit{P: p}},
		{"R_state + R_out (frontier)", &tp.StateCircuit{P: p, A: mk(n), E: mk(n), Z: mk(n), ZNew: mk(n)}},
		{"Step circuit (complete)", tp.NewStepCircuit(p)},
		{"One-shot baseline circuit", tp.NewOneShotCircuit(p)},
	}
	var rows []row
	for _, pt := range parts {
		cs, _ := compile(pt.c)
		rows = append(rows, row{"gadget": pt.name, "constraints": d(cs.GetNbConstraints()), "L": d(p.L), "B": d(p.B), "kappa": d(p.Kappa), "sigma": f(p.Sigma)})
		fmt.Printf("  %-32s %8d\n", pt.name, cs.GetNbConstraints())
	}
	writeCSV("breakdown.csv", []string{"gadget", "constraints", "L", "B", "kappa", "sigma"}, rows)
}

func expStep() {
	base := tp.DefaultParams()
	Ls := []int{4, 8, 13, 16, 20, 24, 28, 32}
	Bs := []int{16, 64, 256, 1024, 4096}
	if *quick {
		Ls, Bs = []int{4, 13}, []int{16, 64}
	}
	cols := append([]string{"sweep", "L", "B"}, measCols...)
	var rows []row
	run := func(sweep string, p tp.Params) {
		w := stepWitness(p)
		m := measure(tp.NewStepCircuit(p), w.Assign(p), *runs)
		rows = append(rows, m.fill(row{"sweep": sweep, "L": d(p.L), "B": d(p.B)}))
		fmt.Printf("  %s L=%2d B=%4d: %8d constraints, prove %.0f ms, verify %.2f ms, setup %.1f s\n", sweep, p.L, p.B, m.constraints, m.proveMs, m.verifyMs, m.setupS)
		writeCSV("step.csv", cols, rows)
	}
	for _, L := range Ls {
		p := base
		p.L = L
		run("L", p)
	}
	for _, B := range Bs {
		p := base
		p.B = B
		run("B", p)
	}
}

func expSampler() {
	kappas := []int{64, 96, 128}
	sigmas := []float64{16, 64, 256, 1024, 4096}
	if *quick {
		kappas, sigmas = []int{64, 128}, []float64{16, 256}
	}
	cols := append([]string{"kappa", "sigma", "table_rows", "sd_log2", "constraints_hash_only"}, measCols...)
	hcs, _ := compile(&tp.HashOnlyRng{})
	var rows []row
	for _, k := range kappas {
		for _, s := range sigmas {
			p := tp.DefaultParams()
			p.Kappa, p.Sigma = k, s
			cur := tp.NewCurator(p)
			beta := tp.RandBeacon()
			e := cur.Noise(beta, 5)
			var ef fr.Element
			ef.SetInt64(e)
			as := &tp.RngCircuit{P: p, Ck: cur.Ck, Beta: beta, T: 5, E: ef, K: cur.K, RK: cur.RK}
			m := measure(&tp.RngCircuit{P: p}, as, *runs)
			rows = append(rows, m.fill(row{"kappa": d(k), "sigma": f(s), "table_rows": d(p.Tau() + 2), "sd_log2": f(p.SamplerSDLog2()), "constraints_hash_only": d(hcs.GetNbConstraints())}))
			fmt.Printf("  kappa=%3d sigma=%6.0f rows=%6d: %7d constraints, prove %.0f ms, SD<=2^%.1f\n", k, s, p.Tau()+2, m.constraints, m.proveMs, p.SamplerSDLog2())
		}
	}
	writeCSV("sampler.csv", cols, rows)
}

func expPrefix() {
	p := tp.DefaultParams()
	ts := []uint64{1, 2, 4, 8, 16, 32, 64, 128}
	proveMax := uint64(32)
	if *quick {
		ts, proveMax = []uint64{1, 4}, 4
	}
	cols := append([]string{"t", "B", "proved"}, measCols...)
	var rows []row
	k, rk := tp.RandFe(), tp.RandFe()
	for _, t := range ts {
		if t <= proveMax {
			var bs []tp.Batch
			var betas []fr.Element
			for s := uint64(0); s < t; s++ {
				bs, betas = append(bs, tp.NewBatch(p.B, int(s%3))), append(betas, tp.RandBeacon())
			}
			m := measure(tp.NewPrefixCircuit(p, t), tp.PrefixAssign(p, k, rk, bs, betas), min(*runs, 3))
			rows = append(rows, m.fill(row{"t": d(int(t)), "B": d(p.B), "proved": "1"}))
			fmt.Printf("  prefix t=%3d: %9d constraints, prove %.0f ms\n", t, m.constraints, m.proveMs)
		} else {
			cs, cs_s := compile(tp.NewPrefixCircuit(p, t))
			rows = append(rows, row{"t": d(int(t)), "B": d(p.B), "proved": "0", "constraints": d(cs.GetNbConstraints()), "compile_s": f(cs_s)})
			fmt.Printf("  prefix t=%3d: %9d constraints (compiled only)\n", t, cs.GetNbConstraints())
		}
		writeCSV("prefix.csv", cols, rows)
	}
}

func expOneShot() {
	p := tp.DefaultParams()
	as := tp.OneShotAssign(p, tp.RandFe(), tp.RandFe(), 7, 123, tp.NewBatch(p.B, 3), tp.RandBeacon())
	m := measure(tp.NewOneShotCircuit(p), as, *runs)
	fmt.Printf("  one-shot: %d constraints, prove %.0f ms\n", m.constraints, m.proveMs)
	writeCSV("oneshot.csv", append([]string{"L", "B"}, measCols...), []row{m.fill(row{"L": d(p.L), "B": d(p.B)})})
}

func expAttacks() {
	p := tp.DefaultParams()
	var rows []row
	// prover side: no satisfying witness exists for the deviating transition
	for _, a := range tp.Attacks() {
		w := tp.AttackWitness(p)
		a.Do(&w, p)
		err := test.IsSolved(tp.NewStepCircuit(p), w.Assign(p), field)
		rows = append(rows, row{"attack": a.Name, "layer": "prover: constraint system unsatisfied", "rejected": fmt.Sprint(err != nil)})
		fmt.Printf("  %-48s rejected=%v\n", a.Name, err != nil)
	}
	// verifier side: an honest proof replayed against a modified statement
	w := tp.AttackWitness(p)
	m := measure(tp.NewStepCircuit(p), w.Assign(p), 1)
	one := fr.One()
	muts := []struct {
		name string
		do   func(s *tp.Statement)
	}{
		{"replay proof with verifier's own (different) S*", func(s *tp.Statement) { s.SPrev.Add(&s.SPrev, &one) }},
		{"replay proof at another step index", func(s *tp.Statement) { s.T++ }},
		{"replay proof with the real beacon value", func(s *tp.Statement) { s.Beta.Add(&s.Beta, &one) }},
		{"replay proof with another batch root", func(s *tp.Statement) { s.R.Add(&s.R, &one) }},
		{"replay proof with a shifted output", func(s *tp.Statement) { s.Y++ }},
		{"replay proof under another key commitment", func(s *tp.Statement) { s.Ck.Add(&s.Ck, &one) }},
	}
	for _, mu := range muts {
		st := w.St
		mu.do(&st)
		pubW, err := frontend.NewWitness(st.PublicOnly(), field, frontend.PublicOnly())
		must(err)
		err = groth16.Verify(m.proof, m.vk, pubW)
		rows = append(rows, row{"attack": mu.name, "layer": "verifier: pairing check fails", "rejected": fmt.Sprint(err != nil)})
		fmt.Printf("  %-48s rejected=%v\n", mu.name, err != nil)
	}
	writeCSV("attacks.csv", []string{"attack", "layer", "rejected"}, rows)
}

func expE2E() {
	p := tp.DefaultParams()
	steps := 64
	if *quick {
		steps = 8
	}
	cs, _ := compile(tp.NewStepCircuit(p))
	pk, vk, err := groth16.Setup(cs)
	must(err)
	cur := tp.NewCurator(p)
	// verifier state: (t', S*)
	tPrev, sStar := uint64(0), cur.S
	rng := mrand.New(mrand.NewPCG(1, 2))
	var rows []row
	var xs, noise []int64
	for s := 1; s <= steps; s++ {
		b := tp.NewBatch(p.B, rng.IntN(p.B+1))
		w := cur.Step(b, tp.RandBeacon())
		xs, noise = append(xs, w.X), append(noise, w.Noise)
		wit, err := frontend.NewWitness(w.Assign(p), field)
		must(err)
		t0 := time.Now()
		proof, err := groth16.Prove(cs, pk, wit)
		must(err)
		pm := float64(time.Since(t0).Microseconds()) / 1000
		// verifier builds the statement from its own state
		st := w.St
		st.SPrev, st.T = sStar, tPrev+1
		pubW, err := frontend.NewWitness(st.PublicOnly(), field, frontend.PublicOnly())
		must(err)
		t0 = time.Now()
		verr := groth16.Verify(proof, vk, pubW)
		vm := float64(time.Since(t0).Microseconds()) / 1000
		must(verr)
		if w.St.Y != tp.TreeReference(xs, noise, uint64(s)) {
			panic("release differs from the reference mechanism")
		}
		tPrev, sStar = st.T, st.SNext
		var truth int64
		for _, x := range xs {
			truth += x
		}
		rows = append(rows, row{"t": d(s), "prove_ms": f(pm), "verify_ms": f(vm), "y": fmt.Sprint(w.St.Y), "truth": fmt.Sprint(truth)})
	}
	fmt.Printf("  %d consecutive releases proven, verified and matched against the reference\n", steps)
	writeCSV("e2e.csv", []string{"t", "prove_ms", "verify_ms", "y", "truth"}, rows)
}

// ---------- accuracy (no proofs): tree vs. independent noise at equal zCDP ----------

func randU(r *mrand.Rand, kappa int) *big.Int {
	u := new(big.Int)
	for i := 0; i < (kappa+1+63)/64; i++ {
		u.Lsh(u, 64)
		u.Or(u, new(big.Int).SetUint64(r.Uint64()))
	}
	return u
}

func expAccuracy() {
	T := 8760
	eps, delta := 1.0, 1e-6
	trials := 2000
	if *quick {
		T, trials = 1024, 200
	}
	L := int(math.Floor(math.Log2(float64(T))))
	ln := math.Log(1 / delta)
	rho := math.Pow(math.Sqrt(ln+eps)-math.Sqrt(ln), 2)
	sTree := math.Sqrt(float64(L+1) / (2 * rho))
	sNaive := math.Sqrt(float64(T) / (2 * rho))
	pt, pn := tp.Params{Kappa: 128, Sigma: sTree, TailMult: 12}, tp.Params{Kappa: 128, Sigma: sNaive, TailMult: 12}
	r := mrand.New(mrand.NewPCG(7, 11))
	grid := []int{}
	for t := 1; t <= T; t++ {
		if t&(t-1) == 0 || (t+1)&t == 0 || t%73 == 0 || t == T {
			grid = append(grid, t)
		}
	}
	sqT, sqN := make([]float64, len(grid)), make([]float64, len(grid))
	absT, absN := make([][]float64, len(grid)), make([][]float64, len(grid))
	maxT, maxN := make([]float64, trials), make([]float64, trials)
	nodeNoise := make([]int64, T+1)
	keep := min(trials, 600)
	allT, allN := make([][]float32, T+1), make([][]float32, T+1)
	for t := 1; t <= T; t++ {
		allT[t], allN[t] = make([]float32, 0, keep), make([]float32, 0, keep)
	}
	traceT, traceN := make([]int64, T+1), make([]int64, T+1)
	for tr := 0; tr < trials; tr++ {
		for s := 1; s <= T; s++ {
			nodeNoise[s] = pt.SampleFromU(randU(r, 128))
		}
		gi := 0
		for t := 1; t <= T; t++ {
			var e int64
			for s := t; s > 0; s -= s & -s {
				e += nodeNoise[s]
			}
			en := float64(pn.SampleFromU(randU(r, 128)))
			maxT[tr], maxN[tr] = math.Max(maxT[tr], math.Abs(float64(e))), math.Max(maxN[tr], math.Abs(en))
			if tr < keep {
				allT[t], allN[t] = append(allT[t], float32(e)), append(allN[t], float32(en))
			}
			if tr == 0 {
				traceT[t], traceN[t] = e, int64(en)
			}
			if gi < len(grid) && grid[gi] == t {
				sqT[gi] += float64(e) * float64(e)
				sqN[gi] += en * en
				absT[gi], absN[gi] = append(absT[gi], math.Abs(float64(e))), append(absN[gi], math.Abs(en))
				gi++
			}
		}
	}
	q := func(xs []float64, p float64) float64 { sort.Float64s(xs); return xs[int(p*float64(len(xs)-1))] }
	var rows []row
	for i, t := range grid {
		wt := 0
		for s := t; s > 0; s &= s - 1 {
			wt++
		}
		rows = append(rows, row{"t": d(t), "wt": d(wt),
			"rmse_tree": f(math.Sqrt(sqT[i] / float64(trials))), "rmse_naive": f(math.Sqrt(sqN[i] / float64(trials))),
			"p95_tree": f(q(absT[i], 0.95)), "p95_naive": f(q(absN[i], 0.95)),
			"bound_tree": f(sTree * math.Sqrt(float64(wt))), "bound_naive": f(sNaive)})
	}
	writeCSV("accuracy.csv", []string{"t", "wt", "rmse_tree", "rmse_naive", "p95_tree", "p95_naive", "bound_tree", "bound_naive"}, rows)
	writeCSV("accuracy_summary.csv", []string{"T", "L", "eps", "delta", "rho", "sigma_tree", "sigma_naive", "trials", "max_err_p95_tree", "max_err_p95_naive", "uniform_bound_tree"},
		[]row{{"T": d(T), "L": d(L), "eps": f(eps), "delta": fmt.Sprint(delta), "rho": fmt.Sprintf("%.6f", rho), "sigma_tree": f(sTree), "sigma_naive": f(sNaive), "trials": d(trials),
			"max_err_p95_tree": f(q(maxT, 0.95)), "max_err_p95_naive": f(q(maxN, 0.95)),
			"uniform_bound_tree": f(sTree * math.Sqrt(2*float64(L+1)*math.Log(2*float64(T)/0.05)))}})
	fmt.Printf("  rho=%.5f sigma_tree=%.1f sigma_naive=%.1f\n", rho, sTree, sNaive)
	// per-release trace of one stream and 5/95 percent bands over `keep` streams
	q32 := func(xs []float32, p float64) float64 {
		sort.Slice(xs, func(i, j int) bool { return xs[i] < xs[j] })
		return float64(xs[int(p*float64(len(xs)-1))])
	}
	var trows []row
	for t := 1; t <= T; t++ {
		trows = append(trows, row{"t": d(t), "err_tree": fmt.Sprint(traceT[t]), "err_naive": fmt.Sprint(traceN[t]),
			"tree_p05": f(q32(allT[t], 0.05)), "tree_p95": f(q32(allT[t], 0.95)),
			"naive_p05": f(q32(allN[t], 0.05)), "naive_p95": f(q32(allN[t], 0.95))})
	}
	writeCSV("accuracy_trace.csv", []string{"t", "err_tree", "err_naive", "tree_p05", "tree_p95", "naive_p05", "naive_p95"}, trows)

	// empirical check of the sampler against the exact mass function
	ps := tp.Params{Kappa: 128, Sigma: 20, TailMult: 12}
	N := 2_000_000
	if *quick {
		N = 200_000
	}
	hist := map[int64]int{}
	var sum, sq float64
	for i := 0; i < N; i++ {
		v := ps.SampleFromU(randU(r, 128))
		hist[v]++
		sum += float64(v)
		sq += float64(v) * float64(v)
	}
	var z, tv float64
	for i := -ps.Tau(); i <= ps.Tau(); i++ {
		z += math.Exp(-float64(i*i) / (2 * ps.Sigma * ps.Sigma))
	}
	var hrows []row
	for i := -ps.Tau(); i <= ps.Tau(); i++ {
		pmf := math.Exp(-float64(i*i)/(2*ps.Sigma*ps.Sigma)) / z
		emp := float64(hist[int64(i)]) / float64(N)
		tv += math.Abs(pmf - emp)
		if i >= -80 && i <= 80 {
			hrows = append(hrows, row{"z": d(i), "pmf": fmt.Sprintf("%.8f", pmf), "empirical": fmt.Sprintf("%.8f", emp)})
		}
	}
	writeCSV("sampler_hist.csv", []string{"z", "pmf", "empirical"}, hrows)
	mean := sum / float64(N)
	writeCSV("sampler_check.csv", []string{"sigma", "samples", "mean", "variance", "sigma_sq", "tv_empirical"},
		[]row{{"sigma": f(ps.Sigma), "samples": d(N), "mean": f(mean), "variance": f(sq/float64(N) - mean*mean), "sigma_sq": f(ps.Sigma * ps.Sigma), "tv_empirical": fmt.Sprintf("%.6f", tv/2)}})
}

// ---------- chunked input: large batches as independently proven chunks ----------

var chunkCols = []string{"records", "chunk", "chunks", "chunk_constraints", "agg_constraints", "chunk_prove_ms", "chunk_heap_mb", "chunks_total_s", "agg_prove_ms", "release_total_s", "verify_total_ms", "bulletin_bytes"}

func chunkedFor(bc int, sizes []int, rows *[]row) {
	p := tp.DefaultParams()
	cols := chunkCols
	// one measured chunk proof gives the constraint count and the prover heap
	as0, _, _ := tp.ChunkAssign(tp.NewBatch(bc, bc/3), tp.RandFe())
	m0 := measure(tp.NewChunkCircuit(bc), as0, 2)
	ccs, _ := compile(tp.NewChunkCircuit(bc))
	cpk, cvk, err := groth16.Setup(ccs)
	must(err)
	for _, n := range sizes {
		C := n / bc
		counts, zs := make([]int64, C), make([]fr.Element, C)
		roots, cxs := make([]fr.Element, C), make([]fr.Element, C)
		proofs := make([]groth16.Proof, C)
		var chunkMs []float64
		t0 := time.Now()
		for i := 0; i < C; i++ {
			b := tp.NewBatch(bc, (i*37)%bc)
			zs[i], counts[i] = tp.RandFe(), b.Count()
			as, root, cx := tp.ChunkAssign(b, zs[i])
			roots[i], cxs[i] = root, cx
			wit, err := frontend.NewWitness(as, field)
			must(err)
			ts := time.Now()
			proofs[i], err = groth16.Prove(ccs, cpk, wit)
			must(err)
			chunkMs = append(chunkMs, float64(time.Since(ts).Microseconds())/1000)
		}
		chunksS := time.Since(t0).Seconds()
		cur := tp.NewCurator(p)
		for s := 0; s < 6; s++ { // move to a step with reused slots
			cur.Step(tp.NewBatch(p.B, 1), tp.RandBeacon())
		}
		as, st := cur.StepChunked(counts, zs, tp.RandBeacon())
		m := measure(tp.NewAggStepCircuit(p, C), as, 3)
		// verifier: C chunk proofs, the recomputation of r_t, and the step proof
		tv := time.Now()
		for i := 0; i < C; i++ {
			pw, err := frontend.NewWitness(&tp.ChunkCircuit{Root: roots[i], Cx: cxs[i]}, field, frontend.PublicOnly())
			must(err)
			must(groth16.Verify(proofs[i], cvk, pw))
		}
		r := tp.H(cxs...)
		if !r.Equal(&st.R) {
			panic("batch commitment mismatch")
		}
		pw, err := frontend.NewWitness(&tp.AggStepCircuit{Ck: st.Ck, SPrev: st.SPrev, SNext: st.SNext, R: st.R, Beta: st.Beta, T: st.T, Y: func() fr.Element { var e fr.Element; e.SetInt64(st.Y); return e }()}, field, frontend.PublicOnly())
		must(err)
		must(groth16.Verify(m.proof, m.vk, pw))
		verMs := float64(time.Since(tv).Microseconds()) / 1000
		cm, _ := meanStd(chunkMs)
		bytesOut := C*(64+m.proofBytes) + 3*32 + m.proofBytes
		*rows = append(*rows, row{"records": d(n), "chunk": d(bc), "chunks": d(C), "chunk_constraints": d(ccs.GetNbConstraints()), "agg_constraints": d(m.constraints),
			"chunk_prove_ms": f(cm), "chunk_heap_mb": f(m0.heapMB), "chunks_total_s": f(chunksS), "agg_prove_ms": f(m.proveMs), "release_total_s": f(chunksS + m.proveMs/1000), "verify_total_ms": f(verMs), "bulletin_bytes": d(bytesOut)})
		fmt.Printf("  %6d records = %3d chunks: chunks %.1f s (%.0f ms each), step %.0f ms (%d constraints), verify %.1f ms, %d bytes\n", n, C, chunksS, cm, m.proveMs, m.constraints, verMs, bytesOut)
		writeCSV("chunked.csv", cols, *rows)
	}
}

func expChunked() {
	var rows []row
	if *quick {
		chunkedFor(64, []int{256}, &rows)
	} else {
		chunkedFor(256, []int{4096, 16384, 65536}, &rows)
		chunkedFor(1024, []int{4096, 16384, 65536}, &rows)
	}
	// inclusion receipt: size and verification time
	var rrows []row
	for _, B := range []int{64, 1024, 4096} {
		b := tp.NewBatch(B, B/2)
		root := b.Root()
		leaf, path := b.MerklePath(B / 3)
		t0 := time.Now()
		const reps = 2000
		ok := true
		for i := 0; i < reps; i++ {
			ok = ok && tp.VerifyPath(root, leaf, B/3, path)
		}
		us := float64(time.Since(t0).Microseconds()) / reps
		if !ok {
			panic("receipt rejected")
		}
		rrows = append(rrows, row{"B": d(B), "path_len": d(len(path)), "receipt_bytes": d(32 * (len(path) + 1)), "verify_us": f(us)})
		fmt.Printf("  receipt B=%4d: %d hashes, %d bytes, %.1f us\n", B, len(path), 32*(len(path)+1), us)
	}
	writeCSV("receipt.csv", []string{"B", "path_len", "receipt_bytes", "verify_us"}, rrows)
}

func main() {
	flag.Parse()
	logger.Set(zerolog.Nop())
	all := map[string]func(){"breakdown": expBreakdown, "accuracy": expAccuracy, "attacks": expAttacks, "oneshot": expOneShot,
		"sampler": expSampler, "e2e": expE2E, "prefix": expPrefix, "step": expStep, "chunked": expChunked,
		"grid": expGrid, "year": expYear}
	order := []string{"breakdown", "accuracy", "attacks", "oneshot", "sampler", "e2e", "grid", "chunked", "prefix", "step"} // "year" is run on request
	want := strings.Split(*exp, ",")
	if *exp == "all" {
		want = order
	}
	fmt.Printf("TreeProof benchmarks: GOMAXPROCS=%d, %s/%s, runs=%d\n", runtime.GOMAXPROCS(0), runtime.GOOS, runtime.GOARCH, *runs)
	t0 := time.Now()
	for _, name := range want {
		fn, ok := all[name]
		if !ok {
			fmt.Println("unknown experiment:", name)
			os.Exit(2)
		}
		fmt.Printf("[%s]\n", name)
		ts := time.Now()
		fn()
		fmt.Printf("  done in %.1f s\n", time.Since(ts).Seconds())
	}
	fmt.Printf("total %.1f s\n", time.Since(t0).Seconds())
}
