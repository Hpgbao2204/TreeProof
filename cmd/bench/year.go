package main

import (
	"flag"
	"fmt"
	"math"
	mrand "math/rand/v2"
	"time"

	"github.com/consensys/gnark-crypto/ecc/bn254/fr"
	"github.com/consensys/gnark/backend/groth16"
	"github.com/consensys/gnark/frontend"

	tp "treeproof/treeproof"
)

var (
	yearT     = flag.Int("T", 8760, "number of releases of the full-stream experiment (-exp year)")
	yearSigma = flag.Float64("sigma", 20.0178, "noise scale of the full-stream experiment; the default is calibrated to eps=1, delta=1e-6 over 8760 releases")
)

// expGrid measures the step circuit and the one-shot baseline over a grid of
// (L, B), so that every curve of the cost figure has companions.
func expGrid() {
	Ls := []int{4, 8, 13, 16, 20, 24, 28, 32}
	Bs := []int{16, 64, 256}
	if *quick {
		Ls, Bs = []int{4, 13}, []int{16}
	}
	cols := append([]string{"circuit", "L", "B"}, measCols...)
	var rows []row
	for _, B := range Bs {
		for _, L := range Ls {
			p := tp.DefaultParams()
			p.L, p.B = L, B
			w := stepWitness(p)
			m := measure(tp.NewStepCircuit(p), w.Assign(p), *runs)
			rows = append(rows, m.fill(row{"circuit": "step", "L": d(L), "B": d(B)}))
			fmt.Printf("  step     L=%2d B=%3d: %7d constraints, prove %.0f ms\n", L, B, m.constraints, m.proveMs)
			writeCSV("grid.csv", cols, rows)
		}
		p := tp.DefaultParams()
		p.B = B
		as := tp.OneShotAssign(p, tp.RandFe(), tp.RandFe(), 7, 123, tp.NewBatch(B, 3), tp.RandBeacon())
		m := measure(tp.NewOneShotCircuit(p), as, *runs)
		rows = append(rows, m.fill(row{"circuit": "oneshot", "L": d(p.L), "B": d(B)}))
		fmt.Printf("  one-shot      B=%3d: %7d constraints, prove %.0f ms\n", B, m.constraints, m.proveMs)
		writeCSV("grid.csv", cols, rows)
	}
}

// expYear runs the complete stream: T releases are proven one after the other,
// each is verified by a verifier that only keeps (t', S*), and every released
// value is compared with the reference mechanism. Afterwards a late-joining
// verifier replays all proofs, and proofs are replayed against wrong states.
func expYear() {
	p := tp.DefaultParams()
	p.Sigma = *yearSigma
	T := *yearT
	if *quick {
		T = 48
	}
	if T >= 1<<(p.L+1) {
		panic("T exceeds the horizon of the default parameters")
	}
	cs, _ := compile(tp.NewStepCircuit(p))
	pk, vk, err := groth16.Setup(cs)
	must(err)
	cur := tp.NewCurator(p)
	tPrev, sStar := uint64(0), cur.S
	rng := mrand.New(mrand.NewPCG(2026, 11))

	cols := []string{"t", "x", "truth", "y", "err", "noise", "wt", "witness_ms", "prove_ms", "verify_ms", "accepted", "matches_reference"}
	var rows []row
	proofs := make([]groth16.Proof, 0, T)
	stmts := make([]tp.Statement, 0, T)
	// running reference: prefix sums of the counts and the noise of every node
	prefix := make([]int64, T+1)
	noise := make([]int64, T+1)
	var sumProve, sumVerify float64
	start := time.Now()
	for t := 1; t <= T; t++ {
		// hourly workload with a daily and a weekly cycle
		h := float64(t)
		rate := 0.5 + 0.32*math.Sin(2*math.Pi*(h-9)/24) + 0.10*math.Sin(2*math.Pi*h/168)
		ones := int(math.Round(float64(p.B)*rate + 3*rng.NormFloat64()))
		ones = max(0, min(p.B, ones))
		b := tp.NewBatch(p.B, ones)
		t0 := time.Now()
		w := cur.Step(b, tp.RandBeacon())
		wit, err := frontend.NewWitness(w.Assign(p), field)
		must(err)
		wm := float64(time.Since(t0).Microseconds()) / 1000
		t0 = time.Now()
		proof, err := groth16.Prove(cs, pk, wit)
		must(err)
		pm := float64(time.Since(t0).Microseconds()) / 1000

		// the verifier builds the statement from its own state (t', S*)
		st := w.St
		st.SPrev, st.T = sStar, tPrev+1
		pubW, err := frontend.NewWitness(st.PublicOnly(), field, frontend.PublicOnly())
		must(err)
		t0 = time.Now()
		verr := groth16.Verify(proof, vk, pubW)
		vm := float64(time.Since(t0).Microseconds()) / 1000
		if verr != nil {
			panic(fmt.Sprintf("release %d rejected: %v", t, verr))
		}
		tPrev, sStar = st.T, st.SNext

		// reference mechanism: y_t = sum over the query path of (A_s + E_s)
		prefix[t], noise[t] = prefix[t-1]+w.X, w.Noise
		var ref int64
		wt := 0
		for s := t; s > 0; s -= s & -s {
			ref += prefix[s] - prefix[s-(s&-s)] + noise[s]
			wt++
		}
		ok := ref == w.St.Y
		if !ok {
			panic(fmt.Sprintf("release %d differs from the reference mechanism", t))
		}
		proofs, stmts = append(proofs, proof), append(stmts, st)
		sumProve, sumVerify = sumProve+pm, sumVerify+vm
		rows = append(rows, row{"t": d(t), "x": fmt.Sprint(w.X), "truth": fmt.Sprint(prefix[t]), "y": fmt.Sprint(w.St.Y), "err": fmt.Sprint(w.St.Y - prefix[t]),
			"noise": fmt.Sprint(w.Noise), "wt": d(wt), "witness_ms": f(wm), "prove_ms": f(pm), "verify_ms": f(vm), "accepted": "1", "matches_reference": "1"})
		if t%250 == 0 || t == T {
			el := time.Since(start).Seconds()
			fmt.Printf("  %5d / %d releases, %.0f s elapsed, about %.0f s left\n", t, T, el, el/float64(t)*float64(T-t))
			writeCSV("year.csv", cols, rows)
		}
	}
	wall := time.Since(start).Seconds()

	// late-joining verifier: replay the whole stream from S_0
	t0 := time.Now()
	replayOK := 0
	for i := range proofs {
		pubW, err := frontend.NewWitness(stmts[i].PublicOnly(), field, frontend.PublicOnly())
		must(err)
		if groth16.Verify(proofs[i], vk, pubW) == nil && (i == 0 || stmts[i].SPrev.Equal(&stmts[i-1].SNext)) && stmts[i].T == uint64(i+1) {
			replayOK++
		}
	}
	replayS := time.Since(t0).Seconds()

	// consistency: every proof must fail against a state other than its predecessor
	one := fr.One()
	tested, rejected := 0, 0
	for i := 1; i < len(proofs); i += max(1, len(proofs)/200) {
		for _, mut := range []func(s *tp.Statement){
			func(s *tp.Statement) { s.SPrev = stmts[max(0, i-2)].SNext; s.SPrev.Add(&s.SPrev, &one) }, // forked or stale state
			func(s *tp.Statement) { s.T++ },                    // skipped step
			func(s *tp.Statement) { s.Y++ },                    // shifted output
			func(s *tp.Statement) { s.Beta = stmts[i-1].Beta }, // beacon of another step
		} {
			st := stmts[i]
			mut(&st)
			pubW, err := frontend.NewWitness(st.PublicOnly(), field, frontend.PublicOnly())
			must(err)
			tested++
			if groth16.Verify(proofs[i], vk, pubW) != nil {
				rejected++
			}
		}
	}
	fmt.Printf("  %d releases accepted and equal to the reference; replay of all proofs: %d ok in %.1f s; %d/%d tampered statements rejected\n",
		T, replayOK, replayS, rejected, tested)
	writeCSV("year_summary.csv", []string{"T", "sigma", "constraints", "wall_s", "prove_total_s", "prove_mean_ms", "verify_mean_ms", "replay_ok", "replay_s", "tampered_tested", "tampered_rejected", "bulletin_bytes"},
		[]row{{"T": d(T), "sigma": f(p.Sigma), "constraints": d(cs.GetNbConstraints()), "wall_s": f(wall), "prove_total_s": f(sumProve / 1000), "prove_mean_ms": f(sumProve / float64(T)), "verify_mean_ms": f(sumVerify / float64(T)),
			"replay_ok": d(replayOK), "replay_s": f(replayS), "tampered_tested": d(tested), "tampered_rejected": d(rejected), "bulletin_bytes": d(T * (3*32 + 196))}})
}
