# TreeProof

Publicly verifiable differential privacy under continual observation.

```
treeproof/    mechanism, step circuit, baselines, verifier, deviation catalogue, tests
cmd/bench/    benchmark driver, one CSV per experiment
results/      CSV output behind the paper (+ run logs)
results_v1/   re-run of the cost experiments with the final code
plot.py       turns results/ into the evaluation figures and tables
```

## Requirements

Go 1.27 (as pinned in go.mod) and, for the figures, Python 3.10+ with `matplotlib`. No data set is needed.

## Reproducing everything

All commands are run from the repository root.

Unit tests (honest executions are accepted, the reference mechanism is matched, all 35 cases of the
deviation catalogue have their expected outcome with real Groth16 proofs, crash recovery restores the
same stream, hash domains are separated; about 10 s):

```bash
go test ./treeproof/
```

Smoke test of the whole benchmark pipeline (about one minute):

```bash
go run ./cmd/bench -exp all -quick -out results_quick
```

Full benchmark run used in the paper:

```bash
go run ./cmd/bench -exp all -runs 5 -out results
```

The complete stream of 8,760 releases (about one hour; not part of `-exp all`):

```bash
go run ./cmd/bench -exp year -out results
```

Figures and tables of the evaluation (`figs/exp_*.pdf`, `figs/tab_sweep.tex`, `figs/numbers.tex`)
from the CSV files in `results/`:

```bash
python plot.py
```

## Experiments

| `-exp`      | Output                                   | What it measures |
|-------------|-------------------------------------------|------------------|
| `breakdown` | `breakdown.csv`                           | constraints per gadget of the step circuit |
| `accuracy`  | `accuracy*.csv`, `sampler_*.csv`          | error of tree vs. independent noise at equal zCDP; sampler output vs. exact pmf (no proofs) |
| `attacks`   | `attacks.csv`                             | the deviation catalogue (P1-P14 prover side, V1-V8 verifier side, S1-S10 protocol side, O1-O3 out of scope) with real proofs; every case must have its expected outcome |
| `abort`     | `abort.csv`                               | selective publication: what a curator that halts after seeing the noise obtains (real PRF and sampler, no proofs) |
| `faults`    | `faults.csv`                              | 64 proven releases with injected crashes, late beacon rounds, duplicate releases, late records and checkpoint verifiers |
| `keys`      | `keys.csv`                                | dependency versions, Poseidon2 instance, constraint-system digest, key sizes, domain IVs |
| `oneshot`   | `oneshot.csv`                             | one-shot-repeat baseline circuit |
| `sampler`   | `sampler.csv`                             | sampler cost against sigma and kappa |
| `e2e`       | `e2e.csv`                                 | 64 consecutive releases, proven, verified and checked against the reference |
| `prefix`    | `prefix.csv`                              | prefix re-proof baseline against the release index |
| `step`      | `step.csv`                                | step circuit against L (horizon) and B (batch size) |
| `grid`      | `grid.csv`                                | step circuit and one-shot baseline over L for B = 16, 64, 256 |
| `chunked`   | `chunked.csv`, `receipt.csv`              | chunked input (256 and 1024 records per chunk) up to 65,536 records; inclusion receipts |
| `year`      | `year.csv`, `year_summary.csv`            | all T releases proven, verified and compared with the reference; replay by a late verifier; tampered statements (flags `-T`, `-sigma`) |

Run a subset with, for example, `-exp step,prefix`.

## Code map

| Paper | Code |
|-------|------|
| R_in, R_rng, sampler, R_state, R_out | `treeproof/circuit.go` (`gadgetIn`, `gadgetRng`, `gadgetSampler`, `gadgetState`) |
| Hash domains (IV_d = SHA-256("TreeProof/v1/" + d) mod p) | `treeproof/hash.go` |
| Verifier state machine of Figure 2 (bulletin order, deadlines, checkpoints) | `treeproof/protocol.go` |
| Curator persistence for crash recovery | `treeproof/protocol.go` (`Marshal`, `UnmarshalCurator`) |
| Deviation catalogue (appendix table of deviations) | `treeproof/attacks.go` |
| Reference mechanism | `treeproof/mech.go` (`TreeReference`) |

## Result sets

`results/` holds the CSV files behind the paper. The cost experiments in it (`breakdown`, `oneshot`,
`sampler`, `e2e`, `grid`, `prefix`, `step`, `chunked`, `accuracy`, `year`) were produced before the hash
domains were introduced; domain separation changes digest values but not the constraint system.
`results_v1/` re-runs the cost experiments with the final code: every constraint count is identical,
and proving times are 6-30% lower on the same laptop. `attacks`, `abort`, `faults` and `keys` in
`results/` were produced with the final code (`results/run_revision.log`).

## Pinned dependencies

Go 1.27.0, `github.com/consensys/gnark v0.16.5`,
`github.com/consensys/gnark-crypto v0.22.1-0.20261109214502-1b28c4e97311` (see `go.mod`, `go.sum`).
Both postdate gnark v0.11.0, which fixed CVE-2024-45039 and CVE-2024-45040 in the commitment extension.
The Groth16 setup in the benchmarks is a local single-party run for measurement only.
