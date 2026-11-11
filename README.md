# TreeProof

Publicly verifiable differential privacy under continual observation.

```
TreeProof/
   treeproof/   mechanism, step circuit, baselines, attack catalogue, tests
   cmd/bench/   benchmark driver, one CSV per experiment  experiments/
   results/     CSV output of the benchmarks (+ run.log)
```

## Requirements

Go 1.22 or newer, Python 3.10+ with `matplotlib`, a LaTeX distribution with `latexmk`.
The diagrams additionally need draw.io desktop (only if you want to regenerate them).

## Reproducing everything

All commands are run from the `TreeProof/` directory.

Unit tests (honest executions are accepted, the reference mechanism is matched, ten deviations are rejected):

```bash
go test ./treeproof/
```

Smoke test of the whole benchmark pipeline (about one minute):

```bash
go run ./cmd/bench -exp all -quick -out ../experiments/results_quick
```

Full benchmark run used in the paper:

```bash
go run ./cmd/bench -exp all -runs 5 -out ../experiments/results
```

The complete stream of 8,760 releases (about one hour; not part of `-exp all`):

```bash
go run ./cmd/bench -exp year -out ../experiments/results
```

## Experiments

| `-exp`      | Output                                   | What it measures |
|-------------|-------------------------------------------|------------------|
| `breakdown` | `breakdown.csv`                           | constraints per gadget of the step circuit |
| `accuracy`  | `accuracy*.csv`, `sampler_*.csv`          | error of tree vs. independent noise at equal zCDP; sampler output vs. exact pmf (no proofs) |
| `attacks`   | `attacks.csv`                             | ten prover-side deviations and six statement replays, all must be rejected |
| `oneshot`   | `oneshot.csv`                             | one-shot-repeat baseline circuit |
| `sampler`   | `sampler.csv`                             | sampler cost against sigma and kappa |
| `e2e`       | `e2e.csv`                                 | 64 consecutive releases, proven, verified and checked against the reference |
| `prefix`    | `prefix.csv`                              | prefix re-proof baseline against the release index |
| `step`      | `step.csv`                                | step circuit against L (horizon) and B (batch size) |
| `grid`      | `grid.csv`                                | step circuit and one-shot baseline over L for B = 16, 64, 256 |
| `chunked`   | `chunked.csv`, `receipt.csv`              | chunked input (256 and 1024 records per chunk) up to 65,536 records; inclusion receipts |
| `year`      | `year.csv`, `year_summary.csv`            | all T releases proven, verified and compared with the reference; replay by a late verifier; tampered statements (flags `-T`, `-sigma`) |

Run a subset with, for example, `-exp step,prefix`.
