"""Turn the CSV files in results/ into the evaluation figures and tables of the paper.

    python plot.py                # writes figs/exp_*.pdf, figs/tab_sweep.tex, figs/numbers.tex
    python plot.py OUTDIR         # writes the same files into OUTDIR

Every figure carries one shared legend in a single block below the panels.
"""
import csv
import math
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Patch

ROOT = Path(__file__).resolve().parent
RES = ROOT / "results"
OUT = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "figs"

plt.rcParams.update({
    "font.family": "serif", "font.serif": ["Times New Roman", "Nimbus Roman", "DejaVu Serif"],
    "mathtext.fontset": "stix", "axes.unicode_minus": False,
    "font.size": 8.5, "axes.labelsize": 8.5, "axes.titlesize": 8.5, "legend.fontsize": 8,
    "xtick.labelsize": 7.5, "ytick.labelsize": 7.5, "axes.linewidth": 0.7, "lines.linewidth": 1.25,
    "lines.markersize": 4, "axes.grid": True, "grid.linewidth": 0.35, "grid.alpha": 0.55,
    "xtick.direction": "in", "ytick.direction": "in", "pdf.fonttype": 42, "axes.axisbelow": True,
})
BLUE, ORANGE, RED, GREEN, GRAY, PURPLE = "#1F5FA8", "#D9731A", "#C0392B", "#2E7D4F", "#5F5F5F", "#6A4C9C"
LBLUE, LORANGE = "#BFD6EE", "#F6D2B0"
C_PI = 186  # constraints of one Poseidon2 compression
DOTS = (0, (1, 1.5))


def load(name):
    p = RES / name
    if not p.exists():
        sys.exit(f"missing {p}; run the benchmarks first")
    with open(p, newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def num(rows, key):
    return [float(r[key]) for r in rows]


def title(ax, tag, text):
    ax.set_title(rf"$\bf{{({tag})}}$ {text}", loc="left", pad=3)


def legend(fig, handles, ncol, **kw):
    opts = dict(loc="lower center", ncol=ncol, frameon=False, bbox_to_anchor=(0.5, 0.0), handlelength=2.2,
                columnspacing=1.4, handletextpad=0.5, borderaxespad=0)
    opts.update(kw)
    fig.legend(handles=handles, **opts)


def line(color, label, ls="-", marker=None, lw=1.25):
    return Line2D([], [], color=color, ls=ls, marker=marker, lw=lw, label=label)


# ------------------------------------------------------------------ figure: cost (2 x 3)
def opt(name):
    return load(name) if (RES / name).exists() else None


def fig_cost():
    step, pre, ch = load("step.csv"), load("prefix.csv"), load("chunked.csv")
    grid = load("grid.csv")
    year = opt("year.csv") or load("e2e.csv")
    sb = [r for r in step if r["sweep"] == "B"]
    BS = [("16", "#7FB2E5", "v"), ("64", BLUE, "o"), ("256", "#0B2E59", "D")]
    CH = [("256", "#8CCB9B", "P"), ("1024", GREEN, "s")]
    fig, axs = plt.subplots(2, 3, figsize=(7.1, 3.6))
    (a, b, c), (d, e, f) = axs

    # (a) proving time against the number of levels, three batch sizes, with the one-shot baseline of each
    for B, col, mk in BS:
        rows = [r for r in grid if r["circuit"] == "step" and r["B"] == B]
        L, pm, ps = num(rows, "L"), num(rows, "prove_ms"), num(rows, "prove_sd_ms")
        a.fill_between(L, [m - s for m, s in zip(pm, ps)], [m + s for m, s in zip(pm, ps)], color=col, alpha=0.22, lw=0)
        a.plot(L, pm, marker=mk, color=col)
        o = next(r for r in grid if r["circuit"] == "oneshot" and r["B"] == B)
        a.plot([4, 32], [float(o["prove_ms"])] * 2, color=ORANGE, ls="--", lw=1)
        a.plot([32], [float(o["prove_ms"])], color=ORANGE, marker=mk, ms=3.5)
    a.set_yscale("log")
    a.set_ylim(90, 2600)
    a.set_xlabel(r"tree levels $L$")
    a.set_ylabel("proving time (ms)")
    title(a, "a", "prover against horizon")

    # (b) where the constraints go (B = 64): model against measurement, plus the totals of the other batch sizes
    Lg = list(range(4, 33))
    inp = [((5 * 64 - 2) * C_PI + 64) / 1e3] * len(Lg)
    rng = [14175 / 1e3] * len(Lg)
    sta = [((8 * l + 10) * C_PI + 7 * (l + 1)) / 1e3 for l in Lg]
    b.stackplot(Lg, inp, rng, sta, colors=[LBLUE, "#D8CBEA", LORANGE], edgecolor="white", linewidth=0.6)
    for B, col, mk in BS:
        rows = [r for r in grid if r["circuit"] == "step" and r["B"] == B]
        model = [((5 * int(B) - 2) * C_PI + int(B) + 14175 + (8 * l + 10) * C_PI + 7 * (l + 1)) / 1e3 for l in Lg]
        b.plot(Lg, model, color=col, lw=0.9, ls=DOTS)
        b.plot(num(rows, "L"), [x / 1e3 for x in num(rows, "constraints")], ls="none", marker=mk, color=col, ms=3.8)
    for y, s_ in ((24, "records"), (66, "noise"), (86, "frontier")):
        b.text(18, y, s_, ha="center", va="center", fontsize=6.5, bbox=dict(boxstyle="round,pad=0.12", fc="white", ec="none", alpha=0.85))
    b.set_xlim(4, 32)
    b.set_ylim(0, 330)
    b.set_xlabel(r"tree levels $L$")
    b.set_ylabel(r"constraints ($\times10^{3}$)")
    title(b, "b", "circuit size: model (dotted) vs. measured")

    # (c) proving time against the number of records
    B = num(sb, "B")
    c.plot(B, num(sb, "setup_s"), marker="x", color=GRAY, ls="-.")
    c.plot(B, [x / 1e3 for x in num(sb, "prove_ms")], marker="o", color=BLUE)
    for bc, col, mk in CH:
        rows = [r for r in ch if r["chunk"] == bc]
        c.plot(num(rows, "records"), num(rows, "release_total_s"), marker=mk, color=col)
    osr = [r for r in grid if r["circuit"] == "oneshot"]
    c.plot(num(osr, "B"), [x / 1e3 for x in num(osr, "prove_ms")], marker="s", color=ORANGE, ls="--", ms=3.5)
    c.axhline(3600, color=RED, ls=":", lw=1)
    c.text(18, 3600 * 0.36, "one-hour release interval", color=RED, fontsize=7)
    c.set_xscale("log", base=2)
    c.set_yscale("log")
    c.set_ylim(0.08, 9000)
    c.set_xlabel("records per release")
    c.set_ylabel("time (s)")
    title(c, "c", "prover against batch size")

    # (d) memory
    c_mem = [x / 1024 for x in num(sb, "prove_heap_mb")]
    d.plot(B, c_mem, marker="o", color=BLUE)
    d.plot([B[-1], 65536], [c_mem[-1], c_mem[-1] / B[-1] * 65536], color=BLUE, ls=DOTS)
    for bc, col, mk in CH:
        rows = [r for r in ch if r["chunk"] == bc]
        d.plot(num(rows, "records"), [x / 1024 for x in num(rows, "chunk_heap_mb")], marker=mk, color=col)
    og = [r for r in grid if r["circuit"] == "oneshot"]
    d.plot(num(og, "B"), [x / 1024 for x in num(og, "prove_heap_mb")], marker="s", color=ORANGE, ls="--", ms=3.5)
    d.axhline(32, color=RED, ls=":", lw=1)
    d.text(18, 32 * 1.45, "laptop memory (32 GB)", color=RED, fontsize=7)
    d.set_xscale("log", base=2)
    d.set_yscale("log")
    d.set_ylim(0.08, 400)
    d.set_xlabel("records per release")
    d.set_ylabel("prover heap (GB)")
    title(d, "d", "prover memory")

    # (e) every release of the stream: witness generation, proving, verification
    t = num(year, "t")
    n = len(t)
    if "witness_ms" in year[0]:
        e.plot(t, num(year, "witness_ms"), color="#8C5A2B", lw=0.3)
    e.plot(t, num(year, "prove_ms"), color=BLUE, lw=0.3)
    e.plot(t, num(year, "verify_ms"), color=PURPLE, lw=0.3)
    w = max(1, n // 60)
    pm = num(year, "prove_ms")
    roll = [sorted(pm[max(0, i - w):i + w + 1])[len(pm[max(0, i - w):i + w + 1]) // 2] for i in range(0, n, max(1, n // 300))]
    e.plot(t[::max(1, n // 300)], roll, color="white", lw=1.6)
    e.plot(t[::max(1, n // 300)], roll, color="#0B2E59", lw=0.8)
    e.set_yscale("log")
    e.set_ylim(0.4, 6000)
    e.set_xlim(1, n)
    e.set_xlabel(r"release index $t$")
    e.set_ylabel("time per release (ms)")
    title(e, "e", f"all {n:,} consecutive releases" if n > 999 else f"{n} consecutive releases")

    # (f) verification against statement size, every circuit we proved
    vs = []
    for B, col, mk in BS:
        rows = [r for r in grid if r["circuit"] == "step" and r["B"] == B]
        f.plot(num(rows, "constraints"), num(rows, "verify_ms"), ls="none", marker=mk, color=col)
        vs += num(rows, "verify_ms")
    f.plot(num(sb, "constraints"), num(sb, "verify_ms"), ls="none", marker="o", color=BLUE)
    pv = [r for r in pre if r["proved"] == "1"]
    f.plot(num(pv, "constraints"), num(pv, "verify_ms"), ls="none", marker="^", color=RED)
    f.plot(num(og, "constraints"), num(og, "verify_ms"), ls="none", marker="s", color=ORANGE)
    vs += num(sb, "verify_ms") + num(pv, "verify_ms") + num(og, "verify_ms")
    mu = sum(vs) / len(vs)
    sd = (sum((x - mu) ** 2 for x in vs) / (len(vs) - 1)) ** 0.5
    f.axhspan(mu - sd, mu + sd, color="#E3DAF0", lw=0)
    f.axhline(mu, color=PURPLE, lw=0.9)
    f.set_xscale("log")
    f.set_ylim(0, 3)
    f.set_xlabel("constraints of the proven statement")
    f.set_ylabel("verification time (ms)")
    f.text(0.5, 0.80, rf"mean {mu:.2f} ms, 196-byte proof", transform=f.transAxes, ha="center", fontsize=7, color=PURPLE)
    title(f, "f", "verifier is constant")

    legend(fig, [line(BS[0][1], "TreeProof, $B=16$", marker="v"), line(BLUE, "TreeProof, $B=64$", marker="o"),
                 line(BS[2][1], "TreeProof, $B=256$", marker="D"), line(CH[0][1], "chunked, 256 per chunk", marker="P"),
                 line(GREEN, "chunked, 1024 per chunk", marker="s"),
                 line(ORANGE, "one-shot repeat", ls="--", marker="s"), line(RED, "prefix re-proof", ls="none", marker="^"),
                 line(GRAY, "one-time setup", ls="-.", marker="x"), line("#8C5A2B", "witness generation"),
                 line(PURPLE, "verification")], 5, columnspacing=1.1, handlelength=1.8)
    fig.subplots_adjust(left=0.065, right=0.995, top=0.945, bottom=0.225, wspace=0.34, hspace=0.66)
    fig.savefig(OUT / "exp_cost.pdf")
    plt.close(fig)


# ------------------------------------------------------------------ figure: accuracy and budget (wide + narrow)
def fig_accuracy():
    tr, summ = load("accuracy_trace.csv"), load("accuracy_summary.csv")[0]
    T, L = int(float(summ["T"])), int(float(summ["L"]))
    sig, rho = float(summ["sigma_tree"]), float(summ["rho"])
    t = num(tr, "t")
    fig = plt.figure(figsize=(7.1, 2.55))
    gs = fig.add_gridspec(1, 2, width_ratios=[2.25, 1], wspace=0.24)
    a, b = fig.add_subplot(gs[0]), fig.add_subplot(gs[1])

    a.fill_between(t, num(tr, "naive_p05"), num(tr, "naive_p95"), color=LORANGE, lw=0)
    a.plot(t, num(tr, "err_naive"), color=ORANGE, lw=0.35)
    a.fill_between(t, num(tr, "tree_p05"), num(tr, "tree_p95"), color=LBLUE, lw=0)
    # the TreeProof trace is the proven full-stream run when it is available at the same noise scale
    ys, tree_err = opt("year_summary.csv"), num(tr, "err_tree")
    if ys and abs(float(ys[0]["sigma"]) - sig) < 0.01 and int(float(ys[0]["T"])) == T:
        tree_err = num(load("year.csv"), "err")
    a.plot(t, tree_err, color=BLUE, lw=0.45)
    a.set_xlim(0, T)
    a.set_ylim(-3000, 1900)
    a.set_xlabel(r"release index $t$ (hours of one year)")
    a.set_ylabel(r"error $y_t-X_t$ (records)")
    title(a, "a", rf"one year of hourly releases at $\varepsilon={float(summ['eps']):g}$, $\delta=10^{{-6}}$")
    # zoom on the first 512 releases of TreeProof: the sawtooth of wt(t)
    ins = a.inset_axes([0.575, 0.10, 0.41, 0.25])
    n = 512
    ins.fill_between(t[:n], num(tr, "tree_p05")[:n], num(tr, "tree_p95")[:n], color=LBLUE, lw=0)
    ins.plot(t[:n], tree_err[:n], color=BLUE, lw=0.5)
    ins.set_xlim(1, n)
    ins.set_ylim(-160, 160)
    ins.tick_params(labelsize=6, length=2)
    ins.set_xticks([1, 128, 256, 384, 512])
    ins.grid(False)
    ins.set_facecolor("white")
    ins.text(0.02, 0.86, r"TreeProof, $t\leq512$", transform=ins.transAxes, fontsize=6.5)

    # privacy spent after t releases at the noise scale of the tree (analytical)
    ts = list(range(1, T + 1))
    lv = [math.floor(math.log2(x)) + 1 for x in ts]
    b.plot(ts, [l / (2 * sig * sig) for l in lv], color=BLUE, drawstyle="steps-post")
    b.plot(ts, [x / (2 * sig * sig) for x in ts], color=ORANGE, ls="--")
    b.plot(ts, [(2 ** l - 1) / (2 * sig * sig) for l in lv], color=RED, ls="-.", drawstyle="steps-post")
    b.axhline(rho, color=GRAY, lw=0.9, ls=":")
    b.text(1.3, rho * 1.3, r"budget $\rho$", fontsize=7.5, color=GRAY)
    b.set_xscale("log", base=2)
    b.set_yscale("log")
    b.set_xlim(1, T)
    b.set_xlabel(r"releases so far $t$")
    b.set_ylabel(r"zCDP spent at fixed $\sigma$")
    b.annotate(rf"one-shot: exhausted at $t={L + 1}$", xy=(L + 1, rho), xytext=(1.25, 4), fontsize=7.5, color=ORANGE,
               arrowprops=dict(arrowstyle="->", lw=0.6, color=ORANGE))
    title(b, "b", "privacy budget burn")

    legend(fig, [line(BLUE, "TreeProof"), Patch(color=LBLUE, label="TreeProof, 5–95% band"),
                 line(ORANGE, "one-shot repeat", ls="--"), Patch(color=LORANGE, label="one-shot, 5–95% band"),
                 line(RED, "tree with re-rolled noise", ls="-.")], 5, columnspacing=1.2)
    fig.subplots_adjust(left=0.075, right=0.995, top=0.92, bottom=0.255)
    fig.savefig(OUT / "exp_accuracy.pdf")
    plt.close(fig)


# ------------------------------------------------------------------ figure: baselines (one column, two panels)
def fig_baselines():
    step, one, pre = load("step.csv"), load("oneshot.csv")[0], load("prefix.csv")
    base = next(r for r in step if r["sweep"] == "L" and r["L"] == "13")
    sb = [r for r in step if r["sweep"] == "B"]
    fig, (a, b) = plt.subplots(2, 1, figsize=(3.4, 3.95))

    per_t = (float(pre[-1]["constraints"]) - float(pre[0]["constraints"])) / (float(pre[-1]["t"]) - float(pre[0]["t"]))
    c0 = float(pre[0]["constraints"]) - per_t
    tx = [2 ** k for k in range(0, 14)] + [8760]
    a.plot(tx, [c0 + per_t * x for x in tx], color=RED, ls=DOTS)
    a.plot(num(pre, "t"), num(pre, "constraints"), color=RED, marker="^")
    a.plot(tx, [float(base["constraints"])] * len(tx), color=BLUE, marker="o", markevery=2)
    a.plot(tx, [float(one["constraints"])] * len(tx), color=ORANGE, ls="--", marker="s", markevery=(1, 2))
    cap = 32 * 1024 / (float(sb[-1]["prove_heap_mb"]) / float(sb[-1]["constraints"]))
    a.axhline(cap, color=GRAY, ls=":", lw=1)
    a.text(1.25, cap * 1.6, "largest statement that fits in 32 GB", fontsize=7, color=GRAY)
    a.set_xscale("log", base=2)
    a.set_yscale("log")
    a.set_xlim(1, 8760)
    a.set_ylim(3e4, 3e9)
    a.set_xlabel(r"release index $t$")
    a.set_ylabel("constraints per release")
    title(a, "a", "statement size")

    proved = [r for r in pre if r["proved"] == "1"]
    xs, ys = num(proved, "constraints"), num(proved, "prove_ms")
    slope = sum(x * y for x, y in zip(xs, ys)) / sum(x * x for x in xs)
    T = sorted(set([2 ** k for k in range(0, 14)] + [8760]))
    cum_tree = [n * float(base["prove_ms"]) / 3.6e6 for n in T]
    cum_one = [n * float(one["prove_ms"]) / 3.6e6 for n in T]
    cum_pre = [slope * (c0 * n + per_t * n * (n + 1) / 2) / 3.6e6 for n in T]
    b.fill_between(T, cum_tree, cum_pre, color="#F5D5D0", lw=0)
    b.plot(T, cum_pre, color=RED, ls=DOTS)
    k = T.index(32)
    b.plot(T[:k + 1], cum_pre[:k + 1], color=RED, marker="^")
    b.plot(T, cum_tree, color=BLUE, marker="o", markevery=2)
    b.plot(T, cum_one, color=ORANGE, ls="--", marker="s", markevery=(1, 2))
    b.set_xscale("log", base=2)
    b.set_yscale("log")
    b.set_xlim(1, 8760)
    b.set_xlabel(r"number of releases $T$")
    b.set_ylabel("total proving time (h)")
    b.text(0.04, 0.84, rf"$\times{cum_pre[-1] / cum_tree[-1]:,.0f}$ after one year", transform=b.transAxes, fontsize=8, color=RED)
    title(b, "b", "curator work over the stream")

    legend(fig, [line(BLUE, "TreeProof", marker="o"), line(ORANGE, "one-shot repeat", ls="--", marker="s"),
                 line(RED, "prefix re-proof", marker="^"), line(RED, "extrapolated", ls=DOTS)], 2, columnspacing=1.2)
    fig.subplots_adjust(left=0.165, right=0.985, top=0.95, bottom=0.185, hspace=0.6)
    fig.savefig(OUT / "exp_baselines.pdf")
    plt.close(fig)


# ------------------------------------------------------------------ figure: sampler (one column, stacked axes)
def fig_sampler():
    sm, hist, chk = load("sampler.csv"), load("sampler_hist.csv"), load("sampler_check.csv")[0]
    fig = plt.figure(figsize=(3.4, 3.95))
    top = fig.add_gridspec(2, 1, height_ratios=[2.2, 1], hspace=0.1, left=0.17, right=0.985, top=0.95, bottom=0.58)
    bot = fig.add_gridspec(1, 1, left=0.17, right=0.985, top=0.44, bottom=0.215)
    a, r, b = fig.add_subplot(top[0]), fig.add_subplot(top[1]), fig.add_subplot(bot[0])

    z, emp, pmf = num(hist, "z"), num(hist, "empirical"), num(hist, "pmf")
    n = float(chk["samples"])
    a.bar(z, emp, width=1.0, color=LBLUE, edgecolor=BLUE, linewidth=0.15)
    a.plot(z, pmf, color=RED, lw=1.0)
    a.set_ylabel("probability")
    a.set_xlim(-80, 80)
    a.tick_params(labelbottom=False)
    title(a, "a", rf"$2\cdot10^{{6}}$ sampler outputs, $\sigma=20$")
    res = [(e_ - p_) / math.sqrt(p_ * (1 - p_) / n) for e_, p_ in zip(emp, pmf)]
    r.axhspan(-2, 2, color="#E6E6E6", lw=0)
    r.plot(z, res, color=BLUE, lw=0.7)
    r.set_xlim(-80, 80)
    r.set_ylim(-4.5, 4.5)
    r.set_yticks([-2, 0, 2])
    r.set_xlabel("noise value")
    r.set_ylabel("residual")

    for kappa, col, mk, ms in (("64", GREEN, "^", 6.5), ("128", BLUE, "o", 3.4)):
        rows = [x for x in sm if x["kappa"] == kappa]
        b.plot(num(rows, "sigma"), [float(x["constraints"]) - float(x["constraints_hash_only"]) for x in rows], marker=mk, color=col, ms=ms)
    rows = [x for x in sm if x["kappa"] == "128"]
    b.plot(num(rows, "sigma"), num(rows, "table_rows"), color=GRAY, ls=":")
    b.set_xscale("log", base=2)
    b.set_yscale("log")
    b.set_xlabel(r"noise scale $\sigma$   ($\tau=12\sigma$)")
    b.set_ylabel("constraints")
    title(b, "b", "sampler cost follows the table size")

    legend(fig, [Patch(facecolor=LBLUE, edgecolor=BLUE, label="sampler output"), line(RED, r"exact $\mathcal{N}_{\mathbb{Z}}(0,\sigma^2)$"),
                 Patch(color="#E6E6E6", label=r"$\pm2$ std. errors"),
                 line(GREEN, r"$\kappa=64$", marker="^"), line(BLUE, r"$\kappa=128$", marker="o"), line(GRAY, "table rows", ls=":")],
           3, handlelength=1.8, columnspacing=1.0)
    fig.savefig(OUT / "exp_sampler.pdf")
    plt.close(fig)


# ------------------------------------------------------------------ numbers and tables that the paper \input's
def write_numbers():
    """Write paper/figs/numbers.tex: macros for the full-stream run and the appendix table.

    The paper reads every number of the full-stream experiment from here, so that
    re-running `-exp year` and this script updates the text."""
    ys = opt("year_summary.csv")
    out = []

    def macro(name, value):
        out.append(rf"\newcommand{{\{name}}}{{{value}}}")

    if ys:
        y, rows = ys[0], load("year.csv")
        n = int(float(y["T"]))
        pm = num(rows, "prove_ms")
        mean = sum(pm) / n
        sd = (sum((x - mean) ** 2 for x in pm) / (n - 1)) ** 0.5
        half = n // 2
        first, second = sum(pm[:half]) / half, sum(pm[half:]) / (n - half)
        errs = [abs(float(r["err"])) for r in rows]
        macro("YearN", f"{n:,}".replace(",", "{,}"))
        macro("YearSigma", f"{float(y['sigma']):.1f}")
        macro("YearConstraints", f"{int(float(y['constraints'])):,}".replace(",", "{,}"))
        macro("YearProveMean", f"{mean:.0f}")
        macro("YearProveSd", f"{sd:.0f}")
        macro("YearProveFirst", f"{first:.0f}")
        macro("YearProveSecond", f"{second:.0f}")
        macro("YearVerifyMean", f"{float(y['verify_mean_ms']):.1f}")
        macro("YearWallHours", f"{float(y['wall_s']) / 3600:.2f}")
        macro("YearReplaySeconds", f"{float(y['replay_s']):.1f}")
        macro("YearTamperTested", f"{int(float(y['tampered_tested'])):,}".replace(",", "{,}"))
        macro("YearTamperRejected", f"{int(float(y['tampered_rejected'])):,}".replace(",", "{,}"))
        macro("YearBulletinMB", f"{float(y['bulletin_bytes']) / 1e6:.2f}")
        macro("YearMaxErr", f"{max(errs):.0f}")
        macro("YearRan", "1")
    else:
        macro("YearRan", "0")

    # appendix table: every measured configuration of the step circuit
    step = load("step.csv")
    lines = [r"\begin{tabular}{@{}rrrrrrr@{}}", r"\toprule",
             r"$L$ & $B$ & Constraints & Setup (s) & Prove (ms) & Verify (ms) & Heap (GB) \\", r"\midrule"]
    seen = set()
    for r in step:
        key = (r["L"], r["B"])
        if key in seen:
            continue
        seen.add(key)
        lines.append(rf"{r['L']} & {r['B']} & {int(float(r['constraints'])):,} & {float(r['setup_s']):.1f} & "
                     rf"{float(r['prove_ms']):.0f} $\pm$ {float(r['prove_sd_ms']):.0f} & {float(r['verify_ms']):.2f} & "
                     rf"{float(r['prove_heap_mb']) / 1024:.2f} \\".replace(",", "{,}"))
    lines += [r"\bottomrule", r"\end{tabular}"]
    (OUT / "tab_sweep.tex").write_text("\n".join(lines) + "\n", encoding="utf-8")
    (OUT / "numbers.tex").write_text("\n".join(out) + "\n", encoding="utf-8")


if __name__ == "__main__":
    OUT.mkdir(parents=True, exist_ok=True)
    for fn in (fig_cost, fig_accuracy, fig_baselines, fig_sampler, write_numbers):
        fn()
        print("wrote", fn.__name__)
