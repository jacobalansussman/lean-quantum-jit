#!/usr/bin/env python3
"""Regenerate the three figures of paper/main.tex from results/*.json.

    python paper/make_figures.py

Every plotted number is read from a JSON file in results/ (no hard-coded data):

    fig_routing.pdf       results/routing_bench.json         (sim/routing_bench.py)
    fig_surface.pdf       results/qec_dead_qubit.json        (sim/qec_dead_qubit_bench.py)
    fig_qldpc.pdf         results/self_healing_qldpc.json    (sim/self_healing_qldpc_bench.py)

Error bars are 95% Wilson score intervals on the raw failure counts.
"""
from __future__ import annotations

import json
import math
from collections import defaultdict
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
RES = ROOT / "results"
FIG = Path(__file__).resolve().parent / "figures"

# Categorical colours in fixed slot order (validated for colour-vision-deficiency separation).
BLUE, ORANGE, AQUA, YELLOW = "#257de0", "#f47230", "#00b894", "#f2a600"
INK, INK2, GRID = "#191919", "#666666", "#e4e4e4"

plt.rcParams.update({
    "font.size": 8, "axes.titlesize": 8.5, "axes.labelsize": 8, "legend.fontsize": 7.5,
    "xtick.labelsize": 7.5, "ytick.labelsize": 7.5,
    "text.color": INK, "axes.labelcolor": INK2, "xtick.color": INK2, "ytick.color": INK2,
    "axes.edgecolor": "#bbbbbb", "axes.linewidth": 0.6,
    "axes.spines.top": False, "axes.spines.right": False,
    "axes.grid": True, "grid.color": GRID, "grid.linewidth": 0.6, "axes.axisbelow": True,
    "legend.frameon": False, "savefig.bbox": "tight", "savefig.dpi": 300, "pdf.fonttype": 42,
})


def wilson(k: int, n: int, z: float = 1.959964) -> tuple[float, float]:
    """95% Wilson score interval for a binomial proportion."""
    if n == 0:
        return 0.0, 1.0
    p = k / n
    den = 1 + z * z / n
    mid = (p + z * z / (2 * n)) / den
    half = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / den
    return max(0.0, mid - half), min(1.0, mid + half)


def save(fig, stem: str) -> None:
    FIG.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIG / f"{stem}.pdf")
    fig.savefig(FIG / f"{stem}.png")
    plt.close(fig)
    print("wrote", FIG / f"{stem}.pdf")


# --------------------------------------------------------------------------------------
# Figure 1: routing benchmark, native two-qubit gates by circuit family
# --------------------------------------------------------------------------------------
def fig_routing() -> None:
    runs = json.loads((RES / "routing_bench.json").read_text())["runs"]
    series = [
        ("qiskit_o3_free", "Qiskit O3, stock (free layout)", YELLOW),
        ("qiskit_o3", "Qiskit O3, layout pinned", ORANGE),
        ("pytket_o2", "pytket routing, placement pinned", AQUA),
        ("tier1_v2", "this work (v2), layout pinned", BLUE),
    ]
    fam_label = {
        "Clifford_T_PhaseGadget": "Parametric\nphase gadgets",
        "QAOA_MaxCut_2Layer": "QAOA-style\n2 cost layers",
        "Trotter_Ising_Chain": "Ising-style\nTrotter",
        "GHZ_Entangling_Ladder": "GHZ-style\nladder",
    }
    by_fam: dict[str, list[dict]] = defaultdict(list)
    for r in runs:
        by_fam[r["family"]].append(r)
    fams = [f for f in fam_label if f in by_fam]

    fig, ax = plt.subplots(figsize=(7.0, 2.7))
    width, gap = 0.19, 0.015
    for si, (key, label, color) in enumerate(series):
        xs, ys = [], []
        for fi, fam in enumerate(fams):
            vals = [r[key]["two_q"] for r in by_fam[fam]]
            xs.append(fi + (si - 1.5) * (width + gap))
            ys.append(sum(vals) / len(vals))
        ax.bar(xs, ys, width=width, color=color, label=label, linewidth=0)
        for x, y in zip(xs, ys):
            ax.text(x, y + 6, f"{y:.0f}", ha="center", va="bottom", fontsize=6.8, color=INK)
    n_per = len(by_fam[fams[0]])
    ax.set_xticks(range(len(fams)))
    ax.set_xticklabels([fam_label[f] for f in fams])
    ax.set_ylabel(f"mean native two-qubit gates\n(lower is better; {n_per} instances per family)")
    ax.grid(axis="x", visible=False)
    ax.set_ylim(0, 450)
    ax.legend(loc="lower left", bbox_to_anchor=(0.0, 1.01), ncol=2, handlelength=1.1,
              columnspacing=1.2, borderaxespad=0.0)
    save(fig, "fig_routing")


# --------------------------------------------------------------------------------------
# Figure 2: rotated surface code with one dead data qubit (Stim + PyMatching)
# --------------------------------------------------------------------------------------
def fig_surface() -> None:
    res = json.loads((RES / "qec_dead_qubit.json").read_text())["results"]
    panels = [
        ("patch_surgery", 7,
         "(a) d = 7, bulk and merged checks"),
        ("super_ablation_d6", 6,
         "(b) d = 6, super-stabilizer order only"),
    ]
    modes = [
        ("healthy", "no dead qubit", INK2, "o", ":"),
        ("good", "gauge-aligned order", BLUE, "s", "-"),
        ("bad", "comparison order", ORANGE, "D", "-"),
    ]
    fig, axes = plt.subplots(1, 2, figsize=(7.0, 2.75), sharey=True)
    for ax, (exp, d, title) in zip(axes, panels):
        for mode, label, color, marker, ls in modes:
            pts = sorted((r for r in res if r["experiment"] == exp and r["d"] == d and r["mode"] == mode),
                         key=lambda r: r["p"])
            ps = [r["p"] for r in pts]
            ler = [r["failures"] / r["shots"] for r in pts]
            lo = [wilson(r["failures"], r["shots"])[0] for r in pts]
            hi = [wilson(r["failures"], r["shots"])[1] for r in pts]
            ax.errorbar(ps, ler, yerr=[[a - b for a, b in zip(ler, lo)], [b - a for a, b in zip(ler, hi)]],
                        color=color, marker=marker, markersize=4, linewidth=1.6, linestyle=ls,
                        capsize=2, elinewidth=0.9, label=label, markeredgecolor="white", markeredgewidth=0.6)
        ax.set_xscale("log")
        ax.set_yscale("log")
        ax.set_title(title, loc="left", color=INK)
        ax.set_xlabel("physical error rate p")
        ax.set_xticks([1e-3, 2e-3, 3e-3, 5e-3])
        ax.set_xticklabels(["0.001", "0.002", "0.003", "0.005"])
        ax.minorticks_off()
    axes[0].set_ylabel("logical error probability\n(Z memory, d rounds)")
    axes[1].legend(loc="lower right")
    fig.subplots_adjust(wspace=0.08)
    save(fig, "fig_surface")


# --------------------------------------------------------------------------------------
# Figure 3: Gross / Two-Gross block failure probability at p = 0.005 (Stim + BP+OSD)
# --------------------------------------------------------------------------------------
def fig_qldpc() -> None:
    data = json.loads((RES / "self_healing_qldpc.json").read_text())
    rows = [b for b in data["bposd_benchmarks"] if abs(b["p"] - 0.005) < 1e-9]
    label = {
        "gross_healthy": "intact", "gross_dead1": "1 dead", "gross_dead2": "2 dead",
        "gross_dead3": "3 dead", "gross_dead5": "5 dead",
        "twogross_healthy": "intact", "twogross_dead1": "1 dead",
        "twogross_dead3": "3 dead", "twogross_dead5": "5 dead",
    }
    rows = [b for b in rows if b["config"] in label]
    fig, ax = plt.subplots(figsize=(7.0, 2.8))
    floor = 5e-5
    for off, key, name, color, marker in ((-0.14, "good", "L/R-interleaved CNOT order", BLUE, "s"),
                                          (+0.14, "bad", "block-grouped CNOT order", ORANGE, "D")):
        first = True
        for i, b in enumerate(rows):
            k, n = b[key]["block_failures"], b[key]["shots"]
            lo, hi = wilson(k, n)
            x = i + off
            if k == 0:
                # zero observed failures: draw the 95% upper limit only
                ax.plot([x, x], [floor, hi], color=color, linewidth=0.9)
                ax.plot([x], [hi], marker="_", color=color, markersize=7)
                ax.plot([x], [floor], marker="v", color=color, markersize=4, markerfacecolor="white")
            else:
                p = k / n
                ax.errorbar([x], [p], yerr=[[p - max(lo, floor)], [hi - p]], color=color, marker=marker,
                            markersize=4.5, capsize=2, elinewidth=0.9, linewidth=0,
                            label=name if first else None, markeredgecolor="white", markeredgewidth=0.6)
                first = False
            ax.text(x, hi * 1.25, f"{k}", ha="center", va="bottom", fontsize=6.8, color=INK)
    ax.axvline(sum(1 for b in rows if b["config"].startswith("gross")) - 0.5, color="#bbbbbb", linewidth=0.6)
    ax.set_yscale("log")
    ax.set_ylim(floor * 0.8, 0.45)
    n_gross = sum(1 for b in rows if b["config"].startswith("gross"))
    ax.text((n_gross - 1) / 2, 0.3, "Gross [[144,12,12]], dead data qubits", ha="center", va="center", color=INK2)
    ax.text((n_gross + len(rows) - 1) / 2, 0.3, "Two-Gross [[288,12,18]]", ha="center", va="center", color=INK2)
    ax.set_xticks(range(len(rows)))
    ax.set_xticklabels([label[b["config"]] for b in rows])
    ax.grid(axis="x", visible=False)
    n_g, n_t = data["gross_shots"], data["twogross_shots"]
    ax.set_ylabel(f"block failure probability at p = 0.005\n(numbers: failures of {n_g} / {n_t} shots)")
    ax.legend(loc="lower left", bbox_to_anchor=(0.0, 1.01), ncol=2, borderaxespad=0.0)
    save(fig, "fig_qldpc")


def main() -> None:
    fig_routing()
    fig_surface()
    fig_qldpc()


if __name__ == "__main__":
    main()
