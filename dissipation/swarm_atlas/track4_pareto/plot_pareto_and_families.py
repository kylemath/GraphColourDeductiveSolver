#!/usr/bin/env python3
"""Plot the Track 4 Rule-vs-Configuration Pareto Frontier and Degree-Edit Family C-Contraction Results."""

import json
from pathlib import Path
import matplotlib.pyplot as plt
import numpy as np

BASE_DIR = Path("/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto")
PARETO_JSON = BASE_DIR / "pareto_results.json"
FAMILY_JSON = BASE_DIR / "work" / "family_test.json"
OUT_PNG = BASE_DIR / "pareto_and_family_contractions.png"
OUT_PDF = BASE_DIR / "pareto_and_family_contractions.pdf"


def load_data():
    """Load Pareto frontier and family contraction JSON results."""
    with PARETO_JSON.open() as f:
        pareto = json.load(f)
    with FAMILY_JSON.open() as f:
        families = json.load(f)
    return pareto, families


def style_axes(ax, panel_letter):
    """Apply clean-scientific-figures styling to an axes object."""
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.tick_params(direction="out", length=4, width=0.9)
    ax.grid(axis="y", linestyle=":", alpha=0.35, color="#999999", zorder=0)
    ax.text(
        -0.10,
        1.04,
        panel_letter,
        transform=ax.transAxes,
        fontsize=13,
        fontweight="bold",
        va="bottom",
        ha="right",
    )


def plot_panel_a(ax, pareto):
    """Panel A: Rule-vs-Configuration Pareto Frontier (588 to 633 active configs)."""
    rsst = pareto["rsst_frontier"]
    ext = pareto["ext_frontier"]
    mixed = pareto["mixed_frontier"]
    baselines = {b["label"]: b for b in pareto["baselines"]}

    rsst_x = [p["active_cfgs"] for p in rsst]
    rsst_y = [p["mirror_check"]["total_parts"] for p in rsst]

    # Prepend shared anchor (588, 594) from rsst_k0 to External [633:] curve
    ext_x = [rsst_x[0]] + [p["active_cfgs"] for p in ext]
    ext_y = [rsst_y[0]] + [p["mirror_check"]["total_parts"] for p in ext]

    mixed_x = [p["active_cfgs"] for p in mixed]
    mixed_y = [p["mirror_check"]["total_parts"] for p in mixed]

    b588 = baselines["baseline_588_604"]
    b598 = baselines["baseline_598_534"]

    ax.plot(
        rsst_x,
        rsst_y,
        color="#1f4e78",
        marker="o",
        markersize=6.5,
        linewidth=2.2,
        label="RSST45 frontier",
        zorder=4,
    )
    ax.plot(
        ext_x,
        ext_y,
        color="#d95f02",
        marker="s",
        markersize=6.0,
        linewidth=2.0,
        linestyle="--",
        label="External [633:] frontier",
        zorder=3,
    )
    ax.plot(
        mixed_x,
        mixed_y,
        color="#1b9e77",
        marker="D",
        markersize=8.5,
        markerfacecolor="none",
        markeredgewidth=2.0,
        linestyle="none",
        label="Mixed frontier",
        zorder=5,
    )
    ax.plot(
        [b588["sep"]["active_cfgs"]],
        [b588["mirror_check"]["total_parts"]],
        color="#333333",
        marker="^",
        markersize=8.5,
        linestyle="none",
        label="Outside 588 baseline",
        zorder=5,
    )
    ax.plot(
        [b598["sep"]["active_cfgs"]],
        [b598["mirror_check"]["total_parts"]],
        color="#c51b7d",
        marker="*",
        markersize=11.0,
        linestyle="none",
        label="beat_633 baseline",
        zorder=5,
    )

    ax.set_xlabel("Active Reducible Configurations")
    ax.set_ylabel("Discharging Rule Parts")
    ax.set_title("Rule-vs-Configuration Pareto Frontier", fontsize=11, pad=8)
    ax.set_xlim(585, 636)
    ax.set_ylim(0, 760)
    ax.legend(loc="upper right", frameon=True, framealpha=0.92, edgecolor="none", fontsize=9)
    style_axes(ax, "A")


def plot_panel_b(ax, pareto):
    """Panel B: Rule Part Breakdown Along the RSST45 Frontier."""
    rsst = pareto["rsst_frontier"]
    x = np.arange(len(rsst))

    drule = np.array([p["mirror_check"]["drule_parts"] for p in rsst])
    sp = np.array([p["mirror_check"]["sp_parts"] for p in rsst])
    st = np.array(
        [p["mirror_check"]["stm_parts"] + p["mirror_check"]["stp_parts"] for p in rsst]
    )
    mirror_classes = np.array(
        [37 + p["mirror_check"]["unique_extra_orbits"] for p in rsst]
    )

    labels = []
    for i, p in enumerate(rsst):
        cfg = p["active_cfgs"]
        if i == 0:
            labels.append(f"{cfg}\n(k=0)")
        elif i == len(rsst) - 1:
            labels.append(f"{cfg}\n(k=45)")
        else:
            labels.append(str(cfg))

    width = 0.62
    ax.bar(x, drule, width=width, color="#2b5c8f", label="Core drule (71)", zorder=2)
    ax.bar(
        x, sp, width=width, bottom=drule, color="#6baed6", label="SP_ parts", zorder=2
    )
    ax.bar(
        x,
        st,
        width=width,
        bottom=drule + sp,
        color="#fd8d3c",
        label="ST_ parts",
        zorder=2,
    )
    ax.plot(
        x,
        mirror_classes,
        color="#222222",
        marker="o",
        markersize=5.0,
        linestyle="--",
        linewidth=1.8,
        label="Mirror classes",
        zorder=4,
    )

    ax.set_xticks(x)
    ax.set_xticklabels(labels, fontsize=8.5)
    ax.set_xlabel("Active Reducible Configurations (RSST45 Frontier)")
    ax.set_ylabel("Count (Rule Parts or Mirror Classes)")
    ax.set_title("Part Composition Across RSST45 Frontier", fontsize=11, pad=8)
    ax.set_ylim(0, 750)
    ax.legend(loc="upper right", frameon=True, framealpha=0.92, edgecolor="none", fontsize=9)
    style_axes(ax, "B")


def compute_family_metrics(fam):
    """Extract summary metrics for Panel C from a family entry in family_test.json."""
    d_reducible = fam["kinds"]["D"]
    non_d = fam["non_d_count"]
    summary = fam["summary_counts"]
    modal_covered = summary.get("C|C-REDUCIBLE", 0) + summary.get("C_merge|C-REDUCIBLE", 0)
    best_single = fam["best_single_kc"]["covered"]
    zero_ii = sum(
        1
        for m in fam["members"]
        if not m["D"] and m.get("cfast_search_II_working", 0) == 0
    )
    common_ii = fam["common_all_non_d_count"]
    return [d_reducible, non_d, modal_covered, best_single, zero_ii, common_ii]


def plot_panel_c(ax, families):
    """Panel C: Degree-Edit Family C-Contraction Outcomes."""
    f1 = families["family_1"]
    f2 = families["family_2"]

    cats = [
        "D-reducible",
        "Non-D total",
        "Modal X*\n(I0-I3)",
        "Best single\nI-I",
        "Zero I-I\n(need R-I)",
        "Common I-I\n(all)",
    ]
    v1 = compute_family_metrics(f1)
    v2 = compute_family_metrics(f2)

    x = np.arange(len(cats))
    width = 0.36
    b1 = ax.bar(
        x - width / 2,
        v1,
        width=width,
        color="#1f4e78",
        label=f"Family #1 (m={f1['m']}, n={f1['size']})",
        zorder=2,
    )
    b2 = ax.bar(
        x + width / 2,
        v2,
        width=width,
        color="#d95f02",
        label=f"Family #2 (m={f2['m']}, n={f2['size']})",
        zorder=2,
    )

    for bars in (b1, b2):
        for bar in bars:
            h = bar.get_height()
            ax.text(
                bar.get_x() + bar.get_width() / 2,
                h + 0.45,
                str(int(h)),
                ha="center",
                va="bottom",
                fontsize=8.5,
                color="#222222",
            )

    ax.set_xticks(x)
    ax.set_xticklabels(cats, fontsize=8.5)
    ax.set_xlabel("Contraction Evaluation Category")
    ax.set_ylabel("Configuration Members")
    ax.set_title("Degree-Edit Family C-Contraction Outcomes", fontsize=11, pad=8)
    ax.set_ylim(0, 28)
    ax.legend(loc="upper right", frameon=True, framealpha=0.92, edgecolor="none", fontsize=9)
    style_axes(ax, "C")


def plot_panel_d(ax, families):
    """Panel D: Top Canonical I-I Contraction Coverage (|X| <= 4)."""
    f1 = families["family_1"]
    f2 = families["family_2"]

    c1 = f1["kc_candidate_coverage"][:15]
    c2 = f2["kc_candidate_coverage"][:15]

    ranks1 = np.arange(1, len(c1) + 1)
    cov1 = [100.0 * row["kc_covered"] / f1["non_d_count"] for row in c1]

    ranks2 = np.arange(1, len(c2) + 1)
    cov2 = [100.0 * row["kc_covered"] / f2["non_d_count"] for row in c2]

    ax.axhline(
        100.0,
        color="#666666",
        linestyle=":",
        linewidth=1.5,
        label="Full non-D coverage (100%)",
        zorder=1,
    )
    ax.plot(
        ranks1,
        cov1,
        color="#1f4e78",
        marker="o",
        markersize=5.5,
        linewidth=2.0,
        label=f"Family #1 (m={f1['m']}, {f1['non_d_count']} non-D)",
        zorder=3,
    )
    ax.plot(
        ranks2,
        cov2,
        color="#d95f02",
        marker="s",
        markersize=5.5,
        linestyle="--",
        linewidth=2.0,
        label=f"Family #2 (m={f2['m']}, {f2['non_d_count']} non-D)",
        zorder=3,
    )

    ax.set_xticks(np.arange(1, 16, 2))
    ax.set_xlabel("Canonical I-I Candidate Rank (|X| <= 4)")
    ax.set_ylabel("Non-D Members Reduced (%)")
    ax.set_title("Top Canonical I-I Contraction Coverage", fontsize=11, pad=8)
    ax.set_xlim(0.5, 15.5)
    ax.set_ylim(0, 125)
    ax.legend(loc="upper right", frameon=True, framealpha=0.92, edgecolor="none", fontsize=9)
    style_axes(ax, "D")


def main():
    pareto, families = load_data()

    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "font.size": 10,
            "axes.labelsize": 10,
            "axes.titlesize": 11,
            "xtick.labelsize": 9,
            "ytick.labelsize": 9,
        }
    )

    fig, axes = plt.subplots(2, 2, figsize=(12.5, 9.2), dpi=300, constrained_layout=True)
    plot_panel_a(axes[0, 0], pareto)
    plot_panel_b(axes[0, 1], pareto)
    plot_panel_c(axes[1, 0], families)
    plot_panel_d(axes[1, 1], families)

    fig.savefig(OUT_PNG, dpi=300)
    fig.savefig(OUT_PDF)
    plt.close(fig)
    print(f"Saved {OUT_PNG} and {OUT_PDF}")


if __name__ == "__main__":
    main()
