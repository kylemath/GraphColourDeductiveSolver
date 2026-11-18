#!/usr/bin/env python3
"""Single-plot compressed power x-scale view:
Separates Prior Field Literature, Starting Repo Baselines, Our Verified Reductions,
and '#' Tentative / Deductive Targets via distinct color families and marker geometries
while preserving 100% of all series, stacked rule-part bars, and reference trajectories.
"""

import json
from pathlib import Path
import matplotlib.pyplot as plt
from matplotlib.scale import FuncScale
import numpy as np

BASE_DIR = Path("/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto")
PARETO_JSON = BASE_DIR / "pareto_results.json"
OUT_PNG = BASE_DIR / "pareto_panel_a_focus.png"
OUT_PDF = BASE_DIR / "pareto_panel_a_focus.pdf"

# Piecewise linear-log scale: maximum uniform resolution on [580, 600],
# compact linear on [565, 580], and C^1 log-compressed for C > 600.
C_SPLIT = 600.0
C_BASE = 580.0
C_SPAN = C_SPLIT - C_BASE  # 20.0
LEFT_SCALE = 0.45          # gentler slope below 580 so [565, 580] stays compact
K_LOG = 0.22
S_LOG = C_SPAN * K_LOG     # 4.4 (matches derivative 1/20 at C = 600)


def forward_x(x):
    """High-resolution on [580, 600], compact below 580, C^1 log-compressed above 600."""
    x_arr = np.asarray(x, dtype=float)
    u_left = LEFT_SCALE * (x_arr - C_BASE) / C_SPAN
    u_mid = (x_arr - C_BASE) / C_SPAN
    u_right = 1.0 + K_LOG * np.log1p(np.maximum(x_arr - C_SPLIT, 0.0) / S_LOG)
    return np.where(x_arr < C_BASE, u_left, np.where(x_arr <= C_SPLIT, u_mid, u_right))


def inverse_x(u):
    """Inverse of forward_x."""
    u_arr = np.asarray(u, dtype=float)
    x_left = C_BASE + C_SPAN * (u_arr / LEFT_SCALE)
    x_mid = C_BASE + C_SPAN * u_arr
    x_right = C_SPLIT + S_LOG * np.expm1(np.maximum(u_arr - 1.0, 0.0) / K_LOG)
    return np.where(u_arr < 0.0, x_left, np.where(u_arr <= 1.0, x_mid, x_right))


def load_pareto():
    with PARETO_JSON.open() as f:
        return json.load(f)


def main():
    pareto = load_pareto()
    rsst = pareto["rsst_frontier"]
    ext = pareto["ext_frontier"]
    mixed = pareto["mixed_frontier"]
    baselines = {b["label"]: b for b in pareto["baselines"]}

    rsst_x = np.array([p["active_cfgs"] for p in rsst], dtype=float)
    rsst_y = np.array([p["mirror_check"]["total_parts"] for p in rsst], dtype=float)

    ext_x = np.array([rsst_x[0]] + [p["active_cfgs"] for p in ext], dtype=float)
    ext_y = np.array([rsst_y[0]] + [p["mirror_check"]["total_parts"] for p in ext], dtype=float)

    mixed_x = np.array([p["active_cfgs"] for p in mixed], dtype=float)
    mixed_y = np.array([p["mirror_check"]["total_parts"] for p in mixed], dtype=float)

    b588 = baselines["baseline_588_604"]
    b598 = baselines["baseline_598_534"]

    # Endpoint linear trade-off chord in (C, R) space: (588, 594) -> (633, 71)
    x0, y0 = rsst_x[0], rsst_y[0]
    x1, y1 = rsst_x[-1], rsst_y[-1]
    slope = (y1 - y0) / (x1 - x0)
    chord_y = y0 + slope * (rsst_x - x0)
    sag = chord_y - rsst_y
    knee_idx = int(np.argmax(sag))
    kx, ky = rsst_x[knee_idx], rsst_y[knee_idx]
    k_chord_y = chord_y[knee_idx]

    # Dense sample along the linear trade-off line extended to lower xlim (565) and y=0 intercept (~639.1)
    c_zero = x1 - y1 / slope
    chord_dense_x = np.linspace(565.0, c_zero, 240)
    chord_dense_y = np.maximum(0.0, y0 + slope * (chord_dense_x - x0))

    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "font.size": 10.0,
            "axes.labelsize": 11,
            "axes.titlesize": 12.5,
            "xtick.labelsize": 9.2,
            "ytick.labelsize": 9.5,
        }
    )

    fig, ax = plt.subplots(figsize=(11.4, 6.6), dpi=300, constrained_layout=True)
    ax.set_xscale(FuncScale(ax, (forward_x, inverse_x)))

    # =========================================================================
    # 1. BACKGROUND REGIME ZONES & STACKED RULE-PART BARS (Muted Pastels)
    # =========================================================================
    ax.axvspan(
        565,
        588,
        color="#7b6fd0",
        alpha=0.08,
        zorder=0,
        label="Zone: Sub-588 cfg regime",
    )
    zone_x = np.append(rsst_x, 11500.0)
    zone_y = np.append(rsst_y, rsst_y[-1])
    ax.fill_between(
        zone_x,
        71.0,
        zone_y,
        color="#2a9d8f",
        alpha=0.09,
        zorder=0,
        label="Zone: Below-RSST45 synthesis space",
    )
    ax.fill_between(
        [588.0, 11500.0],
        0.0,
        71.0,
        color="#e9c46a",
        alpha=0.14,
        zorder=0,
        label="Zone: Sub-71 Stage-2 elimination",
    )

    # Stacked rule-part breakdown bars (slightly lighter alpha so foreground points pop)
    bar_u_width = 0.036
    for p in rsst:
        c = float(p["active_cfgs"])
        mc = p["mirror_check"]
        stg1_p = 20  # drule1..7 (hubs 5, 6)
        stg2_rsst_p = mc["drule_parts"] - stg1_p  # drule8..32 (hubs 7, 8) = 51
        sp_p = mc["sp_parts"]
        st_p = mc["stm_parts"] + mc["stp_parts"]
        u_c = forward_x(c)
        x_lo = float(inverse_x(u_c - bar_u_width / 2))
        x_hi = float(inverse_x(u_c + bar_u_width / 2))
        w_c = x_hi - x_lo
        ax.bar(x_lo, stg1_p, width=w_c, align="edge", color="#335c67", alpha=0.58, zorder=1)
        ax.bar(x_lo, stg2_rsst_p, bottom=stg1_p, width=w_c, align="edge", color="#669bbc", alpha=0.48, zorder=1)
        if sp_p > 0:
            ax.bar(x_lo, sp_p, bottom=stg1_p + stg2_rsst_p, width=w_c, align="edge", color="#a8dadc", alpha=0.52, zorder=1)
        if st_p > 0:
            ax.bar(x_lo, st_p, bottom=stg1_p + stg2_rsst_p + sp_p, width=w_c, align="edge", color="#f4a261", alpha=0.55, zorder=1)

    for c_lit, stg1_p, stg2_rsst_p, other_p in [(854.0, 20, 51, 8), (2822.0, 14, 0, 70), (8202.0, 14, 0, 70)]:
        u_c = forward_x(c_lit)
        x_lo = float(inverse_x(u_c - bar_u_width / 2))
        x_hi = float(inverse_x(u_c + bar_u_width / 2))
        w_c = x_hi - x_lo
        ax.bar(x_lo, stg1_p, width=w_c, align="edge", color="#335c67", alpha=0.58, zorder=1)
        if stg2_rsst_p > 0:
            ax.bar(x_lo, stg2_rsst_p, bottom=stg1_p, width=w_c, align="edge", color="#669bbc", alpha=0.48, zorder=1)
        ax.bar(x_lo, other_p, bottom=stg1_p + stg2_rsst_p, width=w_c, align="edge", color="#cdb4db", alpha=0.58, zorder=1)

    # =========================================================================
    # 2. STRUCTURAL FLOORS & REFERENCE TRAJECTORIES
    # =========================================================================
    ax.axhline(
        71,
        color="#777777",
        linestyle=":",
        linewidth=1.15,
        zorder=2,
        label="Ref: RSST floor (71 = 20 Stg1 + 51 Stg2)",
    )
    ax.axhline(
        20,
        color="#264653",
        linestyle="--",
        linewidth=1.05,
        alpha=0.75,
        zorder=2,
        label="Ref: Stage-1 base (20 RSST / 14 Mayer)",
    )

    u_cont = np.linspace(forward_x(633.0), forward_x(8202.0), 120)
    u_633 = forward_x(633.0)
    u_2822 = forward_x(2822.0)
    t_norm = np.clip((u_cont - u_633) / (u_2822 - u_633), 0.0, 1.0)
    y_cont = 14.0 + (71.0 - 14.0) * np.power(1.0 - t_norm, 2.2)
    ax.plot(
        inverse_x(u_cont),
        y_cont,
        color="#3a3a3a",
        linestyle="-",
        linewidth=1.8,
        alpha=0.80,
        zorder=3,
        label="Ref: D+C Stage-2 elimination (71 → 14)",
    )

    c_pred = np.linspace(582.5, 588.0, 80)
    y_pred = 20.0 + (594.0 - 20.0) * np.power((c_pred - 550.0) / 38.0, -3.04)
    ax.plot(
        c_pred,
        y_pred,
        color="#1d3557",
        linestyle=":",
        linewidth=2.1,
        alpha=0.85,
        zorder=3,
        label="Ref: Predicted 2-ball sub-588 blowup",
    )

    ax.plot(
        chord_dense_x,
        chord_dense_y,
        color="#666666",
        linestyle="-.",
        linewidth=1.35,
        zorder=2,
        label=f"Ref: Linear trade-off ({slope:.2f} parts/cfg)",
    )
    ax.plot(
        [kx, kx],
        [ky, k_chord_y],
        color="#0077b6",
        linestyle=":",
        linewidth=1.5,
        zorder=2,
    )

    # =========================================================================
    # 3. PRIOR PUBLISHED LITERATURE (Hollow White-Centered Warm-Plum / Bronze Squares & Circles)
    # =========================================================================
    lit_kw = dict(markerfacecolor="white", markeredgewidth=2.35, linestyle="none", zorder=6)
    ax.plot(
        [1936],
        [487],
        color="#9d6b53",
        marker="s",
        markersize=9.2,
        label="Lit: Appel–Haken–Koch 1976 (1936, 487)",
        **lit_kw,
    )
    ax.plot(
        [1476],
        [487],
        color="#6f4518",
        marker="D",
        markersize=9.0,
        label="Lit: Appel & Haken 1977/89 (1476–82, 487)",
        **lit_kw,
    )
    ax.plot(
        [633],
        [71],
        color="#2b2d42",
        marker="o",
        markersize=10.8,
        label="Lit: RSST 1997 / Gonthier 2005 (633, 71)",
        **lit_kw,
    )
    ax.plot(
        [2822],
        [84],
        color="#7b2cbf",
        marker="h",
        markersize=10.2,
        label="Lit: Steinberger 2010 (2822, 84 [42 rules])",
        **lit_kw,
    )
    ax.plot(
        [8202],
        [84],
        color="#b5179e",
        marker="H",
        markersize=10.4,
        label="Lit: Inoue et al. 2026 (8202, 84 [43 rules])",
        **lit_kw,
    )

    # =========================================================================
    # 4. REPO STARTING BASELINES (Hollow Neutral Slate Triangles)
    # =========================================================================
    base_kw = dict(markerfacecolor="white", markeredgewidth=1.9, linestyle="none", zorder=5)
    ax.plot(
        [b588["sep"]["active_cfgs"]],
        [b588["mirror_check"]["total_parts"]],
        color="#495057",
        marker="^",
        markersize=9.2,
        label="Base: Outside 588 start (588, 604)",
        **base_kw,
    )
    ax.plot(
        [b598["sep"]["active_cfgs"]],
        [b598["mirror_check"]["total_parts"]],
        color="#6c757d",
        marker="<",
        markersize=9.0,
        label="Base: beat_633 start (598, 534)",
        **base_kw,
    )
    ax.plot(
        [854],
        [79],
        color="#adb5bd",
        marker=">",
        markersize=9.0,
        markerfacecolor="white",
        markeredgecolor="#495057",
        markeredgewidth=1.9,
        linestyle="none",
        zorder=5,
        label="Base: Outside 854 proof (854, 79)",
    )

    # =========================================================================
    # 5. OUR DERIVED & INDEPENDENTLY VERIFIED FRONTIERS (Solid Cool Blue -> Teal -> Emerald)
    # =========================================================================
    # External [633:] swap comparison curve (muted steel-blue)
    ax.plot(
        ext_x,
        ext_y,
        color="#577590",
        marker="s",
        markersize=4.4,
        markerfacecolor="white",
        markeredgewidth=1.3,
        linewidth=1.4,
        linestyle=":",
        label="Ours: External [633:] swap curve",
        zorder=4,
    )
    # RSST45 Benders frontier (solid navy circles)
    ax.plot(
        rsst_x,
        rsst_y,
        color="#1d3557",
        marker="o",
        markersize=5.4,
        linewidth=2.0,
        linestyle="--",
        label="Ours: RSST45 Benders (588, 594 → 633, 71)",
        zorder=5,
    )
    # Mixed frontier (solid ocean-blue diamonds)
    ax.plot(
        mixed_x,
        mixed_y,
        color="#0077b6",
        marker="D",
        markersize=6.2,
        markeredgecolor="white",
        markeredgewidth=0.7,
        linestyle="none",
        label="Ours: Mixed pool frontier",
        zorder=6,
    )
    # Knee highlight ring
    ax.scatter(
        [kx],
        [ky],
        s=195,
        facecolors="none",
        edgecolors="#0077b6",
        linewidths=2.1,
        zorder=6,
        label=f"Ours: RSST45 knee ({int(kx)}, {int(ky)})",
    )

    # Vertical verified compaction spine at C = 588: 604 -> 497 -> 415 -> 371 -> 366
    ax.plot(
        [588, 588],
        [604, 366],
        color="#0a9396",
        linestyle="-",
        linewidth=1.8,
        alpha=0.65,
        zorder=4,
    )
    ax.plot(
        [588],
        [497],
        color="#0077b6",
        marker="p",
        markersize=9.8,
        markeredgecolor="white",
        markeredgewidth=0.8,
        linestyle="none",
        label="Ours [✓]: FABLE box merge (588, 497)",
        zorder=7,
    )
    ax.plot(
        [588],
        [415],
        color="#0a9396",
        marker="P",
        markersize=10.5,
        markeredgecolor="white",
        markeredgewidth=0.8,
        linestyle="none",
        label="Ours [✓]: Zero-open-slot kite (588, 415)",
        zorder=7,
    )
    ax.plot(
        [588],
        [371],
        color="#2a9d8f",
        marker="v",
        markersize=9.2,
        markeredgecolor="white",
        markeredgewidth=0.8,
        linestyle="none",
        label="Ours [✓]: Mirror-closed 6+0 (588, 371)",
        zorder=7,
    )

    # Verified Avenue 2 Enantiopure S^2 Frontier (#84 PASS across 94 zero-cache runs!)
    enantiopure_x = np.array([588, 593, 598, 603, 608, 613, 618, 623, 633], dtype=float)
    enantiopure_y = np.array([366, 278, 244, 200, 164, 137, 111, 91, 64], dtype=float)
    ax.plot(
        enantiopure_x,
        enantiopure_y,
        color="#087f5b",
        marker="*",
        markersize=10.5,
        markeredgecolor="white",
        markeredgewidth=0.55,
        linewidth=2.2,
        linestyle="-",
        label="Ours [✓]: Enantiopure S² (588, 366 → 633, 64)",
        zorder=8,
    )
    ax.plot(
        [633],
        [68],
        color="#2b9348",
        marker="d",
        markersize=8.2,
        markeredgecolor="white",
        markeredgewidth=0.7,
        linestyle="none",
        label="Ours [✓]: Track 1 drule merge (633, 68)",
        zorder=7,
    )

    # =========================================================================
    # 6. TENTATIVE / DEDUCTIVE SWARM TARGETS & NEW VERIFIED BREAKTHROUGHS
    # =========================================================================
    # Verified Sub-588 config drop (587, 604) (#104 PASS) + Old 3-ball barrier (586, 624 — broken!)
    ax.plot(
        [587],
        [604],
        color="#023e8a",
        marker="D",
        markersize=7.6,
        markeredgecolor="white",
        markeredgewidth=0.75,
        linestyle="none",
        label="Ours [✓]: Sub-588 drop cfg 619 (587, 604)",
        zorder=8,
    )
    ax.plot(
        [586, 587],
        [624, 604],
        color="#6c757d",
        linestyle=":",
        linewidth=1.2,
        alpha=0.60,
        zorder=7,
    )
    ax.plot(
        [586],
        [624],
        color="#6c757d",
        marker="x",
        markersize=8.5,
        markeredgewidth=2.0,
        alpha=0.75,
        linestyle="none",
        label="Broken: Old 3-ball barrier (586, 624)",
        zorder=8,
    )

    # Verified Tier MC breakthrough below C=587: (587, 259) -> (586, 281) (A1 continuation)
    ax.plot(
        [587, 586],
        [259, 281],
        color="#d97706",
        linestyle="-",
        linewidth=2.0,
        zorder=11,
    )
    ax.plot(
        [587],
        [259],
        color="#d97706",
        marker="o",
        markersize=6.2,
        markeredgecolor="white",
        markeredgewidth=0.8,
        linestyle="none",
        zorder=12,
    )
    ax.plot(
        [586],
        [281],
        color="#d97706",
        marker="*",
        markersize=15.0,
        markeredgecolor="white",
        markeredgewidth=0.9,
        linestyle="none",
        label="Ours [✓]: A1 / PB-MC (586, 281)",
        zorder=13,
    )

    # Planned hops of running agents (no canvas labels)
    # 1) PB Mirror-Closed Ladder (A1 continuation): 586 -> 585 -> 584 -> 583 -> 578 -> 573 -> 568
    pb_hop_x = [586, 585, 584, 583, 578, 573, 568]
    pb_hop_y = [281, 315, 345, 380, 420, 455, 486]
    ax.plot(
        pb_hop_x,
        pb_hop_y,
        color="#d97706",
        linestyle=":",
        linewidth=1.7,
        marker="o",
        markersize=4.8,
        markerfacecolor="white",
        markeredgewidth=1.3,
        alpha=0.88,
        label="Plan: PB-MC ladder (586→585→584→583→578→573→568)",
        zorder=9,
    )
    # 2) Track A / Chiral Sniper (B2 continuation): 584 -> 573 -> 568
    ch_hop_x = [584, 573, 568]
    ch_hop_y = [670, 756, 486]
    ax.plot(
        ch_hop_x,
        ch_hop_y,
        color="#006d77",
        linestyle=":",
        linewidth=1.7,
        marker="d",
        markersize=5.2,
        markerfacecolor="white",
        markeredgewidth=1.3,
        alpha=0.85,
        label="Plan: Track A / Chiral sniper (584→573→568)",
        zorder=9,
    )

    # In-flight / near-closure deep-valley checkpoints from expedition
    ax.plot(
        [573],
        [756],
        color="#7209b7",
        marker="X",
        markersize=9.8,
        markeredgecolor="white",
        markeredgewidth=0.7,
        linestyle="none",
        label="In-flight: C=573 hot-clear (1w d=9, R=756)",
        zorder=8,
    )
    ax.plot(
        [568],
        [486],
        color="#f77f00",
        marker="^",
        markersize=9.8,
        markeredgecolor="white",
        markeredgewidth=0.7,
        linestyle="none",
        label="In-flight: C=568 near-closure (viol=2, R=486)",
        zorder=8,
    )

    # Tentative North Pareto Line 1: Oriented-+S^2 Chiral Frontier (588, 238 -> 633, 64)
    chiral_d_x = np.array([588, 593, 598, 603, 608, 613, 618, 623, 633], dtype=float)
    chiral_d_y = np.array([238, 182, 158, 138, 118, 102, 88, 76, 64], dtype=float)
    ax.plot(
        chiral_d_x,
        chiral_d_y,
        color="#9b2226",
        marker="s",
        markersize=5.2,
        markerfacecolor="white",
        markeredgewidth=1.4,
        linewidth=1.9,
        linestyle="--",
        label="Target: Oriented-+S² chiral line (588, 238 → 633, 64)",
        zorder=8,
    )

    # Dotted vertical continuation at C=588 down to 3 & Deductive North-Ridge Pareto Line
    ax.plot(
        [588, 588],
        [366, 3],
        color="#d62828",
        linestyle=":",
        linewidth=1.25,
        alpha=0.50,
        zorder=4,
    )
    ax.plot(
        [633, 588, 580],
        [64, 3, 20],
        color="#e85d04",
        linestyle="--",
        linewidth=1.55,
        alpha=0.75,
        zorder=5,
        label="Target: Deductive North-Ridge trajectory",
    )
    ax.plot(
        [588],
        [3],
        color="#e85d04",
        marker="v",
        markersize=9.8,
        markeredgecolor="white",
        markeredgewidth=0.7,
        linestyle="none",
        label="Target: Multi-hop Max-Flow DAG (588, 3 params)",
        zorder=8,
    )
    ax.plot(
        [580],
        [20],
        color="#c9184a",
        marker="h",
        markersize=9.8,
        markeredgecolor="white",
        markeredgewidth=0.7,
        linestyle="none",
        label="Target: L·Mᵏ·R + Non-phantom schema (≤580, ~20)",
        zorder=8,
    )

    # =========================================================================
    # 7. VERIFIED SWARM AGENT SOLUTION-PASS PATHS & AGENT-NAME MARKERS
    # =========================================================================
    agent_paths = [
        (
            [(627, 94), (602, 147), (587, 254)],
            r"$\mathbf{A1}$",
            "#d97706",
            "Swarm A1: S² Pareto (627,94→602,147→587,254)",
        ),
        (
            [(587, 306), (587, 311), (587, 604), (587, 1204)],
            r"$\mathbf{B4}$",
            "#008b8b",
            "Swarm B4: EV-ROBDD 3B passes (587, 306→1204)",
        ),
        (
            [(587, 604), (586, 609), (586, 678), (584, 670)],
            r"$\mathbf{B2}$",
            "#006d77",
            "Swarm B2: Compiled 3B DAG passes (587→584, 670)",
        ),
        (
            [(1200, 604), (1000, 604), (900, 604), (750, 604), (700, 604), (633, 604)],
            r"$\mathbf{D2}$",
            "#d62828",
            "Swarm D2: R=604 Crossover passes (1200→633)",
        ),
        (
            [(1936, 487), (1476, 487), (1100, 604)],
            r"$\mathbf{D1}$",
            "#9b2226",
            "Swarm D1: AH Saddle passes (1936→1100)",
        ),
    ]
    for pts, amark, acol, alabel in agent_paths:
        px = [p[0] for p in pts]
        py = [p[1] for p in pts]
        ax.plot(
            px,
            py,
            color=acol,
            linestyle="-",
            linewidth=1.55,
            alpha=0.72,
            zorder=8,
        )
        ax.plot(
            px,
            py,
            color=acol,
            marker="o",
            markersize=17.5,
            markerfacecolor="white",
            markeredgewidth=1.6,
            linestyle="none",
            zorder=10,
        )
        ax.plot(
            px,
            py,
            color=acol,
            marker=amark,
            markersize=12.5,
            markeredgewidth=0.6,
            linestyle="none",
            label=alabel,
            zorder=11,
        )

    # Bar legend proxies placed last so legend groups cleanly
    ax.bar([0], [0], color="#335c67", alpha=0.58, label="Bar: Stage-1 (deg 5,6→≥7: 20 RSST / 14 Mayer)")
    ax.bar([0], [0], color="#669bbc", alpha=0.48, label="Bar: Stage-2 RSST (drule8..32: 51 parts)")
    ax.bar([0], [0], color="#a8dadc", alpha=0.52, label="Bar: Stage-2 SP_ overflow (deg 7,8)")
    ax.bar([0], [0], color="#f4a261", alpha=0.55, label="Bar: ST_ tunnel parts (deg 5,6)")
    ax.bar([0], [0], color="#cdb4db", alpha=0.58, label="Bar: Stage-2 Pure-D (70) or N2 (8)")

    ax.set_xlabel("Active Reducible Configurations — linear high-res on [580, 600], log-compressed for C > 600")
    ax.set_ylabel("Discharging Rule Parts (or Published Rules)")
    ax.set_title("Four Color Theorem: Published Literature vs. Verified Pareto & Swarm Discoveries", pad=10)
    ax.set_xlim(565, 11000)
    ax.set_ylim(-24, 1380)

    ticks = [568, 573, 580, 584, 588, 593, 598, 608, 633, 854, 1476, 2822, 8202]
    ax.set_xticks(ticks)
    ax.set_xticklabels([str(t) for t in ticks])

    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.tick_params(direction="out", length=4, width=0.9)
    ax.grid(axis="y", linestyle=":", alpha=0.35, color="#999999", zorder=0)

    ax.legend(
        loc="upper right",
        frameon=True,
        framealpha=0.94,
        edgecolor="none",
        fontsize=6.95,
        labelspacing=0.27,
        columnspacing=0.85,
        ncol=2,
    )

    # =========================================================================
    # 8. ZOOMED-IN INSETS (placed in empty middle-right & lower-right space)
    # =========================================================================
    axins = ax.inset_axes([0.605, 0.125, 0.195, 0.285])
    axins.axvspan(583.4, 588.0, color="#7b6fd0", alpha=0.08, zorder=0)
    axins.fill_between([588.0, 589.2], 71.0, 594.0, color="#2a9d8f", alpha=0.09, zorder=0)
    axins.fill_between([588.0, 589.2], 0.0, 71.0, color="#e9c46a", alpha=0.14, zorder=0)
    axins.axhline(71, color="#777777", linestyle=":", linewidth=1.0, zorder=2)
    axins.axhline(20, color="#264653", linestyle="--", linewidth=0.95, alpha=0.75, zorder=2)

    # Reference / frontier curves passing through C=588
    axins.plot([588, 593], [594, 408], color="#1d3557", linestyle="--", linewidth=1.6, zorder=4)
    axins.plot([588, 593], [594, 443], color="#577590", linestyle=":", linewidth=1.2, zorder=4)
    axins.plot([588, 593], [366, 278], color="#087f5b", linestyle="-", linewidth=1.8, zorder=6)
    axins.plot([588, 593], [238, 182], color="#9b2226", linestyle="--", linewidth=1.5, zorder=6)
    axins.plot([588, 588], [604, 366], color="#0a9396", linestyle="-", linewidth=1.4, alpha=0.65, zorder=4)
    axins.plot([588, 588], [366, 3], color="#d62828", linestyle=":", linewidth=1.15, alpha=0.55, zorder=4)
    axins.plot([593, 588, 580], [10, 3, 20], color="#e85d04", linestyle="--", linewidth=1.4, alpha=0.75, zorder=5)

    # C=588 stack markers (including 0+ Multi-hop Max-Flow DAG at y=3)
    axins.plot([588], [604], color="#495057", marker="^", markersize=7.2, markerfacecolor="white", markeredgewidth=1.5, zorder=5)
    axins.plot([588], [497], color="#0077b6", marker="p", markersize=7.5, markeredgecolor="white", markeredgewidth=0.6, zorder=7)
    axins.plot([588], [415], color="#0a9396", marker="P", markersize=8.0, markeredgecolor="white", markeredgewidth=0.6, zorder=7)
    axins.plot([588], [371], color="#2a9d8f", marker="v", markersize=7.2, markeredgecolor="white", markeredgewidth=0.6, zorder=7)
    axins.plot([588], [366], color="#087f5b", marker="*", markersize=8.5, markeredgecolor="white", markeredgewidth=0.5, zorder=8)
    axins.plot([588], [238], color="#9b2226", marker="s", markersize=4.6, markerfacecolor="white", markeredgewidth=1.2, zorder=8)
    axins.plot([588], [3], color="#e85d04", marker="v", markersize=8.2, markeredgecolor="white", markeredgewidth=0.7, zorder=9)

    # C=587..584 points & trajectories
    axins.plot([586, 587], [624, 604], color="#6c757d", linestyle=":", linewidth=1.1, alpha=0.6, zorder=7)
    axins.plot([586], [624], color="#6c757d", marker="x", markersize=6.8, markeredgewidth=1.6, alpha=0.75, zorder=8)

    # A1 / PB-MC continuation & planned hops
    axins.plot([587, 586], [259, 281], color="#d97706", linestyle="-", linewidth=1.6, zorder=10)
    axins.plot([587], [259], color="#d97706", marker="o", markersize=4.6, markeredgecolor="white", markeredgewidth=0.6, zorder=11)
    axins.plot([586], [281], color="#d97706", marker="*", markersize=11.0, markeredgecolor="white", markeredgewidth=0.7, zorder=12)
    axins.plot([586, 585, 584], [281, 315, 345], color="#d97706", linestyle=":", linewidth=1.4, marker="o", markersize=3.8, markerfacecolor="white", markeredgewidth=1.0, alpha=0.88, zorder=9)

    # Swarm A1, B4 (up to 1204), B2 inside zoom box
    for pts_z, amark_z, acol_z in [
        ([(587, 254)], r"$\mathbf{A1}$", "#d97706"),
        ([(587, 306), (587, 311), (587, 604), (587, 1204)], r"$\mathbf{B4}$", "#008b8b"),
        ([(587, 604), (586, 609), (586, 678), (584, 670)], r"$\mathbf{B2}$", "#006d77"),
    ]:
        px_z = [p[0] for p in pts_z]
        py_z = [p[1] for p in pts_z]
        axins.plot(px_z, py_z, color=acol_z, linestyle="-", linewidth=1.25, alpha=0.72, zorder=8)
        axins.plot(px_z, py_z, color=acol_z, marker="o", markersize=10.5, markerfacecolor="white", markeredgewidth=1.2, linestyle="none", zorder=10)
        axins.plot(px_z, py_z, color=acol_z, marker=amark_z, markersize=7.5, markeredgewidth=0.45, linestyle="none", zorder=11)

    # Show Sub-588 drop cfg 619 diamond on top of (587, 604)
    axins.plot([587], [604], color="#023e8a", marker="D", markersize=5.2, markeredgecolor="white", markeredgewidth=0.6, zorder=13)

    axins.set_xlim(583.4, 588.9)
    axins.set_ylim(-50, 1270)
    axins.set_xticks([584, 585, 586, 587, 588])
    axins.set_yticks([0, 200, 400, 600, 800, 1000, 1200])
    axins.tick_params(labelsize=6.8, length=2.5, pad=2)
    axins.grid(axis="y", linestyle=":", alpha=0.35, color="#999999", zorder=0)
    axins.set_title("Zoom: C ∈ [584, 588], R ∈ [0, 1204]", fontsize=7.6, pad=3)
    for sp in axins.spines.values():
        sp.set_edgecolor("#555555")
        sp.set_linewidth(0.85)

    # Second inset: convergence against the (633, 71) RSST barrier
    axins2 = ax.inset_axes([0.822, 0.125, 0.168, 0.205])
    axins2.fill_between([617.0, 637.0], 50.0, 71.0, color="#e9c46a", alpha=0.14, zorder=0)
    axins2.fill_between(rsst_x, 71.0, rsst_y, color="#2a9d8f", alpha=0.09, zorder=0)
    axins2.axhline(71, color="#777777", linestyle=":", linewidth=1.05, zorder=2)

    # Curves converging into (633, 71)
    axins2.plot(rsst_x, rsst_y, color="#1d3557", marker="o", markersize=4.2, linewidth=1.6, linestyle="--", zorder=5)
    axins2.plot(mixed_x, mixed_y, color="#0077b6", marker="D", markersize=4.8, markeredgecolor="white", markeredgewidth=0.5, linestyle="none", zorder=6)
    axins2.plot(enantiopure_x, enantiopure_y, color="#087f5b", marker="*", markersize=7.5, markeredgecolor="white", markeredgewidth=0.45, linewidth=1.7, linestyle="-", zorder=7)
    axins2.plot(chiral_d_x, chiral_d_y, color="#9b2226", marker="s", markersize=4.0, markerfacecolor="white", markeredgewidth=1.1, linewidth=1.5, linestyle="--", zorder=7)
    axins2.plot([633, 588], [64, 3], color="#e85d04", linestyle="--", linewidth=1.3, alpha=0.75, zorder=5)
    axins2.plot(chord_dense_x, chord_dense_y, color="#666666", linestyle="-.", linewidth=1.1, zorder=2)
    axins2.plot(inverse_x(u_cont), y_cont, color="#3a3a3a", linestyle="-", linewidth=1.5, alpha=0.80, zorder=3)

    # Key convergence markers at 627..633
    axins2.plot([633], [71], color="#2b2d42", marker="o", markersize=8.5, markerfacecolor="white", markeredgewidth=1.8, zorder=8)
    axins2.plot([633], [68], color="#2b9348", marker="d", markersize=6.5, markeredgecolor="white", markeredgewidth=0.6, zorder=9)
    axins2.plot([627, 602], [94, 147], color="#d97706", linestyle="-", linewidth=1.3, alpha=0.75, zorder=8)
    axins2.plot([627], [94], color="#d97706", marker="o", markersize=11.0, markerfacecolor="white", markeredgewidth=1.2, zorder=10)
    axins2.plot([627], [94], color="#d97706", marker=r"$\mathbf{A1}$", markersize=7.8, markeredgewidth=0.45, zorder=11)

    axins2.set_xlim(617.0, 636.5)
    axins2.set_ylim(54, 128)
    axins2.set_xticks([618, 623, 627, 633])
    axins2.set_yticks([60, 71, 90, 110])
    axins2.tick_params(labelsize=6.6, length=2.5, pad=2)
    axins2.grid(axis="y", linestyle=":", alpha=0.35, color="#999999", zorder=0)
    axins2.set_title("Zoom: (633, 71) convergence", fontsize=7.4, pad=3)
    for sp in axins2.spines.values():
        sp.set_edgecolor("#555555")
        sp.set_linewidth(0.85)

    fig.savefig(OUT_PNG, dpi=300)
    fig.savefig(OUT_PDF)
    plt.close(fig)
    print(f"Saved {OUT_PNG} and {OUT_PDF}")


if __name__ == "__main__":
    main()
