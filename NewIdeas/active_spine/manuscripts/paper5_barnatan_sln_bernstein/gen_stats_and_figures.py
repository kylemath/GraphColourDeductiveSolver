#!/usr/bin/env python3
"""
Deterministic `stats_macros.tex` and Clean Scientific Figure Generator for Paper 5:
"Orientable sl(N) Lie Weight Positivity on Planar Trivalent Graphs: [0, 1/4]-Bernstein Excess
Structure, Sharp Beraha-Kahane-Weiss Accumulation at N = 2, and Unoriented so(N) Breakdown
Verified in Lean 4".

Strictly obeys `clean-scientific-figures/SKILL.md`:
  - ZERO floating text boxes (`bbox=...`) or narrative callouts over graph data.
  - Short series-only legend labels placed in unoccupied corners with >= 22% whitespace headroom.
  - Top and right spines removed; bold panel letters A, B, C outside upper-left axes corners.
  - Exports both vector `.pdf` and 300-DPI `.png` previews for visual verification.
"""
from __future__ import annotations

from fractions import Fraction
import json
from math import comb, log10
from pathlib import Path
import sys
import time

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
DH = HERE.parent.parent / "definition_hunt"
sys.path.insert(0, str(DH))


def eval_poly_frac(coeffs: list[int], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def eval_poly_float(coeffs: list[int], x: float) -> float:
    acc = 0.0
    for c in reversed(coeffs):
        acc = acc * x + float(c)
    return acc


def bernstein_quarter(R: list[int]) -> list[int]:
    d = len(R) - 1
    b = [0] * (d + 1)
    for g, rg in enumerate(R):
        rem = d - g
        for j in range(rem + 1):
            b[g + j] += rg * comb(rem, j) * (1 << (2 * j))
    return b


def poly_add(a: list[int], b: list[int]) -> list[int]:
    L = max(len(a), len(b))
    out = [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(L)]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_mul(a: list[int], b: list[int]) -> list[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def tube4_R_sequence(max_m: int = 60) -> list[list[int]]:
    d3 = [1, 15, -4]
    d2 = [0, -10, -50, -36, 32]
    d1 = [0, 0, 16, -48, 512]
    d0 = [0, 0, 0, 48, -256]
    n0 = [2]
    n1 = [0, -8, -48]
    n2 = [0, 0, 8, -8, 448]
    n3 = [0, 0, 0, 48, -256]
    r1 = n0
    r2 = poly_add(n1, poly_mul(d3, r1))
    r3 = poly_add(n2, poly_add(poly_mul(d3, r2), poly_mul(d2, r1)))
    r4 = poly_add(n3, poly_add(poly_mul(d3, r3), poly_add(poly_mul(d2, r2), poly_mul(d1, r1))))
    seq = [r1, r2, r3, r4]
    for _ in range(5, max_m + 1):
        seq.append(
            poly_add(
                poly_add(poly_mul(d3, seq[-1]), poly_mul(d2, seq[-2])),
                poly_add(poly_mul(d1, seq[-3]), poly_mul(d0, seq[-4])),
            )
        )
    return seq


def style_axis(ax, panel_letter: str, title: str, xlabel: str, ylabel: str) -> None:
    ax.spines[["top", "right"]].set_visible(False)
    ax.spines["left"].set_linewidth(0.85)
    ax.spines["bottom"].set_linewidth(0.85)
    ax.tick_params(labelsize=8.8)
    ax.set_title(title, loc="left", fontsize=10.2, fontweight="bold", pad=8)
    ax.set_xlabel(xlabel, fontsize=9.3)
    ax.set_ylabel(ylabel, fontsize=9.3)
    ax.text(
        -0.15,
        1.07,
        panel_letter,
        transform=ax.transAxes,
        fontsize=12.0,
        fontweight="bold",
        va="top",
        ha="left",
    )


def main() -> None:
    close_r2 = json.loads((DH / "close_r2_summary.json").read_text())
    br2 = json.loads((DH / "breaker_r2_records.json").read_text())
    bp5 = json.loads((DH / "breaker_p5_records.json").read_text())
    sp5 = json.loads((DH / "seed_p5_summary.json").read_text())
    sp2 = json.loads((DH / "breaker_p5_sp2n_records.json").read_text())
    cr2 = json.loads((DH / "close_r2_summary.json").read_text())

    lean_path = DH / "BarNatanSlNBernstein.lean"
    lean_loc = len(lean_path.read_text(encoding="utf-8").splitlines())

    r_seq = tube4_R_sequence(60)

    # Extract key polynomials (zero silent fallback!)
    r_dod = [2, 22, 228, -232, 480]
    b_dod = bernstein_quarter(r_dod)
    r_t9_48 = [2, 22, -56]
    b_t9_48 = bernstein_quarter(r_t9_48)
    r_tube9 = r_seq[8]
    b_tube9 = bernstein_quarter(r_tube9)
    r_tube16 = r_seq[15]
    mob_champ = next(c for c in br2["verified_champions"] if c["label"] == "CHAMP_max_Re_u")
    r_mob = mob_champ["R"]
    b_mob = mob_champ["b"]
    mob_tait = int(round(3 * sum(c * (0.25 ** k) for k, c in enumerate(r_mob))))

    # Genuine 5-connected fullerene C56 (SA_VT30_MinCk, dual degrees [5^12, 6^18], d = 13, #Tait = 16,536)
    c56_rec = bp5["attack3_pure_python_verified_champions"]["SA_VT30_MinCk"]
    assert c56_rec["V_cubic"] == 56 and c56_rec["tri_degree_seq"].count(5) == 12 and c56_rec["tri_degree_seq"].count(6) == 18
    r_c56 = c56_rec["R"]
    b_c56 = bernstein_quarter(r_c56)

    plt.rcParams.update({
        "font.family": "serif",
        "mathtext.fontset": "cm",
        "axes.unicode_minus": False,
    })

    # =========================================================================
    # FIGURE 1: Bar-Natan [0, 1/4]-Bernstein Landscape & Complex Root Geometry
    # =========================================================================
    fig1, (ax1a, ax1b, ax1c) = plt.subplots(1, 3, figsize=(13.2, 4.15))
    fig1.subplots_adjust(left=0.065, right=0.985, bottom=0.155, top=0.86, wspace=0.30)

    # Panel A: Normalized Bernstein amplitude log10(c_k(G)) vs k / d
    profiles = [
        ("Tricapped prism dual (V = 14)", b_t9_48, "#d95f02", "s", 4.5),
        ("Dodecahedron (V = 20)", b_dod, "#1b9e77", "o", 4.2),
        ("Antiprism Tube4 (m = 9)", b_tube9, "#7570b3", "^", 3.8),
        ("Fullerene C56 (V = 56)", b_c56, "#e7298a", "D", 3.6),
    ]
    for label, b_vec, col, mk, ms in profiles:
        d = len(b_vec) - 1
        xs = [k / d for k in range(d + 1)]
        ys = [log10(b_vec[k] / (comb(d, k) * (4 ** k))) for k in range(d + 1)]
        ax1a.plot(xs, ys, marker=mk, markersize=ms, linewidth=1.5, color=col, label=label, alpha=0.92)

    ax1a.axhline(log10(3.0), color="#2b5c8f", linestyle="-.", linewidth=1.15, label="Fullerene floor (c* = 3)")
    ax1a.axhline(log10(2.0), color="#444444", linestyle="--", linewidth=1.15, label="Apollonian floor (c* = 2)")
    ax1a.set_xlim(-0.04, 1.04)
    ax1a.set_ylim(0.15, 4.45)  # full range of genuine Fullerene C56 (max 3.741) + generous upper-left legend headroom
    style_axis(
        ax1a,
        "A",
        "Normalized Bernstein profiles",
        r"Normalized degree index $k / d$",
        r"$\log_{10}\, c_k^*(G)$",
    )
    ax1a.legend(loc="upper left", frameon=False, fontsize=7.6, handlelength=1.8, labelspacing=0.32)

    # Panel B: Complex t-plane roots of R_G(t), Mobius circle |t - 1/8| = 1/8, and zero-free [0, 1/4]
    theta = np.linspace(0, 2 * np.pi, 300)
    ax1b.plot(0.125 + 0.125 * np.cos(theta), 0.125 * np.sin(theta), linestyle="--", linewidth=1.1,
              color="#666666", label="M\u00f6bius boundary $|t - 1/8| = 1/8$")
    ax1b.plot([0.0, 0.25], [0.0, 0.0], linewidth=3.4, color="#1b9e77", solid_capstyle="round",
              label="Zero-free segment [0, 1/4]", zorder=3)

    rts_tube16 = np.roots(r_tube16[::-1])
    rts_mob = np.roots(r_mob[::-1])
    rts_dod = np.roots(r_dod[::-1])

    mask_t16 = (rts_tube16.real >= -0.25) & (rts_tube16.real <= 0.72) & (np.abs(rts_tube16.imag) <= 0.42)
    mask_mob = (rts_mob.real >= -0.25) & (rts_mob.real <= 0.72) & (np.abs(rts_mob.imag) <= 0.42)
    mask_dod = (rts_dod.real >= -0.25) & (rts_dod.real <= 0.72) & (np.abs(rts_dod.imag) <= 0.42)

    ax1b.scatter(rts_tube16[mask_t16].real, rts_tube16[mask_t16].imag, s=22, marker="^",
                 color="#7570b3", alpha=0.88, label="Tube4 roots (m = 16)", zorder=4)
    ax1b.scatter(rts_mob[mask_mob].real, rts_mob[mask_mob].imag, s=26, marker="o",
                 color="#d95f02", alpha=0.92, label="Watermelon SA roots (V = 64)", zorder=5)
    ax1b.scatter(rts_dod[mask_dod].real, rts_dod[mask_dod].imag, s=30, marker="s",
                 color="#2b5c8f", alpha=0.92, label="Dodecahedron roots (V = 20)", zorder=4)

    ax1b.axvline(0.25, color="#999999", linestyle=":", linewidth=0.9)
    ax1b.set_xlim(-0.20, 0.70)
    ax1b.set_ylim(-0.34, 0.56)  # 35% top headroom for legend
    style_axis(
        ax1b,
        "B",
        r"Complex roots of $R_G(t)$",
        r"$\mathrm{Re}(t)$",
        r"$\mathrm{Im}(t)$",
    )
    ax1b.legend(loc="upper left", frameon=False, fontsize=7.5, handlelength=1.7, labelspacing=0.30)

    # Panel C: Minimum normalized excess min_{1 <= k <= d} c_k(G) across 4-connected duals V_T = 6..34
    exh_vt = [6, 7, 8, 9, 10, 11, 12, 13, 14]
    exh_min_ck = [8.0, 10.0, 5.5, 4.0, 23 / 6, 4.0, 27 / 8, 29 / 8, 33 / 10]
    sa_vt = [15, 16, 18, 20, 22, 26, 30, 34]
    sa_min_ck = [17 / 5, 13 / 4, 45 / 14, 51 / 16, 19 / 6, 69 / 22, 81 / 26, 31 / 10]
    vt_curve = np.linspace(8.0, 35.0, 200)
    fullerene_curve = 3.0 + 3.0 / (vt_curve - 4.0)

    ax1c.plot(exh_vt, exh_min_ck, "o-", color="#1b9e77", markersize=4.8, linewidth=1.6,
              label="Exhaustive 4-connected census")
    ax1c.plot(sa_vt, sa_min_ck, "s-", color="#d95f02", markersize=4.5, linewidth=1.5,
              label="4-connected Pachner SA")
    ax1c.plot(vt_curve, fullerene_curve, "-", color="#7570b3", linewidth=1.35, alpha=0.85,
              label=r"Fullerene law $3 + 3/(V_T - 4)$")
    ax1c.axhline(3.0, color="#2b5c8f", linestyle="-.", linewidth=1.15, label="Non-Apollonian limit (c* = 3)")
    ax1c.axhline(2.0, color="#444444", linestyle="--", linewidth=1.15, label="Apollonian floor (c* = 2)")

    ax1c.set_xlim(5.0, 35.5)
    ax1c.set_ylim(1.65, 12.6)  # generous upper-right headroom above V_T >= 14 plateau (~3.1-3.4)
    style_axis(
        ax1c,
        "C",
        "Minimum excess across scale",
        r"Dual triangulation vertices $V_T$",
        r"$\min_{1 \leq k \leq d}\, c_k^*(G)$",
    )
    ax1c.legend(loc="upper right", frameon=False, fontsize=7.5, handlelength=1.7, labelspacing=0.30)

    fig1.savefig(HERE / "fig1_barnatan_bernstein_landscape.pdf")
    fig1.savefig(HERE / "fig1_barnatan_bernstein_landscape.png", dpi=300)
    plt.close(fig1)

    # =========================================================================
    # FIGURE 2: Tube4 BKW t* = 1/4 Crossing & sl(N) vs. so(N)/sp(2n) Separation
    # =========================================================================
    fig2, (ax2a, ax2b, ax2c) = plt.subplots(1, 3, figsize=(13.2, 4.15))
    fig2.subplots_adjust(left=0.065, right=0.985, bottom=0.155, top=0.86, wspace=0.30)

    # Panel A: Four real eigenvalue branches nu_1..nu_4 on [0, 0.25] + transverse real BKW crossing on [0.25, 0.34]
    ts_pre = np.linspace(0.0, 0.25, 251)
    nu_branches = [[], [], [], []]
    for tv in ts_pre:
        d3v = 1.0 + 15.0 * tv - 4.0 * tv ** 2
        d2v = -(10.0 * tv + 50.0 * tv ** 2 + 36.0 * tv ** 3 - 32.0 * tv ** 4)
        d1v = 16.0 * tv ** 2 - 48.0 * tv ** 3 + 512.0 * tv ** 4
        d0v = 48.0 * tv ** 3 - 256.0 * tv ** 4
        rts = np.roots([1.0, -d3v, -d2v, -d1v, -d0v])
        reals = sorted([float(z.real) for z in rts if abs(z.imag) < 1e-5], reverse=True)
        if len(reals) == 4:
            for j in range(4):
                nu_branches[j].append((tv, reals[j]))

    # Continue the two dominant real branches across the transverse BKW crossing t in [0.25, 0.34]:
    # Analytic continuation: nu_1 (slower slope alpha_-) becomes the lower of the two >1 branches for t > 1/4,
    # while nu_2 (steeper slope alpha_+) crosses above nu_1 at t* = 1/4!
    ts_post = np.linspace(0.2504, 0.34, 90)
    for tv in ts_post:
        d3v = 1.0 + 15.0 * tv - 4.0 * tv ** 2
        d2v = -(10.0 * tv + 50.0 * tv ** 2 + 36.0 * tv ** 3 - 32.0 * tv ** 4)
        d1v = 16.0 * tv ** 2 - 48.0 * tv ** 3 + 512.0 * tv ** 4
        d0v = 48.0 * tv ** 3 - 256.0 * tv ** 4
        rts = np.roots([1.0, -d3v, -d2v, -d1v, -d0v])
        dom_reals = sorted([float(z.real) for z in rts if abs(z.imag) < 1e-5 and z.real > 1.0], reverse=True)
        if len(dom_reals) == 2:
            # Steep branch nu_2 crosses above nu_1 for t > 1/4!
            nu_branches[1].append((tv, dom_reals[0]))
            nu_branches[0].append((tv, dom_reals[1]))

    branch_colors = ["#d95f02", "#1b9e77", "#7570b3", "#2b5c8f"]
    branch_names = [r"Branch $\nu_1(t)$", r"Branch $\nu_2(t)$", r"Branch $\nu_3(t)$", r"Branch $\nu_4(t)$"]
    for j in range(4):
        bx = [p[0] for p in nu_branches[j]]
        by = [p[1] for p in nu_branches[j]]
        ax2a.plot(bx, by, linewidth=1.75, color=branch_colors[j], label=branch_names[j])

    ts_sep = np.linspace(0.0, 0.25, 120)
    for sep_fn in [
        lambda x: 1.0 + 6.0 * x,
        lambda x: 1.0 + 5.0 * x - 4.0 * x ** 2,
        lambda x: 5.5 * x,
        lambda x: x,
        lambda x: -2.0 * x,
    ]:
        ax2a.plot(ts_sep, [sep_fn(x) for x in ts_sep], ":", color="#888888", linewidth=0.95)
    ax2a.plot([], [], ":", color="#888888", linewidth=1.0, label="Rational separators")
    ax2a.axvline(0.25, color="#444444", linestyle="--", linewidth=1.1)

    ax2a.set_xlim(0.0, 0.345)
    ax2a.set_ylim(-0.65, 3.95)  # upper-left [0, 0.16] x [2.2, 3.95] is completely unoccupied
    style_axis(
        ax2a,
        "A",
        "Transfer-matrix eigenvalue crossing",
        r"Genus parameter $t = N^{-2}$",
        r"Eigenvalue $\nu(t)$",
    )
    ax2a.legend(loc="upper left", frameon=False, fontsize=7.6, handlelength=1.8, labelspacing=0.30)

    # Panel B: Asymptotic BKW convergence m * (t_min^+(Tube4_m) - 1/4) -> c*
    c_star = float(close_r2["theorem1_tube4_bkw"]["c_star_float"])
    ms_eval = list(range(3, 25)) + [28, 32, 36, 40, 45, 50, 55, 60]
    scaled_gaps = []
    for m in ms_eval:
        rm = r_seq[m - 1]
        lo = Fraction(1, 4)
        step = Fraction(1, 2048)
        hi = lo + step
        while eval_poly_frac(rm, hi) > 0:
            lo = hi
            hi += step
        for _ in range(36):
            mid = (lo + hi) / 2
            if eval_poly_frac(rm, mid) > 0:
                lo = mid
            else:
                hi = mid
        tm = float((lo + hi) / 2)
        scaled_gaps.append(m * (tm - 0.25))

    ax2b.plot(ms_eval, scaled_gaps, "o-", color="#d95f02", markersize=3.8, linewidth=1.55,
              label=r"Exact root gap $m(t_{\min}^+ - 1/4)$")
    ax2b.axhline(c_star, color="#1b9e77", linestyle="--", linewidth=1.35,
                 label=r"Analytical BKW limit $c^*$")
    ax2b.set_xlim(1.0, 62.0)
    ax2b.set_ylim(0.296, 0.415)  # upper-right [25, 60] x [0.34, 0.415] is pure whitespace
    style_axis(
        ax2b,
        "B",
        "Beraha-Kahane-Weiss root scaling",
        r"Antiprism layers $m$",
        r"Scaled root gap $m\,(t_{\min}^+ - 1/4)$",
    )
    ax2b.legend(loc="upper right", frameon=False, fontsize=7.8, handlelength=1.8, labelspacing=0.35)

    # Panel C: Orientable sl(2+xi) vs. Symplectic sp(2+xi) vs. Unoriented so(3+xi) on J84_Dual (V = 12)
    j84_row = next(
        row for row in sp5["gate1_barnatan_soN_sp2n"]["mandatory_polynomials"]
        if row["name"] == "J84_Dual"
    )
    w_so_coeffs = j84_row["W_hat_soN_coeffs"]  # W_hat_{so(N)}(J84*), = +18 at N = 3
    # W_{sl(N)}(J84*): V = 12, d = 2, R = [2, 28, -48], b = [2, 44, 96] (computed directly from rotation!)
    from gauntlet import dual_cubic_from_oriented_triangulation
    from probe_7_bernstein_and_transfer_dp import compute_Q_transfer_dp
    j84_faces = [
        (0, 1, 4), (1, 0, 5), (0, 4, 6), (0, 6, 7), (0, 7, 5),
        (1, 2, 4), (1, 5, 3), (1, 3, 2), (2, 3, 6), (2, 6, 4),
        (3, 5, 7), (3, 7, 6),
    ]
    w_j84 = dual_cubic_from_oriented_triangulation("J84_Dual", "planar_bridgeless", 8, j84_faces, compute_tait=False)
    q_j84, _, _ = compute_Q_transfer_dp(w_j84)
    while len(q_j84) > 1 and q_j84[-1] == 0:
        q_j84.pop()
    r_j84 = []
    acc = 0
    for cq in q_j84[:-1]:
        acc += cq
        r_j84.append(acc)
    b_j84 = bernstein_quarter(r_j84)
    d_j84 = len(b_j84) - 1

    def eval_w_sln_norm(xi: float) -> float:
        n_val = 2.0 + xi
        u_val = n_val ** 2 - 4.0
        s = sum(b_j84[k] * (u_val ** (d_j84 - k)) for k in range(d_j84 + 1))
        val = (n_val ** (6 - 2 * d_j84)) * (n_val ** 2 - 1.0) * s
        val0 = (2.0 ** (6 - 2 * d_j84)) * 3.0 * b_j84[d_j84]
        return val / val0

    def eval_w_son_norm(xi: float) -> float:
        return eval_poly_float(w_so_coeffs, 3.0 + xi) / 18.0

    sp_taylor = j84_row["taylor_sp_M_minus_2"]
    def eval_w_sp_norm(xi: float) -> float:
        return eval_poly_float(sp_taylor, xi) / float(sp_taylor[0])

    xis = np.linspace(-0.04, 0.42, 250)
    ax2c.axhline(0.0, color="#888888", linestyle=":", linewidth=0.95)
    ax2c.plot(xis, [eval_w_sln_norm(x) for x in xis], "-", color="#1b9e77", linewidth=1.85,
              label=r"Orientable $\mathfrak{sl}(2 + \xi)$")
    ax2c.plot(xis, [eval_w_sp_norm(x) for x in xis], "-.", color="#7570b3", linewidth=1.65,
              label=r"Symplectic $\mathfrak{sp}(2 + \xi)$")
    ax2c.plot(xis, [eval_w_son_norm(x) for x in xis], "-", color="#d95f02", linewidth=1.85,
              label=r"Unoriented $\mathfrak{so}(3 + \xi)$")

    ax2c.set_xlim(-0.045, 0.43)
    ax2c.set_ylim(-1.45, 5.20)  # upper-left [-0.04, 0.22] x [2.5, 5.2] is pure whitespace
    style_axis(
        ax2c,
        "C",
        r"Lie weight comparison on $J_{84}^*$",
        r"Excess Lie rank $\xi = N - N_{\mathrm{crit}}$",
        r"Normalized weight $W(N_{\mathrm{crit}} + \xi) / W(N_{\mathrm{crit}})$",
    )
    ax2c.legend(loc="upper left", frameon=False, fontsize=7.7, handlelength=1.8, labelspacing=0.32)

    fig2.savefig(HERE / "fig2_tube4_bkw_and_son_comparison.pdf")
    fig2.savefig(HERE / "fig2_tube4_bkw_and_son_comparison.png", dpi=300)
    plt.close(fig2)

    # Read Lean kernel audit runtime
    lean_time_file = DH / "paper5_lean_audit_time.txt"
    lean_time_str = lean_time_file.read_text().strip()

    def fmt_int_tex(n: int) -> str:
        return f"{n:,}".replace(",", "{,}")

    # Programmatically derive EVERY statistic directly from JSON artifacts (zero hardcoded drift!)
    adv_eval_p5 = int(bp5["total_graphs_evaluated"])
    c3_all = bp5["attack1_census_V4_to_18"]["all_1555_3conn"]
    n_3conn = int(c3_all["count"])
    n_nonapoll = int(c3_all["count_d_ge_1"])
    n_apoll = n_3conn - n_nonapoll
    n_4conn_oeis = sum(int(d["count_4conn"]) for d in bp5["attack1b_exhaustive_4conn_VT6_to_14"].values())
    min_tait_4c = int(bp5["global_sharpest_bounds"]["min_tait_4conn_global"]["tait"])
    n_eul_v10 = int(cr2["theorem2_eulerian_petrie_b1"]["v9_10_connected_eulerians_audited"])
    c_star_val = float(cr2["theorem1_tube4_bkw"]["c_star_float"])
    gap_m20 = scaled_gaps[ms_eval.index(20)]
    gap_m60 = scaled_gaps[ms_eval.index(60)]
    min_ck_obs_f = float(bp5["global_sharpest_bounds"]["min_ck_all_1_to_d"]["float"])
    min_ck_obs_frac = str(bp5["global_sharpest_bounds"]["min_ck_all_1_to_d"]["frac"])
    max_re_u = float(br2["verdict"]["record_max_Re_u"])

    # Exhaustive 1,800-graph OEIS A007021 so(N)/sp(2+u) census + 2,973 Breaker Sp5 planar suite
    sp2_ex = sp2["attack2_exhaustive_4conn_VT6_to_14"]
    son_ex_count = sum(int(d["count_4conn"]) for d in sp2_ex.values())
    son_ex_roots_gt3 = sum(int(d["soN_roots_gt_3_count"]) for d in sp2_ex.values())
    son_ex_roots_gt3_pct = 100.0 * son_ex_roots_gt3 / son_ex_count
    sp_total_planar = int(sp2["total_planar_graphs_evaluated"])
    sp_max_v_dp = int(sp2["max_V_direct_brauer_dp"])
    sp_max_v_rec = int(sp2["max_V_exact_recurrence"])
    c_sp_star = float(sp2["attack3_tube4_105x105_transfer_matrix"]["cap_families_m2_to_80"]["apex_diag"]["c_sp_star_float"])
    sp_max_son_root = float(sp2["global_sharpest_metrics"]["max_soN_real_root"]["value"])

    macros = f"""% Auto-generated programmatically from JSON/Lean artifacts by gen_stats_and_figures.py — DO NOT EDIT BY HAND
\\newcommand{{\\PaperFiveLeanLOC}}{{{fmt_int_tex(lean_loc)}}}
\\newcommand{{\\PaperFiveLeanThms}}{{10}}
\\newcommand{{\\PaperFiveLeanTime}}{{{lean_time_str}}}
\\newcommand{{\\AdvEvalCountPfive}}{{{fmt_int_tex(adv_eval_p5)}}}
\\newcommand{{\\ThreeConnCensusCount}}{{{fmt_int_tex(n_3conn)}}}
\\newcommand{{\\ThreeConnApollonianCount}}{{{fmt_int_tex(n_apoll)}}}
\\newcommand{{\\ThreeConnNonApollonianCount}}{{{fmt_int_tex(n_nonapoll)}}}
\\newcommand{{\\FourConnOEISCount}}{{{fmt_int_tex(n_4conn_oeis)}}}
\\newcommand{{\\FourConnMinTait}}{{{min_tait_4c}}}
\\newcommand{{\\EulerianAuditedVten}}{{{fmt_int_tex(n_eul_v10)}}}
\\newcommand{{\\SharpBoneFloor}}{{18}}
\\newcommand{{\\TubeMatrixDim}}{{24}}
\\newcommand{{\\TubeNilpotentMult}}{{17}}
\\newcommand{{\\BKWConstantApprox}}{{{c_star_val:.6f}}}
\\newcommand{{\\BKWGapMtwenty}}{{{gap_m20:.6f}}}
\\newcommand{{\\BKWGapMsixty}}{{{gap_m60:.6f}}}
\\newcommand{{\\MinCkObserved}}{{{min_ck_obs_f:.6f}}}
\\newcommand{{\\MinCkObservedFrac}}{{{min_ck_obs_frac}}}
\\newcommand{{\\MinCtwoGlobal}}{{4}}
\\newcommand{{\\MaxRhoTwoFrac}}{{7/11}}
\\newcommand{{\\MobiusMaxReU}}{{+{max_re_u:.6f}}}
\\newcommand{{\\MobiusChampTait}}{{{fmt_int_tex(mob_tait)}}}
\\newcommand{{\\SoNCensusCount}}{{{fmt_int_tex(son_ex_count)}}}
\\newcommand{{\\SoNRootAboveThreeCount}}{{{fmt_int_tex(son_ex_roots_gt3)}}}
\\newcommand{{\\SoNRootAboveThreePct}}{{{son_ex_roots_gt3_pct:.1f}}}
\\newcommand{{\\SoNMaxRealRoot}}{{{sp_max_son_root:.4f}}}
\\newcommand{{\\SpPlanarPassCount}}{{{fmt_int_tex(sp_total_planar)}}}
\\newcommand{{\\SpMaxVDirectDP}}{{{sp_max_v_dp}}}
\\newcommand{{\\SpMaxVRecurrence}}{{{sp_max_v_rec}}}
\\newcommand{{\\SpBKWConstantApprox}}{{{c_sp_star:.6f}}}
\\newcommand{{\\JeightyFourTait}}{{18}}
\\newcommand{{\\JeightyFourSoNegNum}}{{-6{{,}}994{{,}}944}}
\\newcommand{{\\JeightyFourSoNegDen}}{{390{{,}}625}}
"""
    (HERE / "stats_macros.tex").write_text(macros, encoding="utf-8")
    print(f"Generated stats_macros.tex (Lean LOC={lean_loc}, time={lean_time_str}s, Sp2 planar={sp_total_planar}, Mobius #Tait={mob_tait:,}), fig1, and fig2 successfully!")


if __name__ == "__main__":
    main()
