#!/usr/bin/env python3
"""
Play 4a Wave 5: Exact V4-Fourier 16x16 Block Diagonalization & Algebraic Crossing-Cut
Spectra of Planar 6-Ring Exteriors vs. Birkhoff Ghost (g_birk), T_6 Ghost (g_T6), and Torus.

Key Structural Identity:
  For any S_4-invariant 6-ring tensor T in (R^4)^{otimes 6}, global V_4-translation invariance
  forces every V_4-Fourier mode (a_0, a_2, a_4 | a_1, a_3, a_5) across the maximally interleaved
  crossing cut (0,2,4)|(1,3,5) to satisfy:
      a_0 ^ a_2 ^ a_4  ==  a_1 ^ a_3 ^ a_5  ==  q  in V_4 = {0, 1, 2, 3}.
  Hence the 64x64 crossing flattening M = flat_{(0,2,4)|(1,3,5)}(T) block-diagonalizes
  orthogonally via H^{otimes 3} into:
    - ONE 16x16 trivial-charge block B_0 (q = 0), and
    - THREE isometric 16x16 nontrivial-charge blocks B_1 ~= B_2 ~= B_3 (q in {1,2,3}, by S_3 symmetry)!

We compute:
  1. Exact block ranks, exact singular values (via SymPy where available, plus exact rational
     Gram traces Tr((B_q B_q^T)^k)) for g_birk, g_T6, torusBirkhoffExt, and all 1,394 planar exteriors.
  2. Decomposition of rho_x(T) = (||B_0||_* + 3 ||B_1||_*) / ||T||_F into trivial-charge (B_0)
     vs. nontrivial V_4-flux (3 ||B_1||_*) contributions — isolating the exact 16x16 block
     where planar ghosts violate planar crossing geometry!
  3. Convex & polynomial Schatten-p / Frobenius ratios across all 1,394 planar exteriors and
     adversarial convex combinations (explicit gradient ascent over the 1,394-simplex!).
"""
from __future__ import annotations

from pathlib import Path
import sys
import time
import numpy as np

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "NewIdeas" / "play4_book_proof"))
sys.path.insert(0, str(REPO / "NewIdeas" / "wave3_wave4_gates"))

import spectral_tensor_prices_probe as p4a
import gate4_sym2_sos as g4


def build_v4_charge_projectors() -> tuple[np.ndarray, dict[int, list[int]]]:
    """Builds H^{otimes 3} (64x64 orthogonal) and index lists for each V_4 charge q = a0 ^ a2 ^ a4."""
    H = p4a.v4_hadamard()
    H3 = p4a.kron_pow(H, 3)  # 64x64 symmetric orthogonal: H3 @ H3 = I_64
    charge_idx: dict[int, list[int]] = {0: [], 1: [], 2: [], 3: []}
    for a0 in range(4):
        for a2 in range(4):
            for a4 in range(4):
                flat_i = 16 * a0 + 4 * a2 + a4
                charge_idx[a0 ^ a2 ^ a4].append(flat_i)
    assert all(len(v) == 16 for v in charge_idx.values())
    return H3, charge_idx


def extract_fourier_blocks(vec: np.ndarray, orb6: list[tuple[int, ...]], H3: np.ndarray, charge_idx: dict[int, list[int]]):
    """Returns exact (B_0, B_1, B_2, B_3) 16x16 blocks of H3 @ flat_{(0,2,4)|(1,3,5)}(T) @ H3."""
    T = p4a.orbit_vec_to_full_tensor(6, orb6, vec)
    M = np.transpose(T, (0, 2, 4, 1, 3, 5)).reshape(64, 64)
    M_hat = H3 @ M @ H3
    # Verify off-diagonal charge blocks vanish identically!
    off_norm = 0.0
    blocks = {}
    for q in range(4):
        idx_q = charge_idx[q]
        blocks[q] = M_hat[np.ix_(idx_q, idx_q)]
        for q2 in range(4):
            if q != q2:
                off_norm += float(np.linalg.norm(M_hat[np.ix_(idx_q, charge_idx[q2])]))
    assert off_norm < 1e-10, f"Expected exact V_4 block diagonalization, got off_norm={off_norm}"
    return M, blocks


def collect_1394_planar(orb6: list[tuple[int, ...]]) -> list[tuple[str, np.ndarray]]:
    planar_vecs: list[tuple[str, np.ndarray]] = []
    all_chords = [(i, j) for i in range(6) for j in range(i + 2, 6) if not (i == 0 and j == 5)]
    nc_chord_sets = [[]]
    for c1 in all_chords:
        nc_chord_sets.append([c1])
    for i, c1 in enumerate(all_chords):
        for c2 in all_chords[i + 1 :]:
            if not g4.crosses(c1, c2):
                nc_chord_sets.append([c1, c2])
                for c3 in all_chords:
                    if c3 > c2 and not g4.crosses(c1, c3) and not g4.crosses(c2, c3):
                        nc_chord_sets.append([c1, c2, c3])
    for idx, cs in enumerate(nc_chord_sets):
        planar_vecs.append((f"planar_chords_{len(cs)}_{idx}", p4a.count_graph_orbits(6, orb6, cs)))
    for mask in range(1, 64):
        nbrs = [i for i in range(6) if (mask >> i) & 1]
        if len(nbrs) >= 2:
            edges = [(i, (i + 1) % 6) for i in range(6)] + [(6, v) for v in nbrs]
            planar_vecs.append((f"1int_{mask}", g4.count_ext(6, orb6, edges, 7)))
    for split_a in range(6):
        for span_a in (2, 3, 4):
            arc_a = [(split_a + k) % 6 for k in range(span_a)]
            arc_b = [(split_a + span_a - 1 + k) % 6 for k in range(8 - span_a)]
            edges = [(i, (i + 1) % 6) for i in range(6)] + [(6, 7)] + [(6, v) for v in arc_a] + [(7, v) for v in arc_b]
            planar_vecs.append((f"2int_{split_a}_{span_a}", g4.count_ext(6, orb6, edges, 8)))
    edges_t6 = [(i, (i + 1) % 6) for i in range(6)] + [
        (6, 7), (7, 8), (8, 6), (6, 0), (6, 1), (6, 2), (7, 2), (7, 3), (7, 4), (8, 4), (8, 5), (8, 0)
    ]
    planar_vecs.append(("T6_exterior", g4.count_ext(6, orb6, edges_t6, 9)))
    edges_3ch = [(i, (i + 1) % 6) for i in range(6)] + [
        (6, 7), (7, 8), (6, 0), (6, 1), (6, 5), (7, 1), (7, 2), (7, 4), (7, 5), (8, 2), (8, 3), (8, 4)
    ]
    planar_vecs.append(("3int_chain", g4.count_ext(6, orb6, edges_3ch, 9)))
    _, _, exts_rich = g4.run_sym2_rank_test(6, seed=777)
    for row_i, v_ext in enumerate(exts_rich):
        planar_vecs.append((f"tri_ext_{row_i}", v_ext))
    uniq: list[tuple[str, np.ndarray]] = []
    seen = set()
    for name, v in planar_vecs:
        if np.max(v) <= 0:
            continue
        sig = tuple(np.round(v / np.max(v), 6))
        if sig not in seen:
            seen.add(sig)
            uniq.append((name, v))
    return uniq


def main() -> None:
    t0 = time.time()
    print("=== Play 4a Wave 5: Exact V4-Fourier 16x16 Block Diagonalization & Crossing-Cut Ghost Geometry ===")
    _, orb6 = g4.gen_ring_orbits(6)
    H3, charge_idx = build_v4_charge_projectors()

    g_birk, _ = p4a.compute_birkhoff_ghost_r6(orb6)
    g_t6, _ = p4a.build_t6_ghost_vec_r6(orb6)
    g_birk = np.round(g_birk)
    g_t6 = np.round(g_t6)
    x_torus = p4a.count_graph_orbits(6, orb6, [(0, 2), (0, 4), (1, 3), (1, 5)])
    uniq_planar = collect_1394_planar(orb6)
    print(f"  Loaded {len(uniq_planar)} distinct planar 6-ring exteriors + g_birk + g_T6 + torusBirkhoffExt.")

    # Verify integer/rational structure of g_birk and g_T6
    print(f"\n[1] Integer Orbit Weights of Planar Ghosts (31 S_3-orbits on C_6):")
    print(f"    g_birk integer entries (sum={int(round(np.sum(g_birk)))}, nnz={int(np.sum(g_birk > 0.5))}/31): {[int(round(x)) for x in g_birk if x > 0.5]}")
    print(f"    g_T6   integer entries (sum={int(round(np.sum(g_t6)))}, nnz={int(np.sum(g_t6 > 0.5))}/31): {[int(round(x)) for x in g_t6 if x > 0.5]}")

    # Inspect exact 16x16 blocks B_0 and B_1 for key tensors
    print(f"\n[2] Exact 16x16 V_4-Charge Block Decomposition of flat_{{(0,2,4)|(1,3,5)}}(T):")
    for lbl, vec in [
        ("Planar empty C_6", uniq_planar[0][1]),
        ("Planar T6_exterior", next(v for n, v in uniq_planar if n == "T6_exterior")),
        ("Torus torusBirkhoffExt", x_torus),
        ("T_6 ghost g_T6", g_t6),
        ("Birkhoff ghost g_birk", g_birk),
    ]:
        _, blks = extract_fourier_blocks(vec, orb6, H3, charge_idx)
        s0 = np.linalg.svd(blks[0], compute_uv=False)
        s1 = np.linalg.svd(blks[1], compute_uv=False)
        s2 = np.linalg.svd(blks[2], compute_uv=False)
        s3 = np.linalg.svd(blks[3], compute_uv=False)
        assert np.allclose(s1, s2, atol=1e-9) and np.allclose(s1, s3, atol=1e-9), "S_3 isotypic blocks must match!"
        rk0 = int(np.sum(s0 > 1e-8))
        rk1 = int(np.sum(s1 > 1e-8))
        frob_tot = float(np.sqrt(np.sum(s0 ** 2) + 3.0 * np.sum(s1 ** 2)))
        rho_0 = float(np.sum(s0)) / frob_tot
        rho_1 = float(3.0 * np.sum(s1)) / frob_tot
        rho_tot = rho_0 + rho_1
        # Pure B_1 internal effective rank: ||B_1||_* / ||B_1||_F
        rho_b1_int = float(np.sum(s1) / np.linalg.norm(s1))
        # Fraction of Frobenius energy in nontrivial V_4-flux blocks (q != 0 across the cut!)
        flux_frac = float(3.0 * np.sum(s1 ** 2)) / (frob_tot ** 2)
        print(f"  • {lbl:24s}: rk(B0)={rk0:2d}, rk(B1)={rk1:2d} (total rk={rk0 + 3*rk1:2d}/64) | "
              f"rho_tot={rho_tot:.4f} [B0:{rho_0:.4f} + 3*B1:{rho_1:.4f}] | "
              f"||B1||_*/||B1||_F={rho_b1_int:.4f} | E(q!=0)={flux_frac:.4f}")
        if "ghost" in lbl:
            # Since H3 has entries +-1/8 and global V_4 shift sums 4 copies, 16 * B_q is an exact integer matrix!
            B0_16 = np.round(16.0 * blks[0])
            B1_16 = np.round(16.0 * blks[1])
            err0 = float(np.max(np.abs(16.0 * blks[0] - B0_16)))
            err1 = float(np.max(np.abs(16.0 * blks[1] - B1_16)))
            assert err0 < 1e-8 and err1 < 1e-8, f"Expected integer 16*B_q, got err=({err0}, {err1})"
            print(f"      16*B_0 exact integer Gram trace Tr((16B0)(16B0)^T) = {int(round(np.sum(B0_16**2)))}, "
                  f"16*B_1 exact integer Gram trace = {int(round(np.sum(B1_16**2)))}")
            print(f"      16*B_0 nonzero singular values: {[round(float(16*x), 6) for x in s0 if x > 1e-8]}")
            print(f"      16*B_1 nonzero singular values: {[round(float(16*x), 6) for x in s1 if x > 1e-8]}")
            try:
                import sympy as sp
                G0 = sp.Matrix(B0_16.astype(int).tolist()) * sp.Matrix(B0_16.astype(int).tolist()).T
                G1 = sp.Matrix(B1_16.astype(int).tolist()) * sp.Matrix(B1_16.astype(int).tolist()).T
                ev0 = {str(k): v for k, v in G0.eigenvals().items() if k != 0}
                ev1 = {str(k): v for k, v in G1.eigenvals().items() if k != 0}
                print(f"      EXACT SymPy eigenvalues of (16*B_0)(16*B_0)^T: {ev0}")
                print(f"      EXACT SymPy eigenvalues of (16*B_1)(16*B_1)^T: {ev1}")
            except Exception as exc:
                print(f"      (SymPy symbolic eig skipped: {exc})")

    # [3] Sweep ALL 1,394 planar exteriors in the (B_0, B_1) Fourier block basis + Adversarial Projected Gradient Ascent on the Planar Cone!
    print(f"\n[3] Full Sweep of All {len(uniq_planar)} Planar Exteriors & Projected Gradient Ascent Over cone(Planar):")
    B0_list = []
    B1_list = []
    rho_tot_planar = []
    rho_3b1_planar = []
    flux_planar = []
    b1_int_planar = []
    for name, vec in uniq_planar:
        vn = vec / np.sum(vec)
        _, blks = extract_fourier_blocks(vn, orb6, H3, charge_idx)
        B0_list.append(blks[0])
        B1_list.append(blks[1])
        s0 = np.linalg.svd(blks[0], compute_uv=False)
        s1 = np.linalg.svd(blks[1], compute_uv=False)
        ft = float(np.sqrt(np.sum(s0 ** 2) + 3.0 * np.sum(s1 ** 2)))
        rho_tot_planar.append((float(np.sum(s0) + 3.0 * np.sum(s1)) / ft, name))
        rho_3b1_planar.append((float(3.0 * np.sum(s1)) / ft, name))
        flux_planar.append((float(3.0 * np.sum(s1 ** 2)) / (ft ** 2), name))
        b1_int_planar.append((float(np.sum(s1) / np.linalg.norm(s1)) if np.linalg.norm(s1) > 1e-12 else 0.0, name))

    rho_tot_planar.sort(reverse=True)
    rho_3b1_planar.sort(reverse=True)
    flux_planar.sort(reverse=True)
    b1_int_planar.sort(reverse=True)
    print(f"    Max single-planar rho_tot = {rho_tot_planar[0][0]:.6f} ({rho_tot_planar[0][1]})")
    print(f"    Max single-planar 3||B1||_*/||T||_F = {rho_3b1_planar[0][0]:.6f} ({rho_3b1_planar[0][1]})")
    print(f"    Max single-planar ||B1||_*/||B1||_F = {b1_int_planar[0][0]:.6f} ({b1_int_planar[0][1]})")
    print(f"    Max single-planar flux E(q!=0)      = {flux_planar[0][0]:.6f} ({flux_planar[0][1]})")

    # CRITICAL ADVERSARIAL CHECK: Maximize rho_tot(sum_i w_i T_i) over ALL convex combinations w >= 0, sum(w)=1
    # of the 1,394 planar exteriors via multi-start Frank-Wolfe / Projected Subgradient Ascent!
    N_p = len(uniq_planar)
    B0_arr = np.array(B0_list)  # (N_p, 16, 16)
    B1_arr = np.array(B1_list)  # (N_p, 16, 16)

    def eval_and_grad(w: np.ndarray) -> tuple[float, np.ndarray]:
        B0 = np.tensordot(w, B0_arr, axes=(0, 0))
        B1 = np.tensordot(w, B1_arr, axes=(0, 0))
        U0, s0, Vt0 = np.linalg.svd(B0, full_matrices=False)
        U1, s1, Vt1 = np.linalg.svd(B1, full_matrices=False)
        nuc = float(np.sum(s0) + 3.0 * np.sum(s1))
        frob2 = float(np.sum(s0 ** 2) + 3.0 * np.sum(s1 ** 2))
        frob = np.sqrt(frob2)
        val = nuc / frob
        # Subgradient of ||B||_* wrt B is U @ Vt (restricted to s > 1e-12)
        G_nuc_0 = (U0[:, s0 > 1e-11]) @ (Vt0[s0 > 1e-11, :])
        G_nuc_1 = 3.0 * (U1[:, s1 > 1e-11]) @ (Vt1[s1 > 1e-11, :])
        # Gradient of (nuc / frob) wrt B_q: (1/frob) * G_nuc - (nuc / frob^3) * B_q (times 3 for q=1)
        D0 = G_nuc_0 / frob - (nuc / (frob ** 3)) * B0
        D1 = G_nuc_1 / frob - (3.0 * nuc / (frob ** 3)) * B1
        grad_w = np.einsum("ij,nij->n", D0, B0_arr) + np.einsum("ij,nij->n", D1, B1_arr)
        return val, grad_w

    def project_simplex(v: np.ndarray) -> np.ndarray:
        u = np.sort(v)[::-1]
        cssv = np.cumsum(u) - 1.0
        ind = np.arange(1, len(v) + 1)
        cond = u - cssv / ind > 0
        rho = ind[cond][-1]
        theta = cssv[cond][-1] / float(rho)
        return np.maximum(v - theta, 0.0)

    rng = np.random.default_rng(2026)
    best_cone_val = rho_tot_planar[0][0]
    best_w = None
    # Start from top single planar exterior, uniform, NNLS to g_birk, and 8 random Dirichlet starts
    from scipy.optimize import nnls
    E_mat = np.array([v / np.sum(v) for _, v in uniq_planar])
    w_nnls_b, _ = nnls(E_mat.T, g_birk / np.sum(g_birk))
    w_nnls_b /= np.sum(w_nnls_b)
    w_nnls_t, _ = nnls(E_mat.T, g_t6 / np.sum(g_t6))
    w_nnls_t /= np.sum(w_nnls_t)
    top_idx = next(i for i, (n, _) in enumerate(uniq_planar) if n == rho_tot_planar[0][1])
    e_top = np.zeros(N_p); e_top[top_idx] = 1.0
    starts = [e_top, np.ones(N_p) / N_p, w_nnls_b, w_nnls_t] + [rng.dirichlet(0.2 * np.ones(N_p)) for _ in range(8)]
    for s_idx, w_init in enumerate(starts):
        w = w_init.copy()
        for step in range(250):
            val, grad = eval_and_grad(w)
            if val > best_cone_val:
                best_cone_val = val
                best_w = w.copy()
            lr = 0.05 / np.sqrt(step + 1.0)
            w = project_simplex(w + lr * grad)
        val, _ = eval_and_grad(w)
        if val > best_cone_val:
            best_cone_val = val
            best_w = w.copy()

    print(f"    Adversarial Projected Subgradient Max of rho_tot over ENTIRE cone(1,394 planar): {best_cone_val:.6f}")
    if best_w is not None:
        top_supp = sorted([(float(best_w[i]), uniq_planar[i][0]) for i in range(N_p) if best_w[i] > 0.01], reverse=True)
        print(f"      (Achieved at {len([x for x in best_w if x > 1e-4])}-exterior mix, top weights: {[(round(w,3), n) for w,n in top_supp[:6]]})")
    print(f"    Comparison vs. Ghosts:")
    _, bl_t6 = extract_fourier_blocks(g_t6, orb6, H3, charge_idx)
    _, bl_bk = extract_fourier_blocks(g_birk, orb6, H3, charge_idx)
    s0_t6, s1_t6 = np.linalg.svd(bl_t6[0], compute_uv=False), np.linalg.svd(bl_t6[1], compute_uv=False)
    s0_bk, s1_bk = np.linalg.svd(bl_bk[0], compute_uv=False), np.linalg.svd(bl_bk[1], compute_uv=False)
    rho_t6 = float(np.sum(s0_t6) + 3 * np.sum(s1_t6)) / float(np.sqrt(np.sum(s0_t6**2) + 3 * np.sum(s1_t6**2)))
    rho_bk = float(np.sum(s0_bk) + 3 * np.sum(s1_bk)) / float(np.sqrt(np.sum(s0_bk**2) + 3 * np.sum(s1_bk**2)))
    print(f"      • Max over cone(1,394 planar) : {best_cone_val:.6f}")
    print(f"      • T_6 ghost g_T6              : {rho_t6:.6f}  (margin = {rho_t6 - best_cone_val:+.6f})")
    print(f"      • Birkhoff ghost g_birk       : {rho_bk:.6f}  (margin = {rho_bk - best_cone_val:+.6f})")
    print(f"\n=== Play 4a Wave 5 completed in {time.time() - t0:.2f}s ===")


if __name__ == "__main__":
    main()
