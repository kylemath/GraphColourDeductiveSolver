#!/usr/bin/env python3
"""
Play 4a: Strassen Spectral Tensor Prices, V4-Fourier Diagonalization & Cut-Flattening
Ranks on Chromatic K3Prog Tensors, Catalan Kempe Cubes, Planar Exteriors, Toroidal
Exteriors, and Birkhoff / T6 Planar Ghosts.

Tests whether Strassen's asymptotic spectrum invariants (prices.tex / curvature.tex:
bipartition flattening ranks, V4-Fourier spectrum, nuclear-norm/PSD cones, and
non-crossing vs. crossing cut tradeoffs) separate planar ghosts (g_birk, g_T6) or
toroidal exteriors from real planar exterior count tensors N_{G_ext} without Kempe swaps.
"""
from __future__ import annotations

from collections import defaultdict
from itertools import combinations
from pathlib import Path
import math
import re
import sys
import time
import numpy as np

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "NewIdeas" / "wave3_wave4_gates"))
import gate4_sym2_sos as g4


def v4_hadamard() -> np.ndarray:
    """Normalized 4x4 Walsh-Hadamard matrix on V_4 = Z_2 x Z_2 (H^T = H, H^2 = I)."""
    H = np.zeros((4, 4), dtype=float)
    for x in range(4):
        for y in range(4):
            pop = bin(x & y).count("1")
            H[x, y] = 0.5 * (1.0 if pop % 2 == 0 else -1.0)
    return H


def kron_pow(M: np.ndarray, r: int) -> np.ndarray:
    out = np.array([[1.0]])
    for _ in range(r):
        out = np.kron(out, M)
    return out


def orbit_vec_to_full_tensor(r: int, orb_list: list[tuple[int, ...]], vec: np.ndarray) -> np.ndarray:
    """Expands an S_3-orbit count vector (indexed by V_4-normalized canonical orbits)
    into the full S_4-invariant r-mode tensor T in (R^4)^{otimes r}."""
    orb_map = {can: idx for idx, can in enumerate(orb_list)}
    T = np.zeros((4,) * r, dtype=float)
    # Enumerate all 4^r colourings (r <= 7 -> at most 16,384)
    shape = (4,) * r
    for tup in np.ndindex(*shape):
        if any(tup[i] == tup[(i + 1) % r] for i in range(r)):
            continue
        c0 = tup[0]
        v4_norm = tuple(c ^ c0 for c in tup)
        mp, nxt, can = {0: 0}, 1, []
        for x in v4_norm:
            if x not in mp:
                mp[x] = nxt
                nxt += 1
            can.append(mp[x])
        T[tup] = vec[orb_map[tuple(can)]]
    return T


def flatten_rank_and_svals(T: np.ndarray, cut_A: tuple[int, ...], tol: float = 1e-8) -> tuple[int, np.ndarray]:
    r = T.ndim
    cut_B = tuple(i for i in range(r) if i not in cut_A)
    perm = cut_A + cut_B
    M = np.transpose(T, perm).reshape(4 ** len(cut_A), 4 ** len(cut_B))
    s = np.linalg.svd(M, compute_uv=False)
    rk = int(np.sum(s > tol))
    return rk, s


def is_contiguous_cut(r: int, cut_A: tuple[int, ...]) -> bool:
    sA = set(cut_A)
    transitions = sum(1 for i in range(r) if (i in sA) != (((i + 1) % r) in sA))
    return transitions == 2


def build_catalan_cube_tensor(r: int, theta: int, col_seed: tuple[int, ...], M_cat: list[tuple[int, int]]) -> np.ndarray:
    """Exact S_4-shift-invariant tensor indicator 1_{Q_{theta, M_cat}(col_seed)} in {0,1}^{4^r}."""
    T_tr = [v for v in range(r) if (col_seed[v] ^ col_seed[(v + 1) % r]) not in (0, theta)]
    n_tr = len(T_tr)
    assert n_tr % 2 == 0
    # Compute DCheck.arcRegions
    def same_face(i: int, j: int) -> bool:
        return all((a <= i < b) == (a <= j < b) for a, b in M_cat)

    reps: list[int] = []
    for j in range(n_tr):
        if not any(same_face(r0, j) for r0 in reps):
            reps.append(j)
    lab = [next(idx for idx, r0 in enumerate(reps) if same_face(r0, j)) for j in range(n_tr)]
    K = max(len(reps) - 1, 0)
    T = np.zeros((4,) * r, dtype=float)
    if n_tr == 0:
        corners = [col_seed]
    else:
        arc_of = [(sum(1 for t in T_tr if t < v) + n_tr - 1) % n_tr for v in range(r)]
        g0 = lab[arc_of[0]]
        corners = []
        for s in range(1 << K):
            rb0 = (g0 != 0) and bool((s >> (g0 - 1)) & 1)
            c_new = tuple(
                (col_seed[v] ^ theta)
                if (((lab[arc_of[v]] != 0) and bool((s >> (lab[arc_of[v]] - 1)) & 1)) ^ rb0)
                else col_seed[v]
                for v in range(r)
            )
            corners.append(c_new)
    for c in set(corners):
        for sh in range(4):
            T[tuple(x ^ sh for x in c)] = 1.0
    return T


def build_t6_ghost_vec_r6(orb_list: list[tuple[int, ...]]) -> np.ndarray:
    """Constructs the exact non-negative T_6 ghost g_T6 in col(P_6) from ZeroKempeObstruction.lean
    (supported outside S_0(T_6), where T_6 is the 3-interior-vertex triangle tile on C_6)."""
    # T_6 interior: 3 mutually adjacent vertices a,b,c forming a triangle, attached around C_6:
    # a adj {0,1,2}, b adj {2,3,4}, c adj {4,5,0} (degree-5 triangle core inside 6-ring!)
    n_orb = len(orb_list)
    ext_t6 = np.zeros(n_orb, dtype=bool)
    for oi, can in enumerate(orb_list):
        ok = False
        for ca in range(4):
            if ca in (can[0], can[1], can[2]):
                continue
            for cb in range(4):
                if cb == ca or cb in (can[2], can[3], can[4]):
                    continue
                for cc in range(4):
                    if cc in (ca, cb, can[4], can[5], can[0]):
                        continue
                    ok = True
                    break
                if ok:
                    break
            if ok:
                break
        ext_t6[oi] = ok
    # Build P_6 non-crossing partition matrix
    ncps = g4.gen_nc_partitions(6)
    P = np.zeros((n_orb, len(ncps)), dtype=float)
    for pi, blocks in enumerate(ncps):
        for oi, can in enumerate(orb_list):
            if all(len({can[v] for v in b}) == 1 for b in blocks):
                P[oi, pi] = 1.0
    # Find non-negative ghost in col(P) supported strictly on ~ext_t6 via LP
    from scipy.optimize import linprog
    U, s, _ = np.linalg.svd(P, full_matrices=False)
    rk = int(np.sum(s > 1e-9))
    B = U[:, :rk]  # columns span col(P)
    # Solve B alpha >= 0, (B alpha)[ext_t6] == 0, sum((B alpha)[~ext_t6]) == 1
    bad_idx = np.where(~ext_t6)[0]
    good_idx = np.where(ext_t6)[0]
    A_eq = np.vstack([B[good_idx, :], B[bad_idx, :].sum(axis=0, keepdims=True)])
    b_eq = np.zeros(len(good_idx) + 1)
    b_eq[-1] = 1.0
    res = linprog(np.zeros(rk), A_ub=-B[bad_idx, :], b_ub=np.zeros(len(bad_idx)), A_eq=A_eq, b_eq=b_eq, bounds=(None, None), method="highs")
    assert res.success, "Expected non-negative ghost for T_6!"
    g = B @ res.x
    g[np.abs(g) < 1e-10] = 0.0
    # Normalize minimum positive entry to 1
    g /= np.min(g[g > 1e-9])
    return g, ext_t6


def compute_birkhoff_ghost_r6(orb_list: list[tuple[int, ...]]) -> tuple[np.ndarray, np.ndarray]:
    """Exact unique 1D Birkhoff Diamond (cf_0) ghost g_birk in col(P_6)."""
    # cf_0 (Birkhoff diamond): 4 interior vertices 0,1,2,3:
    # ringAdj: 0:[0,1,2], 1:[2,3,4], 2:[4,5,0], 3:[0,3]?? Let's parse exact cf_0 from DischargingData633.lean!
    txt = (REPO / "FourColor" / "Discharging" / "DischargingData633.lean").read_text(encoding="utf-8")
    m = re.search(r"mkCfg\s+0\s+6\s+#\[(.*)\]", txt)
    assert m
    rows = []
    for rm in re.finditer(r"#\[([^\[\]]*)\]", m.group(1)):
        row = [(tok.strip().split()[0] == "R", int(tok.strip().split()[1])) for tok in rm.group(1).split(",") if tok.strip()]
        rows.append(row)
    m_int = len(rows)
    rA = [[v for is_r, v in row if is_r] for row in rows]
    iA = [[v for is_r, v in row if not is_r] for row in rows]
    n_orb = len(orb_list)
    ext = np.zeros(n_orb, dtype=bool)
    for oi, can in enumerate(orb_list):
        assign = [-1] * m_int

        def bt(a: int) -> bool:
            if a == m_int:
                return True
            forb = {can[t] for t in rA[a]} | {assign[b] for b in iA[a] if b < a}
            for c in range(4):
                if c not in forb:
                    assign[a] = c
                    if bt(a + 1):
                        return True
            assign[a] = -1
            return False

        ext[oi] = bt(0)
    ncps = g4.gen_nc_partitions(6)
    P = np.zeros((n_orb, len(ncps)), dtype=float)
    for pi, blocks in enumerate(ncps):
        for oi, can in enumerate(orb_list):
            if all(len({can[v] for v in b}) == 1 for b in blocks):
                P[oi, pi] = 1.0
    from scipy.optimize import linprog
    U, s, _ = np.linalg.svd(P, full_matrices=False)
    rk = int(np.sum(s > 1e-9))
    B = U[:, :rk]
    bad_idx = np.where(~ext)[0]
    good_idx = np.where(ext)[0]
    A_eq = np.vstack([B[good_idx, :], B[bad_idx, :].sum(axis=0, keepdims=True)])
    b_eq = np.zeros(len(good_idx) + 1)
    b_eq[-1] = 1.0
    res = linprog(np.zeros(rk), A_ub=-B[bad_idx, :], b_ub=np.zeros(len(bad_idx)), A_eq=A_eq, b_eq=b_eq, bounds=(None, None), method="highs")
    assert res.success, "Expected non-negative ghost for cf_0!"
    g = B @ res.x
    g[np.abs(g) < 1e-10] = 0.0
    g /= np.min(g[g > 1e-9])
    return g, ext


def count_graph_orbits(r: int, orb_list: list[tuple[int, ...]], chords: list[tuple[int, int]]) -> np.ndarray:
    """Count vector for exterior graph on C_r plus given chords (planar or toroidal)."""
    edges = [(i, (i + 1) % r) for i in range(r)] + chords
    return g4.count_ext(r, orb_list, edges, r)


def main() -> None:
    t0 = time.time()
    print("=== Play 4a: Strassen Spectral Tensor Prices & Flattening Cuts on Chromatic K3Prog Tensors ===")

    # 1. Exact V4-Fourier diagonalization of edge wire & seedK3 tensor
    H = v4_hadamard()
    E_wire = np.ones((4, 4)) - np.eye(4)
    E_hat = H @ E_wire @ H
    diag_E = np.diag(E_hat)
    assert np.allclose(E_hat, np.diag(diag_E))
    T_K3 = np.zeros((4, 4, 4))
    for a in range(4):
        for b in range(4):
            for c in range(4):
                if a != b and b != c and a != c:
                    T_K3[a, b, c] = 1.0
    T_K3_hat = np.einsum("ia,jb,kc,abc->ijk", H, H, H, T_K3)
    # Check flattening rank of T_K3 across (0)|(1,2)
    rk_k3, sv_k3 = flatten_rank_and_svals(T_K3, (0,))
    print("\n[1] V4-Fourier Spectral Geometry of Edge Wire E and Triangle Gate seedK3 (T_K3):")
    print(f"    Edge wire E = 1_(x!=y):  V4-Fourier spectrum = {np.round(diag_E, 4).tolist()}  (rank 4, price = log2(4) = 2.00 bits)")
    print(f"    T_K3 (seedK3):           flattening rank (1|2) = {rk_k3}, singular values = {np.round(sv_k3, 4).tolist()}")
    nz_k3 = [(i, j, k, round(float(T_K3_hat[i, j, k]), 4)) for i in range(4) for j in range(4) for k in range(4) if abs(T_K3_hat[i, j, k]) > 1e-9]
    print(f"    T_K3 V4-Fourier support: {len(nz_k3)} / 64 nonzero modes: {nz_k3[:8]} ...")

    # Check Catalan theta-cube flattening ranks (binary wires of V4/<theta>!)
    print("\n[2] Catalan θ-Cube Tensors as Non-Crossing Binary Wires (prices.tex):")
    # r = 6, theta = 1, 2-transition & 4-transition cubes
    seed_2tr = (0, 1, 0, 2, 3, 2)  # transitions at 2->3 (0^2=2) and 5->0 (2^0=2): p=1
    seed_4tr = (0, 2, 0, 2, 0, 2)  # 6 transitions -> p=3!
    seed_4tr_p2 = (0, 1, 2, 3, 0, 2)  # check transitions for theta=1: diffs 1,3,1,3,2,2 -> 4 transitions at 1,3,4,5 (p=2)
    for label, col, M_cat in [
        ("p=1 cube [(0,1)]", seed_2tr, [(0, 1)]),
        ("p=2 cube M1=[(0,1),(2,3)]", seed_4tr_p2, [(0, 1), (2, 3)]),
        ("p=2 cube M2=[(0,3),(1,2)]", seed_4tr_p2, [(0, 3), (1, 2)]),
    ]:
        Qc = build_catalan_cube_tensor(6, 1, col, M_cat)
        # Check flattening ranks across contiguous 3|3 cuts and crossing 3|3 cut (0,2,4)|(1,3,5)
        rks_contig = [flatten_rank_and_svals(Qc, (i, (i + 1) % 6, (i + 2) % 6))[0] for i in range(3)]
        rk_cross, _ = flatten_rank_and_svals(Qc, (0, 2, 4))
        print(f"    {label:28s}: contiguous 3|3 ranks = {rks_contig} (prices { [round(math.log2(x),2) for x in rks_contig] }), crossing (0,2,4)|(1,3,5) rank = {rk_cross}")

    # 3. THE BIG TEST: Flattening ranks & spectral prices of Real Planar Exteriors vs. Birkhoff Ghost g_birk, T_6 Ghost g_T6, and Toroidal Exterior!
    print("\n[3] Strassen Cut-Flattening Ranks & Spectral Prices at r = 6: Real Planar Exteriors vs. Ghosts vs. Torus:")
    _, orb6 = g4.gen_ring_orbits(6)
    g_birk, ext_birk = compute_birkhoff_ghost_r6(orb6)
    g_t6, ext_t6 = build_t6_ghost_vec_r6(orb6)
    x_torus = count_graph_orbits(6, orb6, [(0, 2), (0, 4), (1, 3), (1, 5)])
    assert np.all(x_torus[ext_birk] == 0), "torusBirkhoffExt must avoid S_0(cf_0)!"

    # Generate rich set of genuine planar 6-ring exteriors (chorded, triangulated, 1..3 interior vertices, fullerene caps)
    planar_vecs: list[tuple[str, np.ndarray]] = []
    # Empty 6-ring + all non-crossing chord subsets (1..3 chords)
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
        planar_vecs.append((f"planar_chords_{len(cs)}_{idx}", count_graph_orbits(6, orb6, cs)))
    # Add planar exteriors with 1, 2, 3 interior vertices (wheels, double-wheels, T_6-like and random planar triangulations)
    # 1 interior vertex attached to subsets of C_6
    for mask in range(1, 64):
        nbrs = [i for i in range(6) if (mask >> i) & 1]
        if len(nbrs) >= 2:
            edges = [(i, (i + 1) % 6) for i in range(6)] + [(6, v) for v in nbrs]
            planar_vecs.append((f"1int_{mask}", g4.count_ext(6, orb6, edges, 7)))
    # 2 adjacent interior vertices splitting C_6 into two contiguous arcs
    for split_a in range(6):
        for span_a in (2, 3, 4):
            arc_a = [(split_a + k) % 6 for k in range(span_a)]
            arc_b = [(split_a + span_a - 1 + k) % 6 for k in range(8 - span_a)]
            edges = [(i, (i + 1) % 6) for i in range(6)] + [(6, 7)] + [(6, v) for v in arc_a] + [(7, v) for v in arc_b]
            planar_vecs.append((f"2int_{split_a}_{span_a}", g4.count_ext(6, orb6, edges, 8)))
    # 3 interior vertices forming a triangle (T_6 itself as an exterior!) and a 4-vertex Birkhoff exterior!
    edges_t6 = [(i, (i + 1) % 6) for i in range(6)] + [(6, 7), (7, 8), (8, 6), (6, 0), (6, 1), (6, 2), (7, 2), (7, 3), (7, 4), (8, 4), (8, 5), (8, 0)]
    planar_vecs.append(("T6_exterior", g4.count_ext(6, orb6, edges_t6, 9)))
    # 3 interior vertices in a chain (fullerene-like)
    edges_3ch = [(i, (i + 1) % 6) for i in range(6)] + [(6, 7), (7, 8), (6, 0), (6, 1), (6, 5), (7, 1), (7, 2), (7, 4), (7, 5), (8, 2), (8, 3), (8, 4)]
    planar_vecs.append(("3int_chain", g4.count_ext(6, orb6, edges_3ch, 9)))

    # Add planar exteriors from gate4_sym2_sos's rich planar generator (1,751+ distinct planar exteriors!)
    _, _, exts_rich = g4.run_sym2_rank_test(6, seed=777)
    for row_i, v_ext in enumerate(exts_rich):
        planar_vecs.append((f"tri_ext_{row_i}", v_ext))

    # Deduplicate planar vectors up to positive scaling
    uniq_planar: list[tuple[str, np.ndarray]] = []
    seen_sig = set()
    for name, v in planar_vecs:
        if np.max(v) <= 0:
            continue
        vn = tuple(np.round(v / np.max(v), 6))
        if vn not in seen_sig:
            seen_sig.add(vn)
            uniq_planar.append((name, v))
    print(f"    Evaluating {len(uniq_planar)} distinct planar 6-ring exteriors vs. g_birk, g_T6, and torusBirkhoffExt...")

    cuts_24_contig = [(i, (i + 1) % 6) for i in range(6)]
    cuts_24_cross = [c for c in combinations(range(6), 2) if not is_contiguous_cut(6, c)]
    cuts_33_contig = [(0, 1, 2), (1, 2, 3), (2, 3, 4)]
    cuts_33_cross = [c for c in combinations(range(6), 3) if 0 in c and not is_contiguous_cut(6, c)]

    def tensor_profile(vec: np.ndarray):
        T = orbit_vec_to_full_tensor(6, orb6, vec)
        mass = float(np.sum(T))
        r24c = [flatten_rank_and_svals(T, c)[0] for c in cuts_24_contig]
        r24x = [flatten_rank_and_svals(T, c)[0] for c in cuts_24_cross]
        s33c = [flatten_rank_and_svals(T, c)[1] for c in cuts_33_contig]
        s33x = [flatten_rank_and_svals(T, c)[1] for c in cuts_33_cross]
        r33c = [int(np.sum(sv > 1e-8)) for sv in s33c]
        r33x = [int(np.sum(sv > 1e-8)) for sv in s33x]
        # Scale-invariant nuclear/Frobenius ratio (non-convex, spectral complexity)
        nuc_frob_c = max(float(np.sum(sv) / np.linalg.norm(sv)) for sv in s33c)
        nuc_frob_x = max(float(np.sum(sv) / np.linalg.norm(sv)) for sv in s33x)
        # CONVEX homogenized nuclear norm Phi_{A|B}(T) = ||flat_{A|B}(T)||_* / sum(T)
        # Subadditive on the convex cone of nonnegative tensors!
        phi_c_vec = [float(np.sum(sv) / mass) for sv in s33c]
        phi_x_vec = [float(np.sum(sv) / mass) for sv in s33x]
        # Operator norm (largest singular value) / sum(T) (also convex!)
        op_c_vec = [float(sv[0] / mass) for sv in s33c]
        op_x_vec = [float(sv[0] / mass) for sv in s33x]
        M_sym = np.transpose(T, (0, 1, 2, 5, 4, 3)).reshape(64, 64)
        min_eig_sym = float(np.min(np.linalg.eigvalsh(0.5 * (M_sym + M_sym.T))))
        return {
            "max_24c": max(r24c), "min_24c": min(r24c),
            "max_24x": max(r24x),
            "max_33c": max(r33c), "min_33c": min(r33c), "r33c": r33c,
            "max_33x": max(r33x), "r33x": r33x,
            "nuc_c": nuc_frob_c, "nuc_x": nuc_frob_x,
            "phi_c_max": max(phi_c_vec), "phi_c_mean": float(np.mean(phi_c_vec)),
            "phi_x_max": max(phi_x_vec), "phi_x_mean": float(np.mean(phi_x_vec)),
            "phi_vec": np.array(phi_c_vec + phi_x_vec + op_c_vec + op_x_vec, dtype=float),
            "min_eig_sym": min_eig_sym,
            "T": T,
        }

    p_profs = [(name, tensor_profile(v)) for name, v in uniq_planar]
    prof_birk = tensor_profile(g_birk)
    prof_t6 = tensor_profile(g_t6)
    prof_torus = tensor_profile(x_torus)

    max_planar_24c = max(p["max_24c"] for _, p in p_profs)
    max_planar_33c = max(p["max_33c"] for _, p in p_profs)
    max_planar_33x = max(p["max_33x"] for _, p in p_profs)
    min_planar_33c = min(p["min_33c"] for _, p in p_profs)
    max_planar_nuc_c = max(p["nuc_c"] for _, p in p_profs)
    max_planar_nuc_x = max(p["nuc_x"] for _, p in p_profs)
    max_planar_phi_c = max(p["phi_c_max"] for _, p in p_profs)
    max_planar_phi_x = max(p["phi_x_max"] for _, p in p_profs)
    max_planar_phi_x_mean = max(p["phi_x_mean"] for _, p in p_profs)

    print(f"\n    Planar 6-ring exteriors ({len(p_profs)} distinct, incl. flip-walk triangulations):")
    print(f"      2|4 contig rank range : [{min(p['min_24c'] for _,p in p_profs)}, {max_planar_24c}]")
    print(f"      3|3 contig rank range : [{min_planar_33c}, {max_planar_33c}]  (log2 price <= {math.log2(max_planar_33c):.3f} bits)")
    print(f"      3|3 cross  rank range : [{min(min(p['r33x']) for _,p in p_profs)}, {max_planar_33x}]  (log2 price <= {math.log2(max_planar_33x):.3f} bits)")
    print(f"      3|3 nuc/Frob (noncvx) : contig <= {max_planar_nuc_c:.4f}, cross <= {max_planar_nuc_x:.4f}")
    print(f"      3|3 Phi=||M||_*/1^T X : contig <= {max_planar_phi_c:.6f}, cross_max <= {max_planar_phi_x:.6f}, cross_mean <= {max_planar_phi_x_mean:.6f}")

    for lbl, pr in [("Birkhoff ghost g_birk", prof_birk), ("T_6 ghost g_T6", prof_t6), ("Torus torusBirkhoffExt", prof_torus)]:
        print(f"\n    {lbl}:")
        print(f"      3|3 contig ranks : {pr['r33c']}  | 3|3 cross ranks : {pr['r33x']}")
        print(f"      3|3 nuc/Frob     : contig={pr['nuc_c']:.4f}, cross={pr['nuc_x']:.4f}")
        print(f"      3|3 Phi=||M||_*/1^T X (CONVEX!): contig_max={pr['phi_c_max']:.6f}, cross_max={pr['phi_x_max']:.6f}, cross_mean={pr['phi_x_mean']:.6f}")

    # LP test: Does ANY nonnegative linear combination of the 20 convex Schatten functionals
    # (10 nuclear norms + 10 spectral norms over all 3|3 cuts) strictly separate g_birk or g_T6
    # from the ENTIRE convex cone of all 1,751+ planar exteriors?!
    from scipy.optimize import linprog
    P_phi = np.vstack([p["phi_vec"] for _, p in p_profs])  # shape (N_planar, 20)
    print("\n    [CONVEX SDP-RELAXATION FARKAS TEST] Testing nonnegative weights a >= 0 on 20 convex cut norms (||M||_* & ||M||_op):")
    for lbl, pr in [("Birkhoff ghost g_birk", prof_birk), ("T_6 ghost g_T6", prof_t6), ("Torus torusBirkhoffExt", prof_torus)]:
        # Maximize (a . pr["phi_vec"] - t) s.t. P_phi @ a <= t * 1, a >= 0, sum(a) == 1
        # Equivalently minimize t - a . pr["phi_vec"]
        n_feat = P_phi.shape[1]
        c_obj = np.concatenate([-pr["phi_vec"], [1.0]])  # vars = [a (20), t (1)]
        A_ub = np.hstack([P_phi, -np.ones((P_phi.shape[0], 1))])
        b_ub = np.zeros(P_phi.shape[0])
        A_eq = np.zeros((1, n_feat + 1))
        A_eq[0, :n_feat] = 1.0
        b_eq = np.array([1.0])
        bounds = [(0.0, None)] * n_feat + [(None, None)]
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        gap = -res.fun if res.success else 0.0
        a_opt = res.x[:n_feat] if res.success else np.zeros(n_feat)
        t_opt = res.x[-1] if res.success else 0.0
        sep_str = f"SEPARATED! gap = +{gap:.6f} (ghost={float(a_opt @ pr['phi_vec']):.6f} > max_planar={t_opt:.6f})" if gap > 1e-7 else f"NOT separated (max gap = {gap:.6f})"
        print(f"      {lbl:24s}: {sep_str}")
        if gap > 1e-7:
            nz_w = [(i, round(float(w), 4)) for i, w in enumerate(a_opt) if w > 1e-4]
            print(f"        winning cut-norm weights (0-2:nuc_contig, 3-9:nuc_cross, 10-12:op_contig, 13-19:op_cross): {nz_w}")

    top_planar_33c = sorted(p_profs, key=lambda kv: (kv[1]["phi_x_mean"], kv[1]["nuc_x"]), reverse=True)[:5]
    print("\n    Top-5 highest crossing-cut convex nuclear norm planar exteriors:")
    for name, pr in top_planar_33c:
        print(f"      {name:24s}: 3|3 contig={pr['r33c']}, 3|3 cross={pr['r33x']}, nuc_x={pr['nuc_x']:.4f}, phi_x_mean={pr['phi_x_mean']:.6f}")

    # 5. Check PSD / Non-Crossing Spectral Rank Barrier:
    # For EVERY planar exterior G_ext with mirror reflection symmetry, M_sym = flat((0,1,2)|(5,4,3)) is PSD?
    # Better: check if ANY linear combination of flattening Gram matrices or rank bounds separates g_birk / g_T6!
    # Wait: test Strassen's multiplicative inequality F(T1 otimes T2) = F(T1) F(T2) and check
    # whether g_birk or g_T6 violates the PLANAR NON-CROSSING CUT RANK BOUND (e.g., max 3|3 contig rank of any
    # nonnegative combination of planar exteriors vs single planar exterior vs non-crossing partition basis P_6!)
    ncps6 = g4.gen_nc_partitions(6)
    ncp_r33c = []
    ncp_r33x = []
    for pi, blocks in enumerate(ncps6):
        v_pi = np.array([1.0 if all(len({can[v] for v in b}) == 1 for b in blocks) else 0.0 for can in orb6])
        T_pi = orbit_vec_to_full_tensor(6, orb6, v_pi)
        ncp_r33c.append(max(flatten_rank_and_svals(T_pi, c)[0] for c in cuts_33_contig))
        ncp_r33x.append(max(flatten_rank_and_svals(T_pi, c)[0] for c in cuts_33_cross))
    print(f"\n[4] Non-Crossing Partition Basis P_6 ({len(ncps6)} basis tensors) Cut-Flattening Ranks:")
    print(f"    Max 3|3 contig rank of single NCP basis tensor: {max(ncp_r33c)}  (hist: {dict(sorted({k: ncp_r33c.count(k) for k in set(ncp_r33c)}.items()))})")
    print(f"    Max 3|3 cross  rank of single NCP basis tensor: {max(ncp_r33x)}  (hist: {dict(sorted({k: ncp_r33x.count(k) for k in set(ncp_r33x)}.items()))})")

    # 6. Check V4-Fourier positivity & 2-cone projection in Fourier space!
    print("\n[5] V4-Fourier Mode Structure & Crossing-Cut Tradeoff (curvature.tex Theorem thm:crossing):")
    for lbl, pr in [("Planar empty C_6", p_profs[0][1]), ("Planar T6_exterior", next(p for n, p in p_profs if n == "T6_exterior")), ("Birkhoff ghost g_birk", prof_birk), ("T_6 ghost g_T6", prof_t6), ("Torus torusBirkhoffExt", prof_torus)]:
        T_hat = pr["T"].copy()
        for axis in range(6):
            T_hat = np.tensordot(H, T_hat, axes=([1], [axis]))
            T_hat = np.moveaxis(T_hat, 0, axis)
        # Count nonzero Fourier modes, min/max mode, and fraction of energy in odd-theta-parity modes!
        nz = int(np.sum(np.abs(T_hat) > 1e-8))
        # Energy in {0, 1}-only modes (fixed by theta=1? Wait: character of theta=1 is (-1)^{a_0}, orthogonal to theta=1 means a in {0, 2}!)
        # Actually V4 inner product <a, theta> mod 2 == 0 defines the 2-element subgroup theta^perp!
        # Let's measure the L2 energy fraction in modes where every coordinate lies in {0, 1} vs {0, 2} vs {0, 3} vs mixed!
        tot_e = float(np.sum(T_hat ** 2))
        e_0 = float(T_hat[0, 0, 0, 0, 0, 0] ** 2) / tot_e
        e_sub = []
        for sub_val in (1, 2, 3):
            mask = np.zeros((4,) * 6, dtype=bool)
            for idx in np.ndindex(*((4,) * 6)):
                if all(c in (0, sub_val) for c in idx) and any(c == sub_val for c in idx):
                    mask[idx] = True
            e_sub.append(float(np.sum(T_hat[mask] ** 2)) / tot_e)
        e_mixed = 1.0 - e_0 - sum(e_sub)
        print(f"    {lbl:24s}: nz_modes={nz:4d}/4096 | E(0)={e_0:.3f} | E(pure 1/2/3)={[round(x,3) for x in e_sub]} | E(mixed-V4)={e_mixed:.3f}")

    # 7. Check Pathwidth / Frontier Price Bound across all 633 RSST configs (SingleRuleK3.K3Prog)
    print("\n[6] Frontier-Width Spectral Price Bounds across all 633 RSST K3Prog Tensor Networks:")
    sys.path.insert(0, str(REPO / "referee_kit"))
    import generate_from_first_principles as gfp
    cfs, dprogs, _, _, _, cprogs = gfp.parse_unified_tangle_data(str(REPO / "FourColor" / "Tangles" / "FastTangleData633.lean"))
    max_front_d = defaultdict(int)
    max_front_all = 0
    front_hist = defaultdict(int)
    for cid in range(633):
        r = cfs[cid]["r"]
        fvars = set()
        mf = 0
        for op in dprogs[cid]:
            if op[0] in ("seed", "glue"):
                for z in op[1:]:
                    if z >= r:
                        fvars.add(z)
                if len(fvars) > mf:
                    mf = len(fvars)
            else:
                fvars.discard(op[1])
        front_hist[mf] += 1
        if mf > max_front_d[r]:
            max_front_d[r] = mf
        if mf > max_front_all:
            max_front_all = mf
    print(f"    Max interior frontier width across all 633 D-progs: {max_front_all} vertices (<= {2*max_front_all} bits = 4^{max_front_all} = {4**max_front_all} states!)")
    print(f"    Frontier width histogram (633 configs): {dict(sorted(front_hist.items()))}")
    print(f"    Max frontier width by ring size r: {dict(sorted(max_front_d.items()))}")
    print(f"\n=== Play 4a completed in {time.time() - t0:.2f}s ===")


if __name__ == "__main__":
    main()
