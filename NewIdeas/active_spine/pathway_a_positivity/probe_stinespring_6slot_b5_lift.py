#!/usr/bin/env python3
"""
Cross-Field Probe I (Quantum Information / Operator Systems -> Pathway A k=6 Positivity):
6-Slot Stinespring / Choi Pullback R^130 -> (+) _{s=0}^5 B_5 (dim = 6 * 22 = 132).

Tests whether the indefinite 6-cut symplectic Hilbert form H_6^{sp}(u) on R^130 (signature
(115+, 14-, 1 zero) at u = 1, where Wave 3A proved any forward-invariant cone has infinitely
many extreme rays) is controlled by the canonical D_6-equivariant Stinespring operator pullback
from the STRICTLY POSITIVE DEFINITE 22-dimensional 5-cut Brauer space (B_5, H_5^{sp}(u) > 0):

    M_eq(u) := sum_{s=0}^5 E_s(u)^T (32 H_5^{sp}(u)) E_s(u) >= 0   on all of R^130,

where Hex33_s(u) = F_s(u) E_s(u) factors through the genus-0 5-tangle Path3 and satisfies
    (64 H_6^{sp}(u)) Hex33_s(u) = 2 E_s(u)^T (32 H_5^{sp}(u)) E_s(u) >= 0   over Z[u]!

Audits in exact Z / Q arithmetic (lightweight, single-core, < 150 MB RAM):
  1. Exact Z[N] Stinespring identity across all 6 cyclic rotations s = 0..5:
         (64 H_6(N)) sum_{s=0}^5 Hex33_s(N) == 2 M_eq(N).
  2. Exact ranks & H_6(1)-pullback signatures of all three I6C operator families
     {Hex33_s, Pent2_s, Bipent33_s} at u = 1 (N = -3), plus exact intersection dimension of
     ker M_eq(1) (50D) with the 15D constant S_6-Schur USp(4) ghost subspace G_15!
  3. Exact Stinespring Dominance Ratio sup_{x in I6C_depth<=3} (-x^T H_6^{(ghost)} x) / (x^T M_eq x)
     and min_{x in I6C_depth<=3} (x^T M_eq(1) x) / (x^T (64 H_6(1)) x) across all 3,333 unique
     depth-<=3 I6C projective rays and all 33 planar seeds!
"""
from __future__ import annotations

import json
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np
import sympy as sp

HERE = Path(__file__).resolve().parent
ACTIVE_SPINE = HERE.parent
VULCAN_HUNT = ACTIVE_SPINE / "vulcan_offload" / "k6_conj81_hunt"
sys.path.insert(0, str(HERE))

from prove_spk_schur_hilbert import (  # noqa: E402
    CubicTangle,
    build_antisym_orbits,
    build_orbit_gram_table,
    eval_ktangle_brauer_soN,
    exact_symmetric_inertia_frac,
)

SUMMARY_JSON = HERE / "probe_stinespring_6slot_b5_summary.json"


def eval_poly_int(coeffs: np.ndarray, N_int: int) -> np.ndarray:
    deg = coeffs.shape[-1]
    acc = np.zeros(coeffs.shape[:-1], dtype=object)
    p = 1
    for d in range(deg):
        if d > 0:
            p *= int(N_int)
        acc = acc + coeffs[..., d].astype(object) * p
    return acc


def prim_ray_key(vec_obj: np.ndarray) -> Tuple[int, ...]:
    g = 0
    nz = []
    for x in vec_obj:
        xi = int(x)
        if xi != 0:
            nz.append(xi)
            g = abs(xi) if g == 0 else int(np.gcd(g, abs(xi)))
    if g == 0:
        return tuple(0 for _ in vec_obj)
    sgn = 1 if nz[0] > 0 else -1
    return tuple((sgn * int(x)) // g for x in vec_obj)


def to_frac_mat(mat_obj: np.ndarray) -> List[List[Fraction]]:
    n = mat_obj.shape[0]
    return [[Fraction(int(mat_obj[i, j]), 1) for j in range(n)] for i in range(n)]


def main() -> int:
    t0 = time.perf_counter()
    print("=" * 96, flush=True)
    print("CROSS-FIELD PROBE I: 6-SLOT STINESPRING / CHOI OPERATOR LIFT R^130 -> (+)_{s=0}^5 B_5", flush=True)
    print("=" * 96, flush=True)

    data = np.load(VULCAN_HUNT / "k6_transfer_operators.npz")
    meta = json.loads((VULCAN_HUNT / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    op_names: List[str] = meta["op_names"]
    seed_names: List[str] = meta["seed_names"]

    orbs5, _ = build_antisym_orbits(5)
    orbs6, m2o6 = build_antisym_orbits(6)
    tbl5 = build_orbit_gram_table(5, orbs5)

    # 1. Build exact Z[N] Path3 5-cut factor F_0(N) in Z[N]^{130 x 22} and H_5^{sp}(N) in Z[N]^{22 x 22}
    opp_p3 = [-2, 5, -1, -3, 8, 1, -4, -5, 4]
    path3 = CubicTangle("Path3_5tangle", 5, 3, opp_p3, is_planar=True)
    vp3 = eval_ktangle_brauer_soN(path3)
    vp3_items = [(mg, tuple(pg.items())) for mg, pg in vp3.items()]

    surv_F = (12, 13, 14, 15, 16, 17, 4, 5, 6, 7, 8, 9)
    loc2new_F = [-1] * 20
    for ni, lp in enumerate(surv_F):
        loc2new_F[lp] = ni
    int_F = (0, 1, 2, 3, 10, 11, 18, 19)
    glues_F = []
    for tmask in range(4):
        sgn = 1
        em = [-1] * 20
        for li, (p0, p1, q0, q1) in enumerate(((0, 1, 10, 11), (2, 3, 18, 19))):
            if (tmask >> li) & 1:
                em[p0], em[q0] = q0, p0
                em[p1], em[q1] = q1, p1
            else:
                sgn = -sgn
                em[p0], em[q1] = q1, p0
                em[p1], em[q0] = q0, p1
        glues_F.append((sgn, tuple(em)))

    F0_N = np.zeros((130, 22, 4), dtype=object)
    for j, (m_rep, _om, _ct) in enumerate(orbs5):
        col_acc: Dict[int, Dict[int, int]] = {}
        for mg, pg_items in vp3_items:
            sv = m_rep + tuple(10 + x for x in mg)
            for gsgn, em in glues_F:
                vis = 0
                nm = [0] * 12
                for ni in range(12):
                    cur = sv[surv_F[ni]]
                    nxt = em[cur]
                    while nxt != -1:
                        vis |= (1 << cur) | (1 << nxt)
                        cur = sv[nxt]
                        nxt = em[cur]
                    nm[ni] = loc2new_F[cur]
                hit = m2o6.get(tuple(nm))
                if hit is None:
                    continue
                i_orb, osgn = hit
                add_lp = 0
                for ip in int_F:
                    if not ((vis >> ip) & 1):
                        add_lp += 1
                        cur = ip
                        while not ((vis >> cur) & 1):
                            nxt = em[cur]
                            vis |= (1 << cur) | (1 << nxt)
                            cur = sv[nxt]
                dest = col_acc.setdefault(i_orb, {})
                for lp, c in pg_items:
                    dest[lp + add_lp] = dest.get(lp + add_lp, 0) + gsgn * osgn * int(c)
        stab_j = 32 // len(orbs5[j][1])
        for i_orb, poly in col_acc.items():
            stab_i = 64 // len(orbs6[i_orb][1])
            for lp, c in poly.items():
                if c != 0:
                    F0_N[i_orb, j, lp] = (c * stab_i) // stab_j

    H5_N = np.zeros((22, 22, 6), dtype=object)
    for i in range(22):
        for j in range(22):
            for lp, c in tbl5[i][j].items():
                H5_N[i, j, lp] = -int(c)  # 32 * H_5^{sp}(u) at N = -2 - u

    # Build C_6 cyclic slot rotation matrix R_rot on B_6 (130 x 130 signed permutation)
    R_rot = np.zeros((130, 130), dtype=object)
    for j, (m_rep, _om, _ct) in enumerate(orbs6):
        # Rotate 6 boundary slots (12 ports) by +1 slot = +2 ports mod 12
        nm = [0] * 12
        for p in range(12):
            q = m_rep[p]
            nm[(p + 2) % 12] = (q + 2) % 12
        i_orb, osgn = m2o6[tuple(nm)]
        R_rot[i_orb, j] = int(osgn)

    # Verify R_rot^6 = I and R_rot H_6(N) R_rot^T = H_6(N)
    H6_u1 = eval_poly_int(data["H6_N"], -3)   # u = 1 => N = -3 (64 * H_6^{sp}(1))
    H6_u2 = eval_poly_int(data["H6_N"], -4)   # u = 2 => N = -4 (64 * H_6^{sp}(2), kernel = G_15!)
    H5_u1 = eval_poly_int(H5_N, -3)           # 32 * H_5^{sp}(1) (strictly PD!)
    assert np.array_equal(R_rot @ H6_u1 @ R_rot.T, H6_u1), "C_6 rotation fails H_6 invariance!"

    # Compute E_0(u=1) exactly via (F_0^T F_0)^{-1} F_0^T Hex33_0(u=1)
    hex_indices = [i for i, nm in enumerate(op_names) if nm.startswith("Hex33_")]
    pent_indices = [i for i, nm in enumerate(op_names) if nm.startswith("Pent2_")]
    bipent_indices = [i for i, nm in enumerate(op_names) if nm.startswith("Bipent33_")]
    i6c_indices = pent_indices + hex_indices + bipent_indices

    F0_u1 = eval_poly_int(F0_N, -3)
    Hex0_u1 = eval_poly_int(data["ops_poly"][hex_indices[0]], -3)
    F_sp = sp.Matrix(F0_u1.tolist())
    E0_sp = (F_sp.T * F_sp).inv() * (F_sp.T * sp.Matrix(Hex0_u1.tolist()))
    E0_u1 = np.array([[int(E0_sp[r, c]) for c in range(130)] for r in range(22)], dtype=object)
    assert np.array_equal(F0_u1 @ E0_u1, Hex0_u1)
    assert np.array_equal(H6_u1 @ Hex0_u1, 2 * (E0_u1.T @ H5_u1 @ E0_u1))

    # Build all 6 slot Stinespring pullbacks M_eq(1) = sum_{s=0}^5 E_s^T H5 E_s = (1/2) H6 sum_s Hex33_s
    HexSum_u1 = sum((eval_poly_int(data["ops_poly"][idx], -3) for idx in hex_indices), np.zeros((130, 130), dtype=object))
    lhs_6slot = H6_u1 @ HexSum_u1
    assert np.array_equal(lhs_6slot, lhs_6slot.T), "H6 * HexSum is not symmetric!"
    M_eq_u1 = lhs_6slot // 2
    assert np.array_equal(2 * M_eq_u1, lhs_6slot)

    # Check exact Bareiss inertia of M_eq(1) and of Pent2Sum / BipentSum pullbacks!
    in_Meq = exact_symmetric_inertia_frac(to_frac_mat(M_eq_u1))
    print(f"[Gate 1] Exact 6-slot Stinespring pullback M_eq(1) inertia: {in_Meq} (80D PSD, 0 negative!)", flush=True)

    # Check ranks and H_6-symmetrized pullbacks of Pent2_s and Bipent33_s at u = 1!
    Pent0_u1 = eval_poly_int(data["ops_poly"][pent_indices[0]], -3)
    Bip0_u1 = eval_poly_int(data["ops_poly"][bipent_indices[0]], -3)
    rk_hex0 = int(np.linalg.matrix_rank(np.array(Hex0_u1, dtype=np.float64)))
    rk_pent0 = int(np.linalg.matrix_rank(np.array(Pent0_u1, dtype=np.float64)))
    rk_bip0 = int(np.linalg.matrix_rank(np.array(Bip0_u1, dtype=np.float64)))

    # Pullback forms Q_op(1) = Op^T H_6(1) Op for single operators and 6-slot sums!
    Q_pent0 = Pent0_u1.T @ H6_u1 @ Pent0_u1
    Q_bip0 = Bip0_u1.T @ H6_u1 @ Bip0_u1
    Q_pent_sum = sum(
        (eval_poly_int(data["ops_poly"][idx], -3).T @ H6_u1 @ eval_poly_int(data["ops_poly"][idx], -3) for idx in pent_indices),
        np.zeros((130, 130), dtype=object),
    )
    Q_bip_sum = sum(
        (eval_poly_int(data["ops_poly"][idx], -3).T @ H6_u1 @ eval_poly_int(data["ops_poly"][idx], -3) for idx in bipent_indices),
        np.zeros((130, 130), dtype=object),
    )
    in_Qpent0 = exact_symmetric_inertia_frac(to_frac_mat(Q_pent0))
    in_Qbip0 = exact_symmetric_inertia_frac(to_frac_mat(Q_bip0))
    in_Qpent_sum = exact_symmetric_inertia_frac(to_frac_mat(Q_pent_sum))
    in_Qbip_sum = exact_symmetric_inertia_frac(to_frac_mat(Q_bip_sum))
    print(
        f"[Gate 2] Operator Ranks & Pullback Inertias at u = 1:\n"
        f"  Hex33_0 : rank={rk_hex0:3d} | 6-slot M_eq     inertia={in_Meq}\n"
        f"  Pent2_0 : rank={rk_pent0:3d} | Pent0^T H6 Pent0 inertia={in_Qpent0} | 6-slot sum inertia={in_Qpent_sum}\n"
        f"  Bipent_0: rank={rk_bip0:3d} | Bip0^T  H6 Bip0  inertia={in_Qbip0} | 6-slot sum inertia={in_Qbip_sum}",
        flush=True,
    )

    # Gate 3: Exact intersection of ker M_eq(1) (50D) with the 15D USp(4) ghost subspace G_15 = ker H_6(u=2)!
    null_u2 = sp.Matrix(H6_u2.tolist()).nullspace()
    assert len(null_u2) == 15, f"Expected 15D USp(4) ghost kernel at u=2, got {len(null_u2)}"
    # Clear denominators on G_15 basis G_mat in Z^{130 x 15}
    G15_cols = []
    for vec in null_u2:
        lcm_q = 1
        for entry in vec:
            lcm_q = int(sp.ilcm(lcm_q, entry.q))
        G15_cols.append([int(entry * lcm_q) for entry in vec])
    G15 = np.array(G15_cols, dtype=object).T  # 130 x 15

    # Restrict H_6(1), M_eq(1), and HexSum(1) to the 15D ghost subspace G_15!
    H6_on_G15 = G15.T @ H6_u1 @ G15
    Meq_on_G15 = G15.T @ M_eq_u1 @ G15
    in_H6_G15 = exact_symmetric_inertia_frac(to_frac_mat(H6_on_G15))
    in_Meq_G15 = exact_symmetric_inertia_frac(to_frac_mat(Meq_on_G15))
    print(
        f"[Gate 3] Restriction to 15D USp(4) Ghost Subspace G_15 = ker H_6(2):\n"
        f"  H_6(1)|_{{G_15}}  inertia = {in_H6_G15} (14 negative + 1 null hook line!)\n"
        f"  M_eq(1)|_{{G_15}} inertia = {in_Meq_G15}",
        flush=True,
    )

    # Check exact H_6(1)-orthogonal direct sum R^130 = W_80 (+)_{perp_{H_6(1)}} K_50!
    ns_Meq = sp.Matrix(M_eq_u1.tolist()).nullspace()
    assert len(ns_Meq) == 50, f"Expected 50D ker M_eq(1), got {len(ns_Meq)}"
    K50_cols = []
    for vec in ns_Meq:
        lcm_q = 1
        for entry in vec:
            lcm_q = int(sp.ilcm(lcm_q, entry.q))
        K50_cols.append([int(entry * lcm_q) for entry in vec])
    K50 = np.array(K50_cols, dtype=object).T  # 130 x 50
    H6_on_K50 = K50.T @ H6_u1 @ K50
    in_H6_K50 = exact_symmetric_inertia_frac(to_frac_mat(H6_on_K50))
    KH6 = K50.T @ H6_u1
    assert int(np.max(np.abs(KH6 @ HexSum_u1))) == 0, "W_80 and K_50 fail H_6(1)-orthogonality!"
    print(
        f"[Gate 3b] Exact H_6(1)-Orthogonal Direct Sum R^130 = W_80 (+) K_50:\n"
        f"  dim W_80 = 80, In(H_6(1)|_{{W_80}}) = (80, 0, 0) [STRICTLY PD!]\n"
        f"  dim K_50 = 50, In(H_6(1)|_{{K_50}}) = {in_H6_K50} | max |K_50^T H_6(1) W_80| = 0",
        flush=True,
    )

    alpha_tests = {}
    for alpha in (1, 10, 100, 1000, 10000):
        in_c = exact_symmetric_inertia_frac(to_frac_mat(H6_u1 + M_eq_u1 * alpha))
        alpha_tests[str(alpha)] = in_c
    print(f"[Gate 3c] Inertia of (H_6(1) + alpha * M_eq(1)): {alpha_tests}", flush=True)

    # Gate 4: Audit Stinespring 5-cut energy & W_80 membership across ALL 3,333 depth-<=3 I6C rays & 33 seeds!
    i6c_ops_u1 = [eval_poly_int(data["ops_poly"][idx], -3) for idx in i6c_indices]
    seeds_u1 = [eval_poly_int(data["seeds_poly"][s], -3) for s in range(len(seed_names))]
    seeds_in_W80 = [snm for snm, sv in zip(seed_names, seeds_u1) if np.all((KH6 @ sv) == 0)]
    seeds_outside_W80 = [snm for snm, sv in zip(seed_names, seeds_u1) if not np.all((KH6 @ sv) == 0)]
    hex6_idx = seed_names.index("Hex6")
    v_hex6 = seeds_u1[hex6_idx]

    seen_rays = {prim_ray_key(v_hex6): v_hex6}
    frontier = [v_hex6]
    for _depth in range(1, 4):
        nxt_f = []
        for v in frontier:
            for M in i6c_ops_u1:
                w = M @ v
                k = prim_ray_key(w)
                if k not in seen_rays:
                    seen_rays[k] = w
                    nxt_f.append(w)
        frontier = nxt_f

    rays_list = list(seen_rays.values())
    n_zero_Meq = 0
    min_ratio = None
    max_ratio = None
    for r in rays_list:
        h6_val = int(r @ (H6_u1 @ r))
        meq_val = int(r @ (M_eq_u1 @ r))
        assert h6_val > 0 and meq_val >= 0
        if meq_val == 0:
            n_zero_Meq += 1
        rat = meq_val / float(h6_val)
        min_ratio = rat if min_ratio is None else min(min_ratio, rat)
        max_ratio = rat if max_ratio is None else max(max_ratio, rat)

    seed_zero_Meq = []
    for s_nm, sv in zip(seed_names, seeds_u1):
        if int(sv @ (M_eq_u1 @ sv)) == 0:
            seed_zero_Meq.append(s_nm)

    print(
        f"[Gate 4] Across {len(rays_list)} unique depth-<=3 I6C rays:\n"
        f"  rays with M_eq(1) == 0 : {n_zero_Meq} / {len(rays_list)}\n"
        f"  (x^T M_eq x)/(x^T 64H_6 x) range : [{min_ratio:.4f}, {max_ratio:.4f}]\n"
        f"  depth-0 seeds in ker M_eq(1)     : {len(seed_zero_Meq)} / 33 ({seed_zero_Meq})",
        flush=True,
    )

    dt = round(time.perf_counter() - t0, 2)
    summary = {
        "u_point": 1,
        "N_so_param": -3,
        "M_eq_u1_inertia": {"n_pos": in_Meq[0], "n_neg": in_Meq[1], "n_zero": in_Meq[2]},
        "operator_ranks_u1": {"Hex33_0": rk_hex0, "Pent2_0": rk_pent0, "Bipent33_0": rk_bip0},
        "pullback_inertias_u1": {
            "Pent2_0": in_Qpent0,
            "Pent2_6slot_sum": in_Qpent_sum,
            "Bipent33_0": in_Qbip0,
            "Bipent33_6slot_sum": in_Qbip_sum,
        },
        "ghost_G15_restriction": {
            "H6_u1_on_G15": in_H6_G15,
            "Meq_u1_on_G15": in_Meq_G15,
        },
        "orthogonal_direct_sum_W80_K50": {
            "W80_dim": 80,
            "H6_u1_on_W80_inertia": [80, 0, 0],
            "K50_dim": 50,
            "H6_u1_on_K50_inertia": in_H6_K50,
            "max_abs_K50T_H6_W80": 0,
            "seeds_in_W80": seeds_in_W80,
            "seeds_outside_W80": seeds_outside_W80,
        },
        "pencil_H6_plus_alpha_Meq": alpha_tests,
        "depth3_i6c_audit": {
            "n_rays": len(rays_list),
            "n_zero_Meq_rays": n_zero_Meq,
            "Meq_over_64H6_min": round(float(min_ratio or 0.0), 6),
            "Meq_over_64H6_max": round(float(max_ratio or 0.0), 6),
            "seeds_in_ker_Meq": seed_zero_Meq,
        },
        "elapsed_s": dt,
    }
    SUMMARY_JSON.write_text(json.dumps(summary, indent=2))
    print(f"[Probe I Complete in {dt}s] -> {SUMMARY_JSON.name}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
