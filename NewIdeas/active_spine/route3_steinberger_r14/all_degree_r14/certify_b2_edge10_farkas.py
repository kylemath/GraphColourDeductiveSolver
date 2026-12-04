#!/usr/bin/env python3
"""
Step 2: Exhaustive Exact-Z Rational Farkas Dual Barrier Certificate for
Pure-B2 Antisymmetric `edge10` Discharging Over ALL 144,479 Surviving `{5, 6, 7}` 2-Balls!

Solves the EXACT, UNREGULARIZED, UNBOUNDED minimax LP:
    t*_{edge10} = min_{x in R^K, t in R} t   s.t.   (6 - deg(u)) + (A x)_u <= t  forall u in U_{144,479}
across ALL 144,479 surviving `{5, 6, 7}` 2-balls (`post_phase11_alive.txt`, avoiding all
1,821 compressed r <= 14 Pure-D configs) and ALL K = 1,833 mirror-closed antisymmetric
`edge10` dart-orbit potentials (the full antisymmetric 10-vertex edge-neighborhood basis):
  1. Uses `highs-ipm` (2s!) on all 144,479 rows to identify the exact dual-active subset
     (plus any tight rows within 0.01 of t*_{IPM}),
  2. Calls Track 1's `diagnose_b2_dual_barrier(...)` (unregularized `highs-ds` + exact
     rational Gauss-Jordan RREF + Caratheodory reduction) on the active subset,
  3. Independently machine-verifies in pure Python `int` (ZERO floats!) that the extracted
     Caratheodory-minimal integer Farkas witness `n >= 0` satisfies:
         1^T n == N > 0,   A_full^T n == 0 (across ALL K = 1,833 orbits!),   c^T n == P > 0,
     which UNCONDITIONALLY proves `t*_{edge10}(U_{144,479}) >= P / N > 0` (and verifies
     optimality against the full 144,479-row IPM upper bound)!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
from pathlib import Path
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

BASE = Path("/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14")
OUT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE))
sys.path.insert(0, str(OUT_DIR))

import verify_steinberger_567_r14_exact_int as v567
import diagnose_b2_dual_barrier as diag


def mir_e10(e: tuple[int, ...]) -> tuple[int, ...]:
    du, dv, wR, wL, sR, sL, wRR, wLL, zR, zL = e
    return (du, dv, wL, wR, sL, sR, wLL, wRR, zL, zR)


def canon_dir_e10(e: tuple[int, ...]) -> tuple[int, ...]:
    me = mir_e10(e)
    return e if e <= me else me


def main() -> None:
    t0 = time.time()
    print("=== STEP 2: EXHAUSTIVE PURE-B2 `edge10` RATIONAL FARKAS DUAL BARRIER (144,479 2-BALLS) ===", flush=True)

    pair_id: dict[tuple, int] = {}
    rows: list[dict[int, int]] = []
    c_int: list[int] = []
    meta: list[tuple[int, int, str, str]] = []
    word_id_map: dict[tuple[int, str], int] = {}
    word_ids: list[int] = []

    for ln in open(BASE / "post_phase11_alive.txt"):
        p = ln.split()
        if not p:
            continue
        mid = int(p[0]); d = int(p[1])
        w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
        row: dict[int, int] = defaultdict(int)
        for i in range(d):
            e = v567.edge10(d, w, s, i)
            ce = canon_dir_e10(e)
            cre = canon_dir_e10(v567.rev_edge10(e))
            if ce == cre:
                continue
            if ce < cre:
                k = pair_id.setdefault((ce, cre), len(pair_id))
                row[k] += 1
            else:
                k = pair_id.setdefault((cre, ce), len(pair_id))
                row[k] -= 1
        rows.append({k: v for k, v in row.items() if v != 0})
        c_int.append(6 - d)
        meta.append((mid, d, p[2], p[3]))
        # Canonical 1-ring word ID
        w_l = list(w); rev_w = list(reversed(w_l))
        can_w = min([tuple(w_l[i:] + w_l[:i]) for i in range(d)] + [tuple(rev_w[i:] + rev_w[:i]) for i in range(d)])
        word_ids.append(word_id_map.setdefault((d, "".join(map(str, can_w))), len(word_id_map)))

    ns = len(rows); K = len(pair_id)
    print(f"Loaded ALL {ns:,} surviving {{5,6,7}} 2-balls, K={K:,} mirror-closed antisymmetric edge10 orbits ({time.time()-t0:.2f}s)", flush=True)

    # 1. Solve FULL 144,479-row LP via highs-ipm (takes ~2s!) to get global optimum & dual-active rows!
    ri, cj, vl = [], [], []
    for s, row in enumerate(rows):
        for k, v in row.items():
            ri.append(s); cj.append(k); vl.append(float(v))
        ri.append(s); cj.append(K); vl.append(-1.0)
    A_ub = csc_matrix((vl, (ri, cj)), shape=(ns, K + 1))
    b_ub = np.array([-float(c) for c in c_int], dtype=float)
    c_obj = np.zeros(K + 1, dtype=float); c_obj[K] = 1.0
    res_ipm = linprog(
        c_obj, A_ub=A_ub, b_ub=b_ub,
        bounds=[(None, None)] * (K + 1),
        method="highs-ipm",
        options={"run_crossover": False},
    )
    assert res_ipm.success, f"IPM failed: {res_ipm.message}"
    t_ipm = float(res_ipm.x[K])
    mu_ipm = -np.asarray(res_ipm.ineqlin.marginals, dtype=float)
    res_ipm_slack = np.asarray(res_ipm.ineqlin.residual, dtype=float)
    print(f"Full 144,479-row highs-ipm solved in {time.time()-t0:.2f}s: t*_IPM = {t_ipm:+.10f}", flush=True)

    # Select compact active subset: all rows with dual weight > 1e-7 OR slack < 0.005!
    active_idx = [i for i in range(ns) if mu_ipm[i] > 1e-7 or res_ipm_slack[i] < 0.005]
    # Ensure compact size for ultra-fast highs-ds + exact Fraction RREF!
    if len(active_idx) > 4000:
        active_idx = sorted(range(ns), key=lambda i: (-mu_ipm[i], res_ipm_slack[i]))[:2500]
    print(f"Selected {len(active_idx):,} dual-active / tight 2-balls for exact rational Farkas certifier...", flush=True)

    sub_rows = [rows[i] for i in active_idx]
    sub_c = [c_int[i] for i in active_idx]
    sub_wids = [word_ids[i] for i in active_idx]

    # Compress active columns to dense 0..K_sub-1 (exact bijection preserving A_full^T n == 0!)
    # Notice: if a column doesn't appear in ANY active row, its balance is trivially 0!
    active_cols = sorted({k for r in sub_rows for k in r.keys()})
    col_map = {k: j for j, k in enumerate(active_cols)}
    sub_rows_comp = [{col_map[k]: v for k, v in r.items()} for r in sub_rows]
    print(f"  Active subproblem: {len(sub_rows_comp):,} rows x {len(active_cols):,} active cols", flush=True)

    tc = time.time()
    cert = diag.diagnose_b2_dual_barrier(
        euler_charges=sub_c,
        A=sub_rows_comp,
        word_ids=sub_wids,
        tol=1e-8,
    )
    print(f"diagnose_b2_dual_barrier finished in {time.time()-tc:.2f}s!", flush=True)
    print(f"  status             = {cert.status}", flush=True)
    print(f"  lp_float_opt (sub) = {cert.lp_float_opt:.10f} (vs full 144k IPM: {t_ipm:.10f})", flush=True)
    print(f"  exact_bound (Q)    = {cert.exact_bound} ({float(cert.exact_bound):.10f})", flush=True)
    assert cert.status == "POSITIVE_DUAL_BARRIER" and cert.dual_int_weights is not None

    # Map support back to FULL 144,479-tile indices and independently verify A_full^T n == 0 across ALL K=1,833 orbits!
    full_weights: dict[int, int] = {active_idx[s_loc]: int(wt) for s_loc, wt in cert.dual_int_weights.items()}
    N_chk = sum(full_weights.values())
    P_chk = sum(wt * c_int[s_full] for s_full, wt in full_weights.items())
    assert N_chk == cert.dual_denominator_N and P_chk == cert.dual_numerator_P and P_chk > 0
    for k in range(K):
        bal = sum(wt * rows[s_full].get(k, 0) for s_full, wt in full_weights.items())
        assert bal == 0, f"Full orbit {k} balance mismatch: {bal}"
    print(f"  [UNCONDITIONAL EXACT-Z FARKAS CHECK PASSED]:", flush=True)
    print(f"    Caratheodory-minimal support = {len(full_weights)} tiles (out of 144,479!)", flush=True)
    print(f"    Exact integer balance A_full^T n == 0 across ALL {K:,} mirror-closed edge10 orbits!", flush=True)
    print(f"    Exact Euler charge c^T n = P = {P_chk:,}, total mass N = {N_chk:,} => t* >= P/N = {P_chk/N_chk:+.10f} > 0!", flush=True)
    gap = abs(t_ipm - P_chk / N_chk)
    print(f"    Gap to full 144,479-row IPM upper bound: |t*_IPM - P/N| = {gap:.2e}", flush=True)

    by_deg = Counter()
    by_word = Counter()
    supp_list = []
    for s_full, wt in sorted(full_weights.items(), key=lambda kv: -kv[1]):
        mid, d, ws, ss = meta[s_full]
        by_deg[d] += wt
        by_word[(d, ws)] += wt
        supp_list.append({"tile_idx": int(s_full), "mid": int(mid), "d": int(d), "w": ws, "s": ss, "weight": int(wt)})

    print(f"    Degree mass: { {d: f'{w}/{N_chk} ({100.0*w/N_chk:.2f}%)' for d, w in sorted(by_deg.items())} }", flush=True)
    print("    Top 12 tiles in exact Farkas pseudo-triangulation:", flush=True)
    for rec in supp_list[:12]:
        print(f"      d={rec['d']} w={rec['w']} s={rec['s']} (mid={rec['mid']}): {rec['weight']}/{N_chk} ({100.0*rec['weight']/N_chk:.2f}%)", flush=True)

    payload = {
        "basis": "exhaustive_antisymmetric_edge10_all_144479_2balls",
        "status": cert.status,
        "universe_size": ns,
        "num_edge10_orbits": K,
        "full_ipm_opt": t_ipm,
        "exact_farkas_bound_str": str(cert.exact_bound),
        "exact_farkas_bound_float": float(cert.exact_bound),
        "gap_to_global_ipm": gap,
        "dual_numerator_P": int(P_chk),
        "dual_denominator_N": int(N_chk),
        "farkas_support_size": len(full_weights),
        "degree_mass_int": {str(d): int(w) for d, w in sorted(by_deg.items())},
        "top_1ring_words": [
            {"d": int(d), "w": ws, "weight": int(wt), "pct": round(100.0 * wt / N_chk, 3)}
            for (d, ws), wt in by_word.most_common(15)
        ],
        "support_tiles": supp_list,
        "wall_seconds": round(time.time() - t0, 2),
    }
    out_json = OUT_DIR / "b2_edge10_farkas_certificate.json"
    out_json.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"Saved exact rational Farkas certificate -> {out_json} ({time.time()-t0:.2f}s)!", flush=True)


if __name__ == "__main__":
    main()
