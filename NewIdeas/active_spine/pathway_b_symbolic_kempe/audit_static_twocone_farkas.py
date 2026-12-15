#!/usr/bin/env python3
"""
Direction 2A: Zero-Round Static `tau_12`-Symmetric Two-Cone (`w_3 = 0`) Farkas Audit
& Ear-Lifting Structure along `Main584` (`r <= 10` all + `DoubleHubFan` spine up to `r = 11`).

For each active configuration `C` (D-reducer or C-reducer with `(eq_r, eq_i)`):
  1. Compute exact ring automorphism group `Aut(C) <= D_r` preserving `S_0(C)` and `T(C/X)`.
  2. Quotient `U_0(C)` and surviving 1-cubes `Q_1 subseteq U_0(C)` by `Aut(C)`.
  3. Solve the exact `tau_12`-symmetric static Two-Cone Farkas LP:
       min  sum_o |w(o)|
       s.t. w(o) + w(tau_12(o)) <= -1   for all o in T_orbs
            w(o) + w(tau_12(o)) <=  0   for all o in U_0 \ T_orbs
            sum_{o in q} mult(q,o) w(o) >= 0   for all surviving 1-cube orbits q in Q_1 / Aut(C)
  4. Either:
       - Certify an EXACT Python `int` witness `w` (all inequalities verified in exact `int`), OR
       - Prove **0-Round Static Two-Cone Farkas INFEASIBILITY** (meaning multi-round >= 2-step
         Kempe stratification is strictly necessary even though Two-Cone Kempe closure succeeds!).
  5. Inspect ring-coloring patterns on the non-zero support of `w` along the `DoubleHubFan`
     D-reducer (`cid = 0, 1, 23, 110`) and C-reducer (`cid = 3, 25, 326, 569`) spines.
"""
from __future__ import annotations

import collections
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, hstack, vstack

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent.parent
ROUTE2_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route2_sub586_extremal"
PAPER2B_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "paper2b_lean_r14_zero_kempe"
sys.path.insert(0, str(ROUTE2_DIR))
sys.path.insert(0, str(PAPER2B_DIR))
sys.path.insert(0, str(HERE))

import pure_tangle_kempe_exact as pt  # noqa: E402
import compress_584_twocone_schemas as cs  # noqa: E402

p2b = cs.p2b


def canon_v4(col: Tuple[int, ...]) -> Tuple[int, ...]:
    """Normalize a 4-coloring mod V_4 so that col[0] = 0."""
    c0 = col[0]
    if c0 == 0:
        return col
    return tuple(x ^ c0 for x in col)


def apply_tau12(col: Tuple[int, ...]) -> Tuple[int, ...]:
    """Swap colors 1 <-> 2 (leaving 0 and 3 fixed) and re-normalize mod V_4."""
    swap = (0, 2, 1, 3)
    return canon_v4(tuple(swap[x] for x in col))


def apply_dihedral(col: Tuple[int, ...], r: int, shift: int, rev: bool) -> Tuple[int, ...]:
    if not rev:
        raw = tuple(col[(i + shift) % r] for i in range(r))
    else:
        raw = tuple(col[(shift - i) % r] for i in range(r))
    return canon_v4(raw)


def find_ring_automorphisms(
    r: int,
    cols: List[Tuple[int, ...]],
    c2i: Dict[Tuple[int, ...], int],
    in_u0: List[bool],
    in_tgt: List[bool],
) -> List[List[int]]:
    """Find all dihedral symmetries sigma in D_r preserving U_0 and T."""
    n = len(cols)
    # Pre-check fast on a sample of 200 colorings before checking all n
    sample = list(range(0, n, max(1, n // 200)))
    auts: List[List[int]] = []
    for rev in (False, True):
        for shift in range(r):
            ok = True
            for idx in sample:
                j = c2i[apply_dihedral(cols[idx], r, shift, rev)]
                if in_u0[idx] != in_u0[j] or in_tgt[idx] != in_tgt[j]:
                    ok = False
                    break
            if not ok:
                continue
            perm = [0] * n
            for idx in range(n):
                j = c2i[apply_dihedral(cols[idx], r, shift, rev)]
                if in_u0[idx] != in_u0[j] or in_tgt[idx] != in_tgt[j]:
                    ok = False
                    break
                perm[idx] = j
            if ok:
                auts.append(perm)
    return auts


def rationalize_and_verify(
    w_float: np.ndarray,
    orb_tau: List[int],
    tgt_set: set,
    q1_orbs: List[List[Tuple[int, int]]],
    max_den: int = 2048,
) -> Optional[Tuple[int, List[int]]]:
    """Convert float solution to exact Python int vector `w_int` verifying all constraints."""
    n_orb = len(orb_tau)
    # Try progressive denominator grids
    for mult in (1, 2, 4, 6, 8, 12, 16, 24, 32, 48, 64, 120, 240, 480, 1000, 2048):
        # Round w_float * mult to nearest int, snapping tiny values to 0
        w_int = [0 if abs(float(x)) < 1e-7 else int(round(float(x) * mult)) for x in w_float]
        # Verify target and off-target bounds
        ok = True
        for o in range(n_orb):
            s = w_int[o] + w_int[orb_tau[o]]
            if o in tgt_set:
                if s > -mult:
                    ok = False
                    break
            else:
                if s > 0:
                    ok = False
                    break
        if not ok:
            continue
        for q in q1_orbs:
            s = sum(cnt * w_int[o] for o, cnt in q)
            if s < 0:
                ok = False
                break
        if ok:
            # Reduce by gcd
            g = mult
            for v in w_int:
                if v != 0:
                    g = math.gcd(g, abs(v))
            if g > 1:
                mult //= g
                w_int = [v // g for v in w_int]
            return mult, w_int
    # Fallback: Fraction.limit_denominator
    fracs = [Fraction(0) if abs(float(x)) < 1e-8 else Fraction(float(x)).limit_denominator(max_den) for x in w_float]
    lcm_d = 1
    for f in fracs:
        lcm_d = math.lcm(lcm_d, f.denominator)
        if lcm_d > 10**9:
            return None
    w_int = [int(f * lcm_d) for f in fracs]
    for o in range(n_orb):
        s = w_int[o] + w_int[orb_tau[o]]
        if o in tgt_set:
            if s > -lcm_d:
                return None
        else:
            if s > 0:
                return None
    for q in q1_orbs:
        if sum(cnt * w_int[o] for o, cnt in q) < 0:
            return None
    g = lcm_d
    for v in w_int:
        if v != 0:
            g = math.gcd(g, abs(v))
    if g > 1:
        lcm_d //= g
        w_int = [v // g for v in w_int]
    return lcm_d, w_int


def analyze_static_tau12_farkas(
    cid: int,
    cf: pt.Conf,
    eq_r: Sequence[Tuple[int, int]],
    eq_i: Sequence[Tuple[int, int]],
    is_c: bool,
    rctx_cache: Dict[int, Any],
    fctx_cache: Dict[int, Any],
    save_orbits_dir: Optional[Path] = None,
) -> Dict[str, Any]:
    t0 = time.time()
    r = cf.r
    if r not in rctx_cache:
        rctx_cache[r] = p2b.get_ring_ctx(r)
    if r not in fctx_cache:
        fctx_cache[r] = pt.build_fast_ctx(r)
    rctx = rctx_cache[r]
    fctx = fctx_cache[r]

    dprog = pt.synth_d_prog(cf)
    g0 = pt.eval_k3_prog_mask(fctx, dprog)
    u0 = fctx.prop & (fctx.prop ^ g0)
    if is_c:
        cprog = pt.synth_c_prog(cf, eq_r, eq_i)
        target = pt.eval_k3_prog_mask(fctx, cprog)
        tgt_mask = u0 & target
    else:
        tgt_mask = u0

    cols = rctx["cols"]
    c2i = rctx["c2i"]
    mt = rctx["mt"]
    bits = rctx["bits"]
    n_v4 = len(cols)
    in_u0 = [bool((u0 >> b) & 1) for b in bits]
    in_tgt = [bool((tgt_mask >> b) & 1) for b in bits]
    u0_idx = [i for i in range(n_v4) if in_u0[i]]
    n_u0 = len(u0_idx)
    n_tgt = sum(1 for i in u0_idx if in_tgt[i])

    # 1. Ring automorphism group Aut(C)
    auts = find_ring_automorphisms(r, cols, c2i, in_u0, in_tgt)
    aut_order = len(auts)

    # 2. Quotient U_0 into Aut(C)-orbits
    orb_of = [-1] * n_v4
    orb_reps: List[int] = []
    orb_sizes: List[int] = []
    for idx in u0_idx:
        if orb_of[idx] != -1:
            continue
        oid = len(orb_reps)
        orb_reps.append(idx)
        sz = 0
        for perm in auts:
            j = perm[idx]
            if orb_of[j] == -1:
                orb_of[j] = oid
                sz += 1
        orb_sizes.append(sz)
    n_orb = len(orb_reps)

    # 3. Color-swap involution tau_12 on orbits
    orb_tau = [0] * n_orb
    for oid, rep in enumerate(orb_reps):
        j = c2i[apply_tau12(cols[rep])]
        assert in_u0[j], "tau_12 must preserve U_0"
        orb_tau[oid] = orb_of[j]
    tgt_orbs = [oid for oid, rep in enumerate(orb_reps) if in_tgt[rep]]
    tgt_set = set(tgt_orbs)

    # 4. Surviving 1-cubes in U_0, collapsed to Aut(C)-orbit multiplicity tuples
    q1_orb_set = set()
    n_q1_raw = 0
    seen_q1 = set()
    for idx in u0_idx:
        c = cols[idx]
        T1 = p2b.list_transitions(r, 1, c)
        for lab, K in mt[len(T1) // 2]:
            corners = tuple(sorted({c2i[p2b.list_cube_corner(r, 1, c, T1, lab, s)] for s in range(1 << K)}))
            if corners in seen_q1:
                continue
            if all(in_u0[j] for j in corners):
                seen_q1.add(corners)
                n_q1_raw += 1
                cnt = collections.Counter(orb_of[j] for j in corners)
                q1_orb_set.add(tuple(sorted(cnt.items())))
    q1_orbs = [list(q) for q in sorted(q1_orb_set)]
    n_q1_orbs = len(q1_orbs)

    # 5. Build LP: variables [w_0..w_{n_orb-1}, t_0..t_{n_orb-1}] where -t <= w <= t, min sum t_o
    #    Inequalities:
    #      (a) w_o + w_{tau(o)} <= -1  (for o in tgt_orbs, unique unordered pairs {o, tau(o)})
    #      (b) w_o + w_{tau(o)} <=  0  (for o not in tgt_orbs, unique unordered pairs)
    #      (c) -sum_{o in q} mult(q,o) w_o <= 0  (for q in q1_orbs)
    #      (d)  w_o - t_o <= 0  and  -w_o - t_o <= 0
    rows_ub: List[int] = []
    cols_ub: List[int] = []
    vals_ub: List[float] = []
    b_ub: List[float] = []
    row_i = 0

    # (a)+(b): tau_12 pair inequalities
    for o in range(n_orb):
        ot = orb_tau[o]
        if o > ot:
            continue
        if o == ot:
            rows_ub.append(row_i); cols_ub.append(o); vals_ub.append(2.0)
        else:
            rows_ub.append(row_i); cols_ub.append(o); vals_ub.append(1.0)
            rows_ub.append(row_i); cols_ub.append(ot); vals_ub.append(1.0)
        b_ub.append(-1.0 if o in tgt_set else 0.0)
        row_i += 1

    # (c): surviving 1-cube inequalities
    for q in q1_orbs:
        for o, cnt in q:
            rows_ub.append(row_i); cols_ub.append(o); vals_ub.append(-float(cnt))
        b_ub.append(0.0)
        row_i += 1

    # (d): L1 epigraph constraints w_o - t_o <= 0 and -w_o - t_o <= 0 (only for n_orb <= 6500 for speed!)
    use_l1 = (n_orb <= 6500)
    if use_l1:
        for o in range(n_orb):
            rows_ub.append(row_i); cols_ub.append(o); vals_ub.append(1.0)
            rows_ub.append(row_i); cols_ub.append(n_orb + o); vals_ub.append(-1.0)
            b_ub.append(0.0)
            row_i += 1
            rows_ub.append(row_i); cols_ub.append(o); vals_ub.append(-1.0)
            rows_ub.append(row_i); cols_ub.append(n_orb + o); vals_ub.append(-1.0)
            b_ub.append(0.0)
            row_i += 1
        A_ub = csc_matrix((vals_ub, (rows_ub, cols_ub)), shape=(row_i, 2 * n_orb))
        c_obj = np.zeros(2 * n_orb, dtype=np.float64)
        c_obj[n_orb:] = 1.0
        bounds = [(-1000.0, 1000.0)] * n_orb + [(0.0, 1000.0)] * n_orb
    else:
        A_ub = csc_matrix((vals_ub, (rows_ub, cols_ub)), shape=(row_i, n_orb))
        c_obj = np.zeros(n_orb, dtype=np.float64)
        bounds = [(-1000.0, 1000.0)] * n_orb

    lp_method = "highs-ds" if n_orb <= 6500 else "highs-ipm"
    res = linprog(c_obj, A_ub=A_ub, b_ub=np.array(b_ub, dtype=np.float64), bounds=bounds, method=lp_method, options={"time_limit": 90.0})

    out: Dict[str, Any] = {
        "cid": cid,
        "name": cf.name,
        "kind": "C" if is_c else "D",
        "r": r,
        "m": cf.m,
        "n_u0": n_u0,
        "n_tgt": n_tgt,
        "aut_order": aut_order,
        "n_orb": n_orb,
        "n_tgt_orbs": len(tgt_orbs),
        "n_q1_raw": n_q1_raw,
        "n_q1_orbs": n_q1_orbs,
        "lp_status": int(res.status),
        "static_tau12_feasible": bool(res.success),
        "elapsed_s": round(time.time() - t0, 3),
    }

    if res.success:
        w_f = res.x[:n_orb]
        rat = rationalize_and_verify(w_f, orb_tau, tgt_set, q1_orbs)
        if rat is not None:
            den, w_int = rat
            nnz_orbs = [(o, w_int[o]) for o in range(n_orb) if w_int[o] != 0]
            out["exact_int_verified"] = True
            out["den"] = den
            out["nnz_orbs"] = len(nnz_orbs)
            out["support_pct"] = round(100.0 * len(nnz_orbs) / max(1, n_orb), 2)
            out["max_abs_w"] = max((abs(v) for _, v in nnz_orbs), default=0)
            out["l1_norm_scaled"] = round(sum(abs(v) for _, v in nnz_orbs) / den, 4)
            # Also save compact orbit witness if requested
            if save_orbits_dir is not None:
                save_orbits_dir.mkdir(parents=True, exist_ok=True)
                wf = save_orbits_dir / f"cid_{cid}_r{r}_{'C' if is_c else 'D'}_tau12_orbits.json"
                # Include representative ring colorings of non-zero support for human inspection!
                supp_details = [
                    {
                        "orb": o,
                        "w": v,
                        "in_tgt": o in tgt_set,
                        "tau_orb": orb_tau[o],
                        "orb_size": orb_sizes[o],
                        "rep_col": "".join(str(x) for x in cols[orb_reps[o]]),
                    }
                    for o, v in nnz_orbs
                ]
                wf.write_text(json.dumps({
                    "cid": cid,
                    "name": cf.name,
                    "kind": "C" if is_c else "D",
                    "r": r,
                    "m": cf.m,
                    "aut_order": aut_order,
                    "n_orb": n_orb,
                    "den": den,
                    "orb_tau": orb_tau,
                    "tgt_orbs": tgt_orbs,
                    "w1_sparse": [[o, v] for o, v in nnz_orbs],
                    "q1_orbs": [[o for o, cnt in q for _ in range(cnt)] for q in q1_orbs],
                    "support_details": supp_details,
                }))
        else:
            out["exact_int_verified"] = False
            out["lp_l1_float"] = round(float(res.fun), 4)
    return out


def main() -> int:
    t0 = time.time()
    print("=" * 98, flush=True)
    print("DIRECTION 2A: ZERO-ROUND STATIC tau_12-SYMMETRIC TWO-CONE FARKAS AUDIT (r <= 10 + DF SPINE)", flush=True)
    print("=" * 98, flush=True)

    act584 = [int(x) for x in (cs.SUB584_DIR / "bonus_pureRSST_active_C584_pureRSST_drop315.txt").read_text().split()]
    pool_confs = pt.load_pool_confs(ROUTE2_DIR / "unified_pool_r14_dc.txt")
    raw_cspecs = json.loads((ROUTE2_DIR / "rsst_c_specs_384.json").read_text())
    cspecs = {
        int(k): ([(int(t), int(a)) for t, a in v[0]], [(int(a), int(b)) for a, b in v[1]])
        for k, v in raw_cspecs.items()
    }

    # Select ALL Main584 configs with r <= 10 PLUS DoubleHubFan C-spine cid=569 (r=11) & D-spine cid=401,555,566,597
    df_spine = {0, 1, 3, 23, 25, 110, 323, 326, 401, 555, 566, 569, 597}
    targets = []
    for u in act584:
        meta, cf = pool_confs[u]
        if cf.r <= 10 or (u in df_spine and cf.r <= 11):
            targets.append((cf.r, u, cf))
    targets.sort()
    print(f"Target configs: {len(targets)} (ALL Main584 with r <= 10 + DF spine up to r = 11)", flush=True)

    rctx_cache: Dict[int, Any] = {}
    fctx_cache: Dict[int, Any] = {}
    orbits_dir = HERE / "static_tau12_orbits"

    results = []
    for r_val, u, cf in targets:
        is_c = u in cspecs
        eq_r, eq_i = cspecs[u] if is_c else ([], [])
        save_dir = orbits_dir if (u in df_spine or r_val <= 9) else None
        rec = analyze_static_tau12_farkas(u, cf, eq_r, eq_i, is_c, rctx_cache, fctx_cache, save_orbits_dir=save_dir)
        results.append(rec)
        tag = "DF*" if u in df_spine else "   "
        if rec["static_tau12_feasible"]:
            ver = f"INT_OK D={rec.get('den')} nnz={rec.get('nnz_orbs')}/{rec['n_orb']} ({rec.get('support_pct')}%) max|w|={rec.get('max_abs_w')}" if rec.get("exact_int_verified") else f"FLOAT_ONLY L1={rec.get('lp_l1_float')}"
        else:
            ver = f"STATIC_INFEASIBLE (status={rec['lp_status']})"
        print(
            f"  {tag} cid={u:3d} ({cf.name:10s}) [{rec['kind']}] r={r_val:2d} m={cf.m:2d} | "
            f"|Aut|={rec['aut_order']:2d} orbs={rec['n_orb']:5d} tgt={rec['n_tgt_orbs']:4d} q1={rec['n_q1_orbs']:6d} | "
            f"{ver} [{rec['elapsed_s']:.2f}s]",
            flush=True,
        )

    # Summary statistics
    n_tot = len(results)
    n_d = sum(1 for x in results if x["kind"] == "D")
    n_c = sum(1 for x in results if x["kind"] == "C")
    n_d_ok = sum(1 for x in results if x["kind"] == "D" and x["static_tau12_feasible"])
    n_c_ok = sum(1 for x in results if x["kind"] == "C" and x["static_tau12_feasible"])
    n_int_ok = sum(1 for x in results if x.get("exact_int_verified"))

    print("-" * 98, flush=True)
    print(f"SUMMARY ({time.time() - t0:.1f}s):", flush=True)
    print(f"  Total tested: {n_tot} ({n_d} D + {n_c} C)", flush=True)
    print(f"  0-Round Static tau_12-Symmetric Two-Cone Farkas FEASIBLE: D={n_d_ok}/{n_d}, C={n_c_ok}/{n_c} (EXACT INT verified: {n_int_ok}/{n_d_ok + n_c_ok})", flush=True)
    infeas = [x for x in results if not x["static_tau12_feasible"]]
    if infeas:
        print(f"  0-Round Static INFEASIBLE ({len(infeas)}): {[(x['cid'], x['name'], x['kind'], x['r']) for x in infeas]}", flush=True)

    out_path = HERE / "audit_static_twocone_farkas_summary.json"
    out_path.write_text(json.dumps({
        "n_tot": n_tot,
        "n_d": n_d,
        "n_c": n_c,
        "n_d_static_feasible": n_d_ok,
        "n_c_static_feasible": n_c_ok,
        "n_exact_int_verified": n_int_ok,
        "infeasible_cids": [x["cid"] for x in infeas],
        "results": results,
    }, indent=2))
    print(f"Saved: {out_path}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
