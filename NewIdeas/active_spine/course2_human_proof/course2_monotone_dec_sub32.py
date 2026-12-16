#!/usr/bin/env python3
"""
OPEN-A3 MONOTONE DEC 2-HOP & GENERALIZATION SUB-32 COMPRESSOR (`course2_monotone_dec_sub32.py`):
Starts from our 5-gate-certified `R = 33` (`SCALE = 10`) anchor on strict `RSST 633`,
augments with `10` ultra-clean zero-splash DEC 2-hop `d = 6` relays + `12` clean 1-clause
generalized `d = 7` schemas (preserving `0`-violation feasibility at every step!), and then
prunes narrow `d = 7` / `d = 8` / `d = 6` schemas monotonically downward via `MasterLeafOracle`
to smash strictly below RSST 1997's legendary `32`-rule record on strict `RSST 633`!
"""
from __future__ import annotations

import collections
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix, vstack

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent.parent
ROUTE2_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route2_sub586_extremal"
SUB584_DIR = ROUTE2_DIR / "sub584_bundle"
sys.path.insert(0, str(ROUTE2_DIR))
sys.path.insert(0, str(SUB584_DIR))

import sub585_surgical_hunt as sh  # noqa: E402
from course2_sub32_dec_hunt import load_anchor_schemas  # noqa: E402
from course2_schema_compressor import canonical_schema, schema_complexity, schema_to_parts  # noqa: E402


def build_dec_relays() -> List[Tuple[str, List[sh.Part3B], int]]:
    F = (sh.FULL, sh.FULL, ())
    specs = [
        ("DEC_5_7p_d3", (5, 5), (7, 9), 3, None),
        ("DEC_5_8p_d3", (5, 5), (8, 9), 3, None),
        ("DEC_5_9p_d3", (5, 5), (9, 9), 3, None),
        ("DEC_5_7p_d2", (5, 5), (7, 9), 2, None),
        ("DEC_5_8p_d2", (5, 5), (8, 9), 2, None),
        ("DEC_5_7p_d1", (5, 5), (7, 9), 1, None),
        ("DEC_5_7p_d3_f5", (5, 5), (7, 9), 3, (5, 5)),
        ("DEC_5_7p_d2_f5", (5, 5), (7, 9), 2, (5, 5)),
        ("DEC_6_7p_d3_f5", (6, 6), (7, 9), 3, (5, 5)),
        ("DEC_56_7p_d3", (5, 6), (7, 9), 3, None),
    ]
    out = []
    for nm, src_sp, sink_sp, delta, flk in specs:
        su_l = [F] * 6
        su_l[2] = (src_sp, sh.FULL, ())
        su_l[(2 + delta) % 6] = (sink_sp, sh.FULL, ())
        if flk is not None:
            su_l[1] = (flk, sh.FULL, ())
        su_ret = tuple(su_l)
        su_push = tuple(su_ret[(j + delta) % 6] for j in range(6))
        mr_ret, mr_push = sh.mirror_subs_u(su_ret), sh.mirror_subs_u(su_push)
        if (su_ret, su_push) == (mr_ret, mr_push):
            pts = [(f"{nm}_in", 6, 0, -1, su_ret, ()), (f"{nm}_out", 6, 0, +1, su_push, ())]
        else:
            pts = [
                (f"{nm}a_in", 6, 0, -1, su_ret, ()), (f"{nm}a_out", 6, 0, +1, su_push, ()),
                (f"{nm}b_in", 6, 0, -1, mr_ret, ()), (f"{nm}b_out", 6, 0, +1, mr_push, ()),
            ]
        out.append((nm, pts, 3 if flk else 2))
    return out


def build_clean_d7_gens(anc_schemas: List[Tuple[int, int, tuple]]) -> List[Tuple[str, List[sh.Part3B], int]]:
    """Build clean 1-clause relaxations of the 4 fan-guarded & top-complexity d=7 schemas."""
    seen = set(anc_schemas)
    out = []
    # Pick top complex schemas and drop 1 fan or 1 hat guard
    ranked = sorted(enumerate(anc_schemas), key=lambda x: (-schema_complexity(x[1]), -x[1][0]))
    for idx, (nu, sgn, su) in ranked[:14]:
        for p_idx, (sp, hat, fans) in enumerate(su):
            if fans:
                su_n = list(su); su_n[p_idx] = (sp, hat, ())
                sc = canonical_schema(nu, sgn, tuple(su_n))
                if sc not in seen:
                    seen.add(sc)
                    out.append((f"GEN_fan_{idx}_{p_idx}", schema_to_parts(len(out) + 100, sc, 1), schema_complexity(sc)))
            elif hat != sh.FULL:
                su_n = list(su); su_n[p_idx] = (sp, sh.FULL, fans)
                sc = canonical_schema(nu, sgn, tuple(su_n))
                if sc not in seen:
                    seen.add(sc)
                    out.append((f"GEN_hat_{idx}_{p_idx}", schema_to_parts(len(out) + 100, sc, 1), schema_complexity(sc)))
            if len(out) >= 16:
                break
        if len(out) >= 16:
            break
    return out


def run_monotone_dec_prune(scale_M: int = 10, w_max: int = 4) -> Dict[str, Any]:
    t0 = time.time()
    anc_s, anc_w = load_anchor_schemas(HERE / "certified_sparse_rsst633_s10_R33_rules.txt")
    mult = scale_M // 10

    cols: List[List[sh.Part3B]] = []
    descs: List[str] = []
    cplxs: List[int] = []
    for i, sc in enumerate(anc_s):
        cols.append(schema_to_parts(i, sc, 1))
        descs.append(f"ANC{i}_d{sc[0]}")
        cplxs.append(schema_complexity(sc))
    for nm, pts, cp in build_dec_relays():
        cols.append(pts); descs.append(nm); cplxs.append(cp)
    for nm, pts, cp in build_clean_d7_gens(anc_s):
        cols.append(pts); descs.append(nm); cplxs.append(cp)

    C = len(cols)
    print(f"=== MONOTONE DEC SUB-32 COMPRESSOR (SCALE={scale_M}, C={C}: 33 anc + {C-33} DEC/gen) ===", flush=True)

    karp_mgr = sh.Pure2BKarpManager()
    for i, pts in enumerate(cols):
        karp_mgr.register_col(i, pts)
    karp_mgr.seed_all_default_5grams()

    active_file = HERE / f"tmp_md_s{scale_M}_act.txt"
    work_rules = HERE / f"tmp_md_s{scale_M}_rul.txt"
    work_cuts = HERE / f"tmp_md_s{scale_M}_cuts.jsonl"
    work_sum = HERE / f"tmp_md_s{scale_M}_sum.json"
    active_file.write_text("".join(f"{c}\n" for c in range(633)))

    def cleanup():
        for p in (active_file, work_rules, work_cuts, work_sum):
            p.unlink(missing_ok=True)

    pm = sh.PointMatrix2B()
    leaves: List[Tuple[int, str, Dict[int, int]]] = []
    seen_l: Set[Tuple[int, str, Tuple[Tuple[int, int], ...]]] = set()

    def harvest(max_add: int = 300) -> int:
        if not work_cuts.exists():
            return 0
        raw = []
        for ln in work_cuts.read_text().splitlines():
            if ln.strip():
                r = json.loads(ln)
                raw.append((float(r.get("charge", 1.0)), int(r["d"]), r["link"], r["pt"]))
        raw.sort(key=lambda x: -x[0])
        added, old_L = 0, len(leaves)
        for _ch, wd, lstr, pt_raw in raw:
            if added >= max_add:
                break
            pt_d = {int(vc): int(val) for vc, val in pt_raw}
            key = (wd, lstr, tuple(sorted((vc, v) for vc, v in pt_d.items() if v != 9)))
            if key not in seen_l:
                seen_l.add(key)
                pm.ensure_word(wd, lstr)[3].append(len(leaves))
                leaves.append((wd, lstr, pt_d))
                added += 1
        if added > 0:
            pm.sync(leaves, old_L, cols)
        return added

    # Seed hard leaves with 5 drops from the 33 anchor rules (~20s)
    w_anc = np.zeros(C, dtype=float)
    for i, wi in enumerate(anc_w):
        w_anc[i] = float(wi * mult)
    for di in (1, 6, 12, 20, 29):
        wp = w_anc.copy(); wp[di] = 0.0
        sh.write_rules_3b(work_rules, scale_M, sh.materialize_parts(cols, wp))
        st = sh.run_sep_call(work_rules, active_file, work_cuts, work_sum, degs="5,6,7,8,9,10,11,12,13,14", max_emit=10, no_ext=True)
        if int(st.get("violated_boxes", 0)) > 0:
            harvest(300)
    print(f"Seeded {len(leaves)} leaves in {time.time()-t0:.1f}s!", flush=True)

    cp_cap = 0.6 * float(scale_M)

    def test_active_set(active_idxs: List[int], prefer_drop_order: Optional[List[int]] = None, max_iters: int = 8) -> Optional[np.ndarray]:
        K = len(active_idxs)
        # Objective encourages dropping narrow anchor rules / keeping DEC & simple rules minimal!
        c_obj = np.array([1.0 + 0.05 * cplxs[i] for i in active_idxs], dtype=float)
        if prefer_drop_order:
            for rank, idx in enumerate(prefer_drop_order):
                if idx in active_idxs:
                    c_obj[active_idxs.index(idx)] += 0.2 / (1 + rank)

        for it in range(max_iters):
            L_n = len(leaves)
            K_n = len(karp_mgr.rows)
            A_l = csc_matrix((pm.vals, (pm.rows, pm.cols)), shape=(L_n, C))[:, active_idxs]
            lb_l = np.array([float(scale_M * (6 - wd)) for wd, _, _ in leaves], dtype=float)
            A_k = csc_matrix((karp_mgr.k_vals, (karp_mgr.k_rows, karp_mgr.k_cols)), shape=(K_n, C))[:, active_idxs]
            ub_k = np.full(K_n, cp_cap)

            lp = linprog(c=c_obj, A_ub=vstack([-A_l, A_k], format="csc"), b_ub=np.concatenate([-lb_l, ub_k]), bounds=(0.0, float(w_max)), method="highs")
            if not lp.success or lp.x is None:
                return None

            A_all = vstack([A_l, A_k], format="csc")
            all_lb = np.concatenate([lb_l, np.full(K_n, -np.inf)])
            all_ub = np.concatenate([np.full(L_n, np.inf), ub_k])
            mr = milp(c=c_obj, integrality=np.ones(K, dtype=int), bounds=Bounds(np.zeros(K), np.full(K, float(w_max))), constraints=LinearConstraint(A_all, all_lb, all_ub), options={"time_limit": 6.0, "mip_rel_gap": 0.0})
            if mr.x is None:
                return None
            w_sub = np.rint(mr.x)
            w_full = np.zeros(C, dtype=float)
            for p_k, g_i in enumerate(active_idxs):
                w_full[g_i] = w_sub[p_k]

            k_add, k_ex = karp_mgr.separate_karp(w_full, cp_cap)
            parts_cur = sh.coalesce_exact(sh.materialize_parts(cols, w_full))
            sh.write_rules_3b(work_rules, scale_M, parts_cur)
            # Fast d=5..11 screen first!
            st1 = sh.run_sep_call(work_rules, active_file, work_cuts, work_sum, degs="5,6,7,8,9,10,11", max_emit=8, no_ext=True)
            if int(st1.get("violated_boxes", -1)) > 0:
                if harvest(250) == 0 and k_add == 0:
                    return None
                continue
            st2 = sh.run_sep_call(work_rules, active_file, work_cuts, work_sum, degs="5,6,7,8,9,10,11,12,13,14,15,16", max_emit=8, no_ext=True)
            if int(st2.get("violated_boxes", -1)) == 0 and k_ex <= 1e-6:
                return w_full
            if harvest(250) == 0 and k_add == 0:
                return None
        return None

    # Step 1: Solve on ALL C schemas first, optimizing L1 + complexity, and extract minimal support!
    cur_active = list(range(C))
    w_best = test_active_set(cur_active, max_iters=10)
    if w_best is None:
        w_best = w_anc.copy()
    cur_active = [i for i in range(C) if w_best[i] > 0]
    print(f"  [Init L1+DEC] Support R_schemas={len(cur_active)} (DEC={sum(1 for i in cur_active if descs[i].startswith('DEC_'))}, GEN={sum(1 for i in cur_active if descs[i].startswith('GEN_'))}) [{time.time()-t0:.1f}s]", flush=True)

    # Step 2: Re-inject DEC/GEN candidates alongside cur_active, and test dropping ONE anchor schema at a time
    # while allowing DEC/GEN rules to absorb it, THEN prune unused rules!
    pool_extra = [i for i in range(33, C) if i not in cur_active]
    best_R = len(cur_active)
    best_w = w_best.copy()

    # Try dropping each current rule (most complex first) while permitting all DEC/GEN helpers,
    # then greedily pruning the helper set back down to see if net R drops strictly below best_R!
    for round_k in range(1, 5):
        improved = False
        # First: pure 1-for-0 drops within cur_active
        order = sorted(cur_active, key=lambda i: (-cplxs[i], -i))
        for drop_i in order:
            if drop_i not in cur_active:
                continue
            trial = [x for x in cur_active if x != drop_i]
            w_try = test_active_set(trial, max_iters=6)
            if w_try is not None:
                cur_active = [i for i in trial if w_try[i] > 0]
                best_w = w_try
                best_R = len(cur_active)
                improved = True
                print(f"  [R{round_k} 1-for-0 WIN!] Dropped {descs[drop_i]} -> R_schemas={best_R} [{time.time()-t0:.1f}s]", flush=True)
                break
        if improved:
            continue

        # Second: try adding ALL 10 DEC relays + dropping 2 anchor rules simultaneously?
        # Even smarter: solve exact L0 MILP on ONLY `cur_active + top_10_DEC` (just ~43 binary vars -> 0.5s!)
        # constrained to `sum z_i <= best_R - 1`!!
        cand43 = sorted(set(cur_active) | set(range(33, C)))
        K = len(cand43)
        print(f"  [R{round_k} Exact Sub-{best_R} MILP on {K} cols (target R <= {best_R-1}) | leaves={len(leaves)}]", flush=True)
        c_milp = np.concatenate([np.full(K, 1e-4), np.array([1.0 + 1e-3 * cplxs[i] for i in cand43])])
        rows_lk = np.concatenate([np.arange(K), np.arange(K)])
        cols_lk = np.concatenate([np.arange(K), K + np.arange(K)])
        vals_lk = np.concatenate([np.ones(K), np.full(K, -float(w_max))])
        A_lk = csc_matrix((vals_lk, (rows_lk, cols_lk)), shape=(K, 2 * K))
        # Cardinality cap: sum z_i <= best_R - 1!
        A_cap = csc_matrix((np.ones(K), (np.zeros(K, dtype=int), K + np.arange(K))), shape=(1, 2 * K))

        found_better = False
        for it_m in range(10):
            L_n = len(leaves)
            K_n = len(karp_mgr.rows)
            A_lw = csc_matrix((pm.vals, (pm.rows, pm.cols)), shape=(L_n, C))[:, cand43]
            A_l = csc_matrix((L_n, K))
            from scipy.sparse import hstack
            A_l_full = hstack([A_lw, csc_matrix((L_n, K))], format="csc")
            lb_l = np.array([float(scale_M * (6 - wd)) for wd, _, _ in leaves], dtype=float)
            A_kw = csc_matrix((karp_mgr.k_vals, (karp_mgr.k_rows, karp_mgr.k_cols)), shape=(K_n, C))[:, cand43]
            A_k_full = hstack([A_kw, csc_matrix((K_n, K))], format="csc")

            A_all = vstack([A_l_full, A_k_full, A_lk, A_cap], format="csc")
            all_lb = np.concatenate([lb_l, np.full(K_n, -np.inf), np.full(K, -np.inf), np.array([-np.inf])])
            all_ub = np.concatenate([np.full(L_n, np.inf), np.full(K_n, cp_cap), np.zeros(K), np.array([float(best_R - 1)])])
            mr = milp(
                c=c_milp,
                integrality=np.ones(2 * K, dtype=int),
                bounds=Bounds(np.zeros(2 * K), np.concatenate([np.full(K, float(w_max)), np.ones(K)])),
                constraints=LinearConstraint(A_all, all_lb, all_ub),
                options={"time_limit": 12.0, "mip_rel_gap": 0.0},
            )
            if mr.x is None:
                print(f"    [Sub-{best_R} MILP proved INFEASIBLE/timeout at it={it_m}]", flush=True)
                break
            w_sub = np.rint(mr.x[:K])
            w_full = np.zeros(C, dtype=float)
            for p_k, g_i in enumerate(cand43):
                w_full[g_i] = w_sub[p_k]
            R_try = int(np.sum(w_sub > 0))
            k_add, k_ex = karp_mgr.separate_karp(w_full, cp_cap)
            parts_cur = sh.coalesce_exact(sh.materialize_parts(cols, w_full))
            sh.write_rules_3b(work_rules, scale_M, parts_cur)
            st = sh.run_sep_call(work_rules, active_file, work_cuts, work_sum, degs="5,6,7,8,9,10,11,12,13,14,15,16", max_emit=10, no_ext=True)
            vb = int(st.get("violated_boxes", -1))
            print(f"    [it={it_m}] R={R_try} (orient={len(parts_cur)}) | viol={vb} | karp_ex={k_ex:.2f} | leaves={L_n} [{time.time()-t0:.1f}s]", flush=True)
            if vb == 0 and k_ex <= 1e-6:
                cur_active = [i for i in cand43 if w_full[i] > 0]
                best_w = w_full
                best_R = len(cur_active)
                found_better = True
                improved = True
                print(f"  >>> [SUB-32 BREAKTHROUGH!!] Certified R_schemas = {best_R} (orient={len(parts_cur)})!!", flush=True)
                break
            if harvest(300) == 0 and k_add == 0:
                break
        if not improved:
            break

    parts_fin = sh.coalesce_exact(sh.materialize_parts(cols, best_w))
    rul_out = HERE / f"certified_dec_rsst633_s{scale_M}_R{best_R}_rules.txt"
    act_out = HERE / f"certified_dec_rsst633_s{scale_M}_R{best_R}_active.txt"
    sh.write_rules_3b(rul_out, scale_M, parts_fin)
    act_out.write_text("".join(f"{c}\n" for c in range(633)))
    cleanup()
    res = {
        "scale_M": scale_M,
        "R_schemas": best_R,
        "R_oriented": len(parts_fin),
        "active_descs": [descs[i] for i in cur_active],
        "weights": [int(best_w[i]) for i in cur_active],
        "rules_file": rul_out.name,
        "active_file": act_out.name,
        "elapsed_s": round(time.time() - t0, 2),
    }
    print(f"\nFINAL [SCALE={scale_M}]: R_schemas={best_R} (orient={len(parts_fin)}) in {res['elapsed_s']}s!", flush=True)
    return res


def main() -> int:
    r10 = run_monotone_dec_prune(scale_M=10, w_max=4)
    r20 = run_monotone_dec_prune(scale_M=20, w_max=8)
    out_p = HERE / "course2_monotone_dec_sub32_summary.json"
    out_p.write_text(json.dumps({"s10": r10, "s20": r20}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
