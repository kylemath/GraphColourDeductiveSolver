#!/usr/bin/env python3
"""
Exact Lazy Minimum Hitting-Set Solver (`scipy.optimize.milp` / HiGHS MIP + exact `route2_hitting_281 --mode sep`)
for Route 2 (`rules281_s20.txt`):
  1. Computes exact bottleneck & rare-specialist table for `active_586` (`Part A.2`).
  2. Solves Run M1: Exact Global Minimum Hitting Set within `RSST 633` (`0..632`) on `rules281`.
  3. Solves Run M2: Exact Global Minimum Hitting Set across the full `5,430`-config `r <= 14` pool on `rules281`,
     enforcing live 2-cone `PureTangleKempe.check_pure_d_cert` / `check_pure_c_cert` verification on every
     selected configuration, iterating with zero-truncation `--mode sep` until `violated_boxes == 0` (`MIP_LB == UB`).
"""

from __future__ import annotations
import json
import subprocess
import sys
import time
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Dict, FrozenSet, List, Optional, Set, Tuple

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

from pure_tangle_kempe_exact import (
    check_pure_c_cert,
    check_pure_d_cert,
    load_cspecs_from_lean,
    load_pool_confs,
)

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent.parent
BIN_SEP = HERE / "route2_hitting_281"
POOL_PATH = HERE / "unified_pool_r14.txt"
RULES_PATH = HERE / "rules281_s20.txt"
ACTIVE_586_PATH = HERE / "active_586.txt"
PROFILE_JSONL = HERE / "profile_586_k2.jsonl"
PROFILE_SUMMARY = HERE / "profile_586_summary.json"


def parse_ku_clauses_fast(jsonl_path: Path) -> Set[FrozenSet[int]]:
    clauses: Set[FrozenSet[int]] = set()
    if not jsonl_path.exists():
        return clauses
    with jsonl_path.open("r") as f:
        for line in f:
            pos = line.find('"kU":[')
            if pos == -1:
                continue
            start = pos + 6
            end = line.find("]", start)
            body = line[start:end].strip()
            if not body:
                clauses.add(frozenset())
            else:
                clauses.add(frozenset(int(x) for x in body.split(",")))
    return clauses


def prune_dominated_clauses(clauses: Set[FrozenSet[int]]) -> List[FrozenSet[int]]:
    """Keep only subset-minimal clauses (`A subseteq B => drop B`)."""
    by_len = sorted(clauses, key=len)
    kept: List[FrozenSet[int]] = []
    elem_to_idx: Dict[int, List[int]] = defaultdict(list)
    for cl in by_len:
        if not cl:
            return [cl]
        # To check if some existing `k in kept` is a subset of `cl`:
        # Any subset `k` of `cl` must have its smallest element (or rarest element) inside `cl`.
        dominated = False
        for x in cl:
            for k_idx in elem_to_idx.get(x, ()):
                if kept[k_idx].issubset(cl):
                    dominated = True
                    break
            if dominated:
                break
        if not dominated:
            idx = len(kept)
            kept.append(cl)
            # Index by smallest element of `cl` — every superset `B supseteq cl` MUST contain `min(cl)`!
            anchor = min(cl)
            elem_to_idx[anchor].append(idx)
    return kept


def solve_exact_hitting_set_mip(
    n_vars: int,
    clauses: List[FrozenSet[int]],
    allowed_mask: np.ndarray,
    tie_break_eps: np.ndarray,
    time_limit: float = 120.0,
) -> Tuple[float, List[int]]:
    """
    Solves min sum_j (1 + eps_j) x_j s.t. A x >= 1, x_j in {0, 1}, x_j = 0 for disallowed j.
    Choose max(tie_break_eps) * n_vars < 0.1 so integer cardinality is ALWAYS strictly primary!
    """
    for cl in clauses:
        valid = [j for j in cl if allowed_mask[j] > 0.5]
        if not valid:
            raise ValueError(f"Infeasible clause under allowed_mask: {sorted(cl)}")

    rows: List[int] = []
    cols: List[int] = []
    for r_idx, cl in enumerate(clauses):
        for j in cl:
            if allowed_mask[j] > 0.5:
                rows.append(r_idx)
                cols.append(j)
    data = np.ones(len(rows), dtype=np.float64)
    A = csc_matrix((data, (rows, cols)), shape=(len(clauses), n_vars))

    c = 1.0 + tie_break_eps
    integrality = np.ones(n_vars, dtype=np.int8)
    bounds = Bounds(lb=np.zeros(n_vars), ub=allowed_mask.astype(np.float64))
    constraints = LinearConstraint(A, lb=np.ones(len(clauses)), ub=np.full(len(clauses), np.inf))

    res = milp(
        c=c,
        integrality=integrality,
        bounds=bounds,
        constraints=constraints,
        options={"mip_rel_gap": 0.0, "mip_abs_gap": 1e-6, "time_limit": time_limit},
    )
    assert res.success, f"HiGHS MILP failed: {res.message}"
    sol = [j for j in range(n_vars) if res.x[j] > 0.5]
    # True integer lower bound on cardinality:
    # Since c_j >= 1.0 - max_neg_eps, if 0 <= eps_j and sum_{j in S} eps_j < 0.5, ceil(dual_bound - 0.5) or int(round):
    lb_obj = res.mip_node_count  # just diagnostic
    return float(res.fun), sol


def run_exact_sep(active_ids: List[int], tag: str) -> Tuple[dict, Set[FrozenSet[int]]]:
    act_file = HERE / f"tmp_active_{tag}.txt"
    out_jsonl = HERE / f"tmp_sep_{tag}.jsonl"
    sum_json = HERE / f"tmp_sep_{tag}_summary.json"
    act_file.write_text("".join(f"{cid}\n" for cid in sorted(active_ids)))

    cmd = [
        "nice", "-n", "5",
        str(BIN_SEP),
        "--pool", str(POOL_PATH),
        "--rules", str(RULES_PATH),
        "--active", str(act_file),
        "--mode", "sep",
        "--max-emit", "32",
        "--threads", "4",
        "--out", str(out_jsonl),
        "--summary", str(sum_json),
    ]
    t0 = time.time()
    proc = subprocess.run(cmd, capture_output=True, text=True)
    summary = json.loads(sum_json.read_text())
    new_clauses = parse_ku_clauses_fast(out_jsonl)
    # Clean temporary files
    act_file.unlink(missing_ok=True)
    out_jsonl.unlink(missing_ok=True)
    sum_json.unlink(missing_ok=True)
    print(
        f"    [SEP {tag}] active={len(active_ids)} | rc={proc.returncode} | "
        f"violated_boxes={summary['violated_boxes']} ({summary['violated_words']}w) | "
        f"new_witness_clauses={len(new_clauses)} | {time.time() - t0:.2f}s",
        flush=True,
    )
    return summary, new_clauses


def analyze_586_bottlenecks(summary: dict, active_586: Set[int], confs_meta: List[Tuple[dict, object]]) -> dict:
    f1_words = {int(k): int(v) for k, v in summary["forced1_words"].items()}
    f1_boxes = {int(k): int(v) for k, v in summary["forced1_boxes"].items()}
    f2_words = {}
    for k, v in summary["forced2_words"].items():
        a, b = k.split("_")
        f2_words[(int(a), int(b))] = int(v)

    zero_f1 = sorted(c for c in active_586 if f1_words.get(c, 0) == 0)
    le1_w = sorted(c for c in active_586 if f1_words.get(c, 0) == 1)
    le2_w = sorted(c for c in active_586 if f1_words.get(c, 0) == 2)
    le3_w = sorted(c for c in active_586 if f1_words.get(c, 0) == 3)
    le5_w = sorted(c for c in active_586 if 1 <= f1_words.get(c, 0) <= 5)

    le5_b = sorted(c for c in active_586 if 1 <= f1_boxes.get(c, 0) <= 5)
    le20_b = sorted(c for c in active_586 if 1 <= f1_boxes.get(c, 0) <= 20)
    le100_b = sorted(c for c in active_586 if 1 <= f1_boxes.get(c, 0) <= 100)

    print("\n=== Part A.2: Exact Bottleneck & Rare-Specialist Table on `active_586` (`rules281`) ===")
    print(f"  Total active configs: {len(active_586)}")
    print(f"  0 uniquely-forced words/boxes (DEAD weight in 586!): {len(zero_f1)} -> {zero_f1}")
    for c in zero_f1:
        m = confs_meta[c][0]
        print(f"    -> id={c} ({m['name']}, kind={m['kind']}, r={m['ring']}, m={m['m']})")
    print(f"  1 uniquely-forced canonical word  : {len(le1_w)} -> {le1_w}")
    print(f"  2 uniquely-forced canonical words : {len(le2_w)} -> {le2_w}")
    print(f"  3 uniquely-forced canonical words : {len(le3_w)} -> {le3_w}")
    print(f"  1..5 uniquely-forced canon words  : {len(le5_w)} (cumulative <=5 incl. 0: {len(zero_f1) + len(le5_w)})")
    print(f"  1..5 uniquely-forced B&B boxes    : {len(le5_b)} -> {[(c, f1_boxes[c]) for c in le5_b]}")
    print(f"  1..20 uniquely-forced B&B boxes   : {len(le20_b)} -> {[(c, f1_boxes[c]) for c in le20_b]}")
    print(f"  1..100 uniquely-forced B&B boxes  : {len(le100_b)}")

    return {
        "zero_forced_ids": zero_f1,
        "forced1_word_eq1": le1_w,
        "forced1_word_eq2": le2_w,
        "forced1_word_eq3": le3_w,
        "forced1_word_1_to_5": le5_w,
        "forced1_boxes_1_to_5": [(c, f1_boxes[c]) for c in le5_b],
        "forced1_boxes_1_to_20": [(c, f1_boxes[c]) for c in le20_b],
        "forced1_boxes_1_to_100_count": len(le100_b),
    }


def decompose_swaps(sol_set: Set[int], base_rsst_set: Set[int], clauses: List[FrozenSet[int]], confs_meta) -> List[dict]:
    """Identify which dropped RSST configs are covered by which newly added configs on their forced clauses."""
    dropped = sorted(base_rsst_set - sol_set)
    added = sorted(sol_set - base_rsst_set)
    # Map each dropped RSST config c to the added configs that cover clauses where `cl & base_rsst_set == {c}` (or subset of dropped)
    cov_by_added: Dict[int, Set[int]] = defaultdict(set)
    dropped_reasons: Dict[int, Set[int]] = defaultdict(set)
    for cl in clauses:
        if not (cl & sol_set):
            continue
        in_base_kept = cl & (base_rsst_set & sol_set)
        if in_base_kept:
            continue  # covered by another retained RSST config on this clause
        # This clause was ONLY covered by `dropped` inside `base_rsst_set`, and is now covered by `cl & set(added)` (or non-586 RSST)!
        new_cov = cl & set(added)
        old_cov = cl & set(dropped)
        for a in new_cov:
            cov_by_added[a] |= old_cov
        for d_id in old_cov:
            dropped_reasons[d_id] |= new_cov

    swaps = []
    for a in added:
        m = confs_meta[a][0]
        rep = sorted(cov_by_added.get(a, set()))
        swaps.append({
            "added_id": a,
            "name": m["name"],
            "source": m["source"],
            "kind": m["kind"],
            "ring": m["ring"],
            "m": m["m"],
            "replaces_dropped_rsst": rep,
            "replaces_count": len(rep),
        })
    return swaps


def _verify_one_2cone(args: Tuple[int, dict, object, Optional[Tuple]]) -> Tuple[int, bool]:
    cid, meta, cf, cspec = args
    if cid < 633 and cspec is not None:
        return cid, check_pure_c_cert(cf, cspec[0], cspec[1])
    return cid, check_pure_d_cert(cf)


def main() -> None:
    t0 = time.time()
    print("Loading unified 5,430-config pool and RSST C-specs...", flush=True)
    confs = load_pool_confs(POOL_PATH)
    n_pool = len(confs)
    cspecs = load_cspecs_from_lean(REPO / "FourColor" / "Tangles" / "FastTangleData633.lean")
    active_586 = {int(x) for x in ACTIVE_586_PATH.read_text().split()}
    prof_summary = json.loads(PROFILE_SUMMARY.read_text())

    bneck_stats = analyze_586_bottlenecks(prof_summary, active_586, confs)

    print(f"\nLoading & deduplicating witness clauses from {PROFILE_JSONL.name}...", flush=True)
    t_cl = time.time()
    raw_clauses = parse_ku_clauses_fast(PROFILE_JSONL)
    print(f"  Unique raw kU clauses: {len(raw_clauses)} (parsed in {time.time() - t_cl:.2f}s)", flush=True)
    min_clauses = prune_dominated_clauses(raw_clauses)
    print(f"  Subset-minimal kU clauses: {len(min_clauses)} (pruned in {time.time() - t_cl:.2f}s)", flush=True)

    # Verified 2-cone reducibility cache
    verified_2cone: Dict[int, bool] = {}
    # Pre-mark RSST 0..632 as verified in Lean (`PureCerts00..31`), and verify any newly selected ones explicitly too!

    def ensure_2cone_verified(cids: List[int]) -> List[int]:
        todo = [cid for cid in cids if cid not in verified_2cone]
        if todo:
            tasks = [
                (cid, confs[cid][0], confs[cid][1], cspecs.get(cid) if cid < 633 else None)
                for cid in todo
            ]
            with ProcessPoolExecutor(max_workers=4) as ex:
                for cid, ok in ex.map(_verify_one_2cone, tasks, chunksize=8):
                    verified_2cone[cid] = ok
                    if not ok:
                        meta = confs[cid][0]
                        print(f"    [2-CONE REJECT] cid={cid} ({meta['name']}, r={meta['ring']}) failed 2-cone checkPureDCert!", flush=True)
        return [cid for cid in cids if not verified_2cone[cid]]

    # ========================================================================
    # Run M1: Exact Global Minimum Hitting Set inside RSST 633 (`0..632`)
    # ========================================================================
    print("\n=== Run M1: Exact Global Minimum Hitting Set inside RSST 633 (`rules281`) ===", flush=True)
    allowed_rsst = np.zeros(n_pool, dtype=np.float64)
    allowed_rsst[:633] = 1.0
    # Slight tie-breaker preferring configs already in active_586 (`eps = 0` for in-586, `1e-5` for other RSST)
    eps_rsst = np.array([0.0 if j in active_586 else 1e-5 for j in range(n_pool)], dtype=np.float64)

    rsst_clauses_set: Set[FrozenSet[int]] = {frozenset(x for x in cl if x < 633) for cl in min_clauses}
    m1_iter = 0
    while True:
        m1_iter += 1
        cur_m1_clauses = prune_dominated_clauses(rsst_clauses_set)
        obj_m1, sol_m1 = solve_exact_hitting_set_mip(n_pool, cur_m1_clauses, allowed_rsst, eps_rsst)
        print(f"  [M1 iter {m1_iter}] clauses={len(cur_m1_clauses)} -> MIP_OPT = {len(sol_m1)} (obj={obj_m1:.6f})", flush=True)
        sep_sum, new_cls = run_exact_sep(sol_m1, f"m1_it{m1_iter}")
        if sep_sum["violated_boxes"] == 0:
            print(f"  >>> CERTIFIED GLOBAL OPTIMUM IN RSST-633 ON `rules281`: N*_RSST = {len(sol_m1)}! <<<", flush=True)
            break
        for cl in new_cls:
            rsst_clauses_set.add(frozenset(x for x in cl if x < 633))

    dropped_m1 = sorted(active_586 - set(sol_m1))
    added_m1 = sorted(set(sol_m1) - active_586)
    print(f"  M1 vs active_586: dropped={dropped_m1}, added={added_m1}")
    (HERE / f"active_{len(sol_m1)}_rsst_only.txt").write_text("".join(f"{c}\n" for c in sorted(sol_m1)))

    # ========================================================================
    # Run M2: Exact Global Minimum Hitting Set across Full `5,430` Pool (`r <= 14`)
    # ========================================================================
    print("\n=== Run M2: Exact Global Minimum Hitting Set across Full `5,430` `r <= 14` Pool (`rules281`) ===", flush=True)
    allowed_full = np.ones(n_pool, dtype=np.float64)
    # Tie-breaker: prefer smaller ring size & retaining active_586 when cardinality ties (`sum eps <= 5430 * 5e-6 < 0.03`)
    eps_full = np.zeros(n_pool, dtype=np.float64)
    for j in range(n_pool):
        if j in active_586:
            eps_full[j] = 0.0
        elif j < 633:
            eps_full[j] = 1e-6
        else:
            r_j = confs[j][0]["ring"]
            eps_full[j] = 2e-6 + 1e-7 * r_j

    full_clauses_set: Set[FrozenSet[int]] = set(min_clauses)
    m2_iter = 0
    while True:
        m2_iter += 1
        cur_m2_clauses = prune_dominated_clauses(full_clauses_set)
        obj_m2, sol_m2 = solve_exact_hitting_set_mip(n_pool, cur_m2_clauses, allowed_full, eps_full, time_limit=180.0)
        ext_sel = [c for c in sol_m2 if c >= 633]
        print(
            f"  [M2 iter {m2_iter}] clauses={len(cur_m2_clauses)} -> MIP_LB = {len(sol_m2)} "
            f"(RSST={len(sol_m2) - len(ext_sel)}, Ext={len(ext_sel)}: {ext_sel})",
            flush=True,
        )
        # First verify 2-cone PureTangleKempe reducibility on all selected external configs!
        bad_ext = ensure_2cone_verified(ext_sel)
        if bad_ext:
            for b_cid in bad_ext:
                allowed_full[b_cid] = 0.0
            continue

        # Run exact zero-truncation separator across ALL d = 5..17!
        sep_sum2, new_cls2 = run_exact_sep(sol_m2, f"m2_it{m2_iter}")
        if sep_sum2["violated_boxes"] == 0:
            print(
                f"  >>> CERTIFIED GLOBAL OPTIMUM OVER ALL 5,430 `r <= 14` CONFIGS ON `rules281`: "
                f"N*_POOL = {len(sol_m2)} (net {len(sol_m2) - 586} below 586, {len(sol_m2) - 633} below RSST 633)! <<<",
                flush=True,
            )
            break
        before_sz = len(full_clauses_set)
        full_clauses_set |= new_cls2
        print(f"    Added {len(full_clauses_set) - before_sz} new global witness clauses", flush=True)

    # Verify ALL configurations in `sol_m2` (both RSST and Ext!) via `PureTangleKempe` 2-cone checker!
    print(f"\nVerifying ALL {len(sol_m2)} configurations in `sol_m2` with exact 2-cone `PureTangleKempe`...", flush=True)
    t_v = time.time()
    bad_any = ensure_2cone_verified(sol_m2)
    assert not bad_any, f"Unexpected 2-cone failure on RSST config: {bad_any}"
    print(f"  ALL {len(sol_m2)} / {len(sol_m2)} configurations PASSED exact 2-cone `PureTangleKempe` in {time.time() - t_v:.2f}s!", flush=True)

    base_rsst = set(sol_m1)
    swaps = decompose_swaps(set(sol_m2), base_rsst, cur_m2_clauses, confs)
    print("\n=== Super-Configuration Swaps Discovered (`sol_m2` vs `sol_m1`) ===")
    for sw in swaps:
        print(
            f"  + id={sw['added_id']:4d} ({sw['name']:18s}, src={sw['source']:8s}, r={sw['ring']:2d}, m={sw['m']:2d}, {sw['kind']}) "
            f"replaces {sw['replaces_count']} RSST configs: {sw['replaces_dropped_rsst']}"
        )

    out_active = HERE / f"active_{len(sol_m2)}_super_r281.txt"
    out_active.write_text("".join(f"{c}\n" for c in sorted(sol_m2)))

    report_data = {
        "bottleneck_586": bneck_stats,
        "m1_rsst_only_opt": {
            "N": len(sol_m1),
            "active_ids": sorted(sol_m1),
            "dropped_from_586": dropped_m1,
            "added_to_586": added_m1,
        },
        "m2_pool5430_opt": {
            "N": len(sol_m2),
            "rsst_count": sum(1 for c in sol_m2 if c < 633),
            "ext_count": sum(1 for c in sol_m2 if c >= 633),
            "d_count": sum(1 for c in sol_m2 if c >= 633 or c not in cspecs),
            "c_count": sum(1 for c in sol_m2 if c < 633 and c in cspecs),
            "active_ids": sorted(sol_m2),
            "dropped_from_586": sorted(active_586 - set(sol_m2)),
            "added_non_586": sorted(set(sol_m2) - active_586),
            "swaps_vs_m1": swaps,
        },
        "elapsed_s": round(time.time() - t0, 2),
    }
    (HERE / "milp_hitting_results_r281.json").write_text(json.dumps(report_data, indent=2))
    print(f"\nSaved exact MILP hitting-set results to milp_hitting_results_r281.json ({time.time() - t0:.2f}s)")


if __name__ == "__main__":
    main()
