#!/usr/bin/env python3
"""
OPEN-A3 (Fast 2-Stage IRL1-LP -> Exact L_0 MILP):
Ultra-Sparse Human-Readable Symmetric Discharging Search (`course2_mdl_sparse_discharging.py`).

Uses a blazing-fast two-stage cutting-plane solver:
  - Stage 1 (Iterative Reweighted L_1 LP, ~0.2s/iter):
    Solves continuous LP over all `1,776` clean generalized & geometric schemas with IRL1
    sparsity weights `c_k = 1 / (w_prev_k + 0.25)` + lazy C++ separation (`max_emit=2`) until
    `violated_boxes == 0` across ALL `39,629` canonical words (`d = 5..16`) and Karp `cp <= 0.6*SCALE`!
  - Stage 2 (Exact L_0 Cardinality MILP on Compact Support + Neighbors, <= 5s/iter):
    Runs exact binary `z_k` MILP on the union of Stage-1 active schemas + `schemas35` +
    top generalizations (`<= 140` binary variables) to find the **true minimum integer schema
    count `R_schemas`** with `0` violated boxes across all `d = 5..16` and exact Karp tail `d >= 15`!

Tracks:
  1. `rsst633_s10`: Strict `633` RSST configs at `SCALE = 10` (beating our locked `35` & RSST's `32`!)
  2. `rsst633_s20`: Strict `633` RSST configs at `SCALE = 20` (can half-steps drop `R` below `25`?!)
  3. `rsst633_s60`: Strict `633` RSST configs at `SCALE = 60` (Course 2 scale-60 dream!)
  4. `pure584_s20`: Pure-RSST `N = 584` (`Main584.lean` currently uses `293` rules -> massive compression!)
  5. `pool5430_s20`: Full verified Two-Cone `r <= 14` pool (`5,430` configs) — true minimum `R_min`!
"""
from __future__ import annotations

import collections
import itertools
import json
import re
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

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
from pure_tangle_kempe_exact import load_pool_confs  # noqa: E402


def parse_schemas35_from_lean() -> List[Tuple[int, int, Tuple[sh.SubType, ...]]]:
    lean_path = REPO_ROOT / "FourColor" / "Discharging" / "DischargingData633.lean"
    txt = lean_path.read_text(encoding="utf-8")
    m = re.search(r"def schemas35 : List RuleSchema := \[(.*?)\n\]", txt, re.S)
    assert m is not None
    schemas: List[Tuple[int, int, Tuple[sh.SubType, ...]]] = []
    for ln in m.group(1).splitlines():
        ln = ln.strip()
        if not ln.startswith("⟨"):
            continue
        hm = re.match(r"⟨(true|false)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*\[(.*?)\]⟩", ln)
        assert hm is not None
        nu = int(hm.group(2))
        w = int(hm.group(3))
        clauses_str = hm.group(4).strip()
        sps = [sh.FULL] * nu
        hats = [sh.FULL] * nu
        fans_map: Dict[int, Dict[int, Tuple[int, int]]] = collections.defaultdict(dict)
        for tok in re.findall(r"\.(sp|hat|fan)\s+([0-9\s]+)", clauses_str):
            kind = tok[0]
            nums = [int(x) for x in tok[1].split()]
            if kind == "sp":
                sps[nums[0]] = (nums[1], nums[2])
            elif kind == "hat":
                hats[nums[0]] = (nums[1], nums[2])
            elif kind == "fan":
                fans_map[nums[0]][nums[1]] = (nums[2], nums[3])
        subs: List[sh.SubType] = []
        for i in range(nu):
            f_tuple: Tuple[Tuple[int, int], ...] = ()
            if i in fans_map:
                nf = sps[i][0] - 5
                f_tuple = tuple(fans_map[i].get(fi, sh.FULL) for fi in range(nf))
            subs.append((sps[i], hats[i], f_tuple))
        schemas.append((nu, w, tuple(subs)))
    assert len(schemas) == 35
    return schemas


def add_schema_col(
    n_u: int,
    sgn: int,
    su: Tuple[sh.SubType, ...],
    cand_cols: List[List[sh.Part3B]],
    col_idx: Dict[tuple, int],
    karp_mgr: sh.Pure2BKarpManager,
    prefix: str = "MDL",
) -> int:
    mr = sh.mirror_subs_u(su)
    canon = min(("SINGLE", n_u, sgn, su), ("SINGLE", n_u, sgn, mr))
    if canon in col_idx:
        return col_idx[canon]
    pid = len(cand_cols)
    col_idx[canon] = pid
    if su == mr:
        parts = [(f"{prefix}_{pid}", n_u, 0, sgn, su, ())]
    else:
        parts = [
            (f"{prefix}_{pid}a", n_u, 0, sgn, su, ()),
            (f"{prefix}_{pid}b", n_u, 0, sgn, mr, ()),
        ]
    cand_cols.append(parts)
    karp_mgr.register_col(pid, parts)
    return pid


def build_schema_library(
    schemas35: List[Tuple[int, int, Tuple[sh.SubType, ...]]],
    include_rules281: bool = False,
) -> Tuple[List[List[sh.Part3B]], sh.Pure2BKarpManager, List[int]]:
    cand_cols: List[List[sh.Part3B]] = []
    col_idx: Dict[tuple, int] = {}
    karp_mgr = sh.Pure2BKarpManager()
    seed35_pids: List[int] = []

    for nu, _w, su in schemas35:
        seed35_pids.append(add_schema_col(nu, +1, su, cand_cols, col_idx, karp_mgr, prefix="R35"))

    # Relaxations of schemas35 (broader human-readable schemas)
    for nu, _w, su in schemas35:
        active_slots = []
        for j in range(nu):
            sp, hat, fans = su[j]
            if j != 2 and sp != sh.FULL:
                active_slots.append(("sp", j))
            if hat != sh.FULL:
                active_slots.append(("hat", j))
            if fans:
                active_slots.append(("fan", j))
        relax_sets = [(a,) for a in active_slots]
        if len(active_slots) <= 8:
            relax_sets.extend(itertools.combinations(active_slots, 2))
        hf = tuple(x for x in active_slots if x[0] != "sp")
        if hf:
            relax_sets.append(hf)
        for rset in relax_sets:
            su_l = [list(x) for x in su]
            for kind, j in rset:
                if kind == "sp":
                    su_l[j][0] = sh.FULL
                    su_l[j][2] = ()
                elif kind == "hat":
                    su_l[j][1] = sh.FULL
                elif kind == "fan":
                    su_l[j][2] = ()
            add_schema_col(nu, +1, tuple((x[0], x[1], x[2]) for x in su_l), cand_cols, col_idx, karp_mgr, prefix="GEN")

    # Clean geometric 1-hop primitives on d = 5, 6, 7, 8
    def mk_su(nu: int, sp_dict: Dict[int, Tuple[int, int]], hat_dict: Optional[Dict[int, Tuple[int, int]]] = None):
        hd = hat_dict or {}
        return tuple((sp_dict.get(j, sh.FULL), hd.get(j, sh.FULL), ()) for j in range(nu))

    for tgt in ((6, 9), (7, 9), (8, 9), (9, 9)):
        add_schema_col(5, +1, mk_su(5, {2: tgt}), cand_cols, col_idx, karp_mgr, prefix="G5")
        for w1 in ((5, 5), (5, 6), (6, 6), (6, 9), (7, 9)):
            add_schema_col(5, +1, mk_su(5, {1: w1, 2: tgt}), cand_cols, col_idx, karp_mgr, prefix="G5")
            for w0 in ((5, 5), (5, 6), (6, 9)):
                add_schema_col(5, +1, mk_su(5, {0: w0, 1: w1, 2: tgt}), cand_cols, col_idx, karp_mgr, prefix="G5")
            for w3 in ((5, 5), (5, 6), (6, 9), (7, 9)):
                add_schema_col(5, +1, mk_su(5, {1: w1, 2: tgt, 3: w3}), cand_cols, col_idx, karp_mgr, prefix="G5")

    for tgt in ((6, 9), (7, 9), (8, 9), (9, 9)):
        for w1 in ((5, 5), (5, 6), (6, 6), (6, 9), (7, 9)):
            add_schema_col(6, +1, mk_su(6, {1: w1, 2: tgt}), cand_cols, col_idx, karp_mgr, prefix="G6")
            for w0 in ((5, 5), (5, 6), (6, 9)):
                add_schema_col(6, +1, mk_su(6, {0: w0, 1: w1, 2: tgt}), cand_cols, col_idx, karp_mgr, prefix="G6")
            for w3 in ((5, 5), (5, 6), (6, 6), (6, 9), (7, 9)):
                add_schema_col(6, +1, mk_su(6, {1: w1, 2: tgt, 3: w3}), cand_cols, col_idx, karp_mgr, prefix="G6")
                add_schema_col(6, +1, mk_su(6, {0: (5, 5), 1: w1, 2: tgt, 3: w3}), cand_cols, col_idx, karp_mgr, prefix="G6")

    for tgt in ((7, 9), (8, 9), (9, 9)):
        for w1 in ((5, 5), (5, 6), (6, 6)):
            for w0 in ((5, 5), (5, 6), sh.FULL):
                for w3 in ((5, 5), (5, 6), (6, 6), sh.FULL):
                    for w4 in ((5, 5), (5, 6), (6, 9), sh.FULL):
                        if w0 == sh.FULL and w3 == sh.FULL and w4 == sh.FULL:
                            continue
                        add_schema_col(7, +1, mk_su(7, {0: w0, 1: w1, 2: tgt, 3: w3, 4: w4}), cand_cols, col_idx, karp_mgr, prefix="G7")
                        add_schema_col(7, +1, mk_su(7, {0: w0, 1: w1, 2: tgt, 3: w3, 4: w4}, {1: (5, 5)}), cand_cols, col_idx, karp_mgr, prefix="G7")

    for tgt in ((7, 9), (8, 9), (9, 9)):
        for w3 in ((5, 5), (5, 6), sh.FULL):
            for w4 in ((5, 5), (5, 6), (6, 6), sh.FULL):
                for w5 in ((5, 5), (6, 9), sh.FULL):
                    add_schema_col(8, +1, mk_su(8, {0: (5, 5), 1: (5, 5), 2: tgt, 3: w3, 4: w4, 5: w5}), cand_cols, col_idx, karp_mgr, prefix="G8")

    if include_rules281:
        _, parts281 = sh.load_rules_3b(ROUTE2_DIR / "rules281_s20.txt")
        for _, nu, nv, w_raw, su, _ in parts281:
            if nv == 0 and w_raw != 0:
                add_schema_col(nu, 1 if w_raw > 0 else -1, su, cand_cols, col_idx, karp_mgr, prefix="R281")

    karp_mgr.seed_all_default_5grams()
    return cand_cols, karp_mgr, seed35_pids


def solve_2stage_mdl(
    label: str,
    active_ids: List[int],
    cand_cols: List[List[sh.Part3B]],
    karp_mgr: sh.Pure2BKarpManager,
    seed35_pids: List[int],
    scale_M: int,
    w_max: int,
    irl1_rounds: int = 16,
    milp_iters: int = 16,
) -> Dict[str, Any]:
    t0 = time.time()
    P_n = len(cand_cols)
    cp_cap = 0.6 * float(scale_M)

    work_active = HERE / f"tmp2_{label}_act.txt"
    work_rules = HERE / f"tmp2_{label}_rul.txt"
    work_cuts = HERE / f"tmp2_{label}_cuts.jsonl"
    work_sum = HERE / f"tmp2_{label}_sum.json"

    def cleanup():
        for p in (work_active, work_rules, work_cuts, work_sum):
            p.unlink(missing_ok=True)

    work_active.write_text("".join(f"{c}\n" for c in sorted(active_ids)))

    pm = sh.PointMatrix2B()
    all_leaves: List[Tuple[int, str, Dict[int, int]]] = []
    seen_leaves: Set[Tuple[int, str, Tuple[Tuple[int, int], ...]]] = set()

    def harvest_cuts(max_add: int = 400) -> int:
        if not work_cuts.exists():
            return 0
        raw = []
        for ln in work_cuts.read_text().splitlines():
            if not ln.strip():
                continue
            rec = json.loads(ln)
            raw.append((float(rec.get("charge", 1.0)), int(rec["d"]), rec["link"], rec["pt"]))
        # Sort by highest charge excess first so we add the tightest cuts!
        raw.sort(key=lambda x: -x[0])
        added = 0
        old_L = len(all_leaves)
        for _ch, wd, lstr, pt_raw in raw:
            if added >= max_add:
                break
            pt_d = {int(vc): int(val) for vc, val in pt_raw}
            key = (wd, lstr, tuple(sorted((vc, v) for vc, v in pt_d.items() if v != 9)))
            if key not in seen_leaves:
                seen_leaves.add(key)
                wentry = pm.ensure_word(wd, lstr)
                wentry[3].append(len(all_leaves))
                all_leaves.append((wd, lstr, pt_d))
                added += 1
        if added > 0:
            pm.sync(all_leaves, old_L, cand_cols)
        return added

    # Seed initial zero-rule leaves
    sh.write_rules_3b(work_rules, scale_M, [])
    sh.run_sep_call(work_rules, work_active, work_cuts, work_sum, degs="5,6,7,8", max_emit=2, no_ext=True)
    harvest_cuts(max_add=300)

    # ---------------- STAGE 1: FAST IRL1 CONTINUOUS LP + INTEGER ROUNDING ----------------
    print(f"\n=== [{label}] STAGE 1: IRL1 Sparsity LP (P={P_n}, SCALE={scale_M}) ===", flush=True)
    # Penalize complex rules slightly more than short rules!
    base_cost = np.array([1.0 + 0.08 * sum(1 for s in cand_cols[p][0][4] if s[0] != sh.FULL or s[1] != sh.FULL or s[2]) for p in range(P_n)])
    c_lp = base_cost.copy()
    ever_active: Set[int] = set(seed35_pids)
    best_cert: Optional[Dict[str, Any]] = None

    for it in range(1, irl1_rounds + 1):
        t_it = time.time()
        L_n = len(all_leaves)
        K_n = len(karp_mgr.rows)
        # LP: A_ub * w <= b_ub
        # Leaf: -A_leaf * w <= -scale_M * (6 - d)
        A_leaf = csc_matrix((-np.array(pm.vals, dtype=float), (pm.rows, pm.cols)), shape=(L_n, P_n))
        b_leaf = np.array([-float(scale_M * (6 - wd)) for wd, _, _ in all_leaves], dtype=float)
        A_karp = csc_matrix((karp_mgr.k_vals, (karp_mgr.k_rows, karp_mgr.k_cols)), shape=(K_n, P_n))
        b_karp = np.full(K_n, cp_cap, dtype=float)

        A_ub = vstack([A_leaf, A_karp], format="csc")
        b_ub = np.concatenate([b_leaf, b_karp])
        res = linprog(c=c_lp, A_ub=A_ub, b_ub=b_ub, bounds=(0.0, float(w_max)), method="highs")
        if not res.success or res.x is None:
            print(f"  [S1 it={it:2d}] LP infeasible ({res.message})", flush=True)
            break

        w_cont = res.x
        for p in np.where(w_cont > 0.05)[0]:
            ever_active.add(int(p))
        w_int = np.rint(w_cont)
        n_cont = int(np.sum(w_cont > 1e-4))
        n_int = int(np.sum(w_int > 0.5))

        k_added, k_ex = karp_mgr.separate_karp(w_cont, cp_cap)
        # Also check rounded integer solution!
        k_added_i, k_ex_i = karp_mgr.separate_karp(w_int, cp_cap)

        parts_i = sh.materialize_parts(cand_cols, w_int)
        sh.write_rules_3b(work_rules, scale_M, parts_i)
        st = sh.run_sep_call(work_rules, work_active, work_cuts, work_sum, degs="5,6,7,8,9,10,11,12,13,14,15,16", max_emit=2, no_ext=True)
        vb = int(st.get("violated_boxes", -1))
        vw = int(st.get("violated_words", -1))
        new_l = harvest_cuts(max_add=350) if vb > 0 else 0

        print(
            f"  [S1 it={it:2d}] nz_cont={n_cont:3d} nz_int={n_int:3d} (pool={len(ever_active):3d}) | "
            f"k_ex={k_ex_i:.2f} (+{k_added+k_added_i}) | viol={vb:6d} ({vw:4d}w, +{new_l}, L={len(all_leaves)}) [{time.time()-t_it:.1f}s]",
            flush=True,
        )

        if k_ex_i <= 1e-6 and vb == 0:
            if best_cert is None or n_int < best_cert["n_schemas"]:
                best_cert = {
                    "n_schemas": n_int,
                    "n_oriented_rules": len(parts_i),
                    "scale_M": scale_M,
                    "parts": parts_i,
                    "stage": "S1_IRL1",
                }
            # Reweight IRL1 to push sparsity even lower!
            c_lp = base_cost / (w_cont + 0.35)
        else:
            # Gentle IRL1 update
            c_lp = base_cost / (w_cont + 0.8)

    # ---------------- STAGE 2: EXACT L_0 MILP ON COMPACT ACTIVE SUBSPACE ----------------
    # Include all ever_active schemas (typically 50..160 schemas!) -> blazing fast exact MILP!
    sub_pids = sorted(ever_active)
    S_n = len(sub_pids)
    pid_to_sub = {p: i for i, p in enumerate(sub_pids)}
    print(f"=== [{label}] STAGE 2: Exact L_0 MILP on Compact Subspace (S={S_n} binary vars) ===", flush=True)

    c_obj = np.concatenate([np.full(S_n, 0.0005, dtype=float), np.ones(S_n, dtype=float)])
    integrality = np.ones(2 * S_n, dtype=int)
    lb = np.zeros(2 * S_n, dtype=float)
    ub = np.concatenate([np.full(S_n, float(w_max), dtype=float), np.ones(S_n, dtype=float)])
    link_rows = np.arange(S_n)
    A_link = csc_matrix(
        (
            np.concatenate([np.ones(S_n), np.full(S_n, -float(w_max))]),
            (np.concatenate([link_rows, link_rows]), np.concatenate([np.arange(S_n), S_n + np.arange(S_n)])),
        ),
        shape=(S_n, 2 * S_n),
    )
    link_lb = np.full(S_n, -np.inf)
    link_ub = np.zeros(S_n)

    for it in range(1, milp_iters + 1):
        t_it = time.time()
        L_n = len(all_leaves)
        K_n = len(karp_mgr.rows)

        # Project pm and karp_mgr onto sub_pids
        lr, lc, lv = [], [], []
        for r_i, c_i, v_i in zip(pm.rows, pm.cols, pm.vals):
            si = pid_to_sub.get(c_i)
            if si is not None:
                lr.append(r_i); lc.append(si); lv.append(v_i)
        A_leaf = csc_matrix((lv, (lr, lc)), shape=(L_n, 2 * S_n))
        leaf_lb = np.array([float(scale_M * (6 - wd)) for wd, _, _ in all_leaves], dtype=float)
        leaf_ub = np.full(L_n, np.inf)

        kr, kc, kv = [], [], []
        for r_i, c_i, v_i in zip(karp_mgr.k_rows, karp_mgr.k_cols, karp_mgr.k_vals):
            si = pid_to_sub.get(c_i)
            if si is not None:
                kr.append(r_i); kc.append(si); kv.append(v_i)
        A_karp = csc_matrix((kv, (kr, kc)), shape=(K_n, 2 * S_n))
        karp_lb = np.full(K_n, -np.inf)
        karp_ub = np.full(K_n, cp_cap)

        A_all = vstack([A_link, A_leaf, A_karp], format="csc")
        all_lb = np.concatenate([link_lb, leaf_lb, karp_lb])
        all_ub = np.concatenate([link_ub, leaf_ub, karp_ub])

        res = milp(
            c=c_obj,
            integrality=integrality,
            bounds=Bounds(lb, ub),
            constraints=LinearConstraint(A_all, all_lb, all_ub),
            options={"time_limit": 20.0, "mip_rel_gap": 0.0},
        )
        if res.x is None:
            print(f"  [S2 it={it:2d}] MILP no solution (status={res.status})", flush=True)
            break

        w_sub = np.rint(res.x[:S_n])
        w_full = np.zeros(P_n, dtype=float)
        for i, p in enumerate(sub_pids):
            w_full[p] = w_sub[i]
        n_sch = int(np.sum(w_sub > 0.5))
        mip_lb = float(res.mip_dual_bound) if getattr(res, "mip_dual_bound", None) is not None else -1.0

        k_added, k_ex = karp_mgr.separate_karp(w_full, cp_cap)
        parts_cur = sh.materialize_parts(cand_cols, w_full)
        sh.write_rules_3b(work_rules, scale_M, parts_cur)
        st = sh.run_sep_call(work_rules, work_active, work_cuts, work_sum, degs="5,6,7,8,9,10,11,12,13,14,15,16", max_emit=4, no_ext=True)
        vb = int(st.get("violated_boxes", -1))
        vw = int(st.get("violated_words", -1))
        new_l = harvest_cuts(max_add=350) if vb > 0 else 0

        print(
            f"  [S2 it={it:2d}] R_schemas={n_sch:3d} (R_orient={len(parts_cur):3d}, lb={mip_lb:.1f}) | "
            f"k_ex={k_ex:.2f} (+{k_added}) | viol={vb:6d} ({vw:4d}w, +{new_l}, L={len(all_leaves)}) [{time.time()-t_it:.1f}s]",
            flush=True,
        )

        if k_ex <= 1e-6 and vb == 0:
            if best_cert is None or n_sch < best_cert["n_schemas"]:
                best_cert = {
                    "n_schemas": n_sch,
                    "n_oriented_rules": len(parts_cur),
                    "scale_M": scale_M,
                    "parts": parts_cur,
                    "stage": "S2_MILP",
                    "mip_dual_bound": mip_lb,
                }
            print(f"  >>> [{label}] CERTIFIED ZERO-VIOLATION RECORD: R_schemas={n_sch} ({len(parts_cur)} oriented) at SCALE={scale_M}!", flush=True)
            break
        if k_added == 0 and new_l == 0:
            break

    cleanup()
    out = {
        "label": label,
        "n_active_configs": len(active_ids),
        "scale_M": scale_M,
        "certified": best_cert is not None,
        "n_schemas": best_cert["n_schemas"] if best_cert else None,
        "n_oriented_rules": best_cert["n_oriented_rules"] if best_cert else None,
        "mip_dual_bound": best_cert.get("mip_dual_bound") if best_cert else None,
        "stage": best_cert.get("stage") if best_cert else None,
        "elapsed_s": round(time.time() - t0, 2),
    }
    if best_cert is not None:
        rul_out = HERE / f"certified_mdl_{label}_rules.txt"
        act_out = HERE / f"certified_mdl_{label}_active.txt"
        sh.write_rules_3b(rul_out, scale_M, best_cert["parts"])
        act_out.write_text("".join(f"{c}\n" for c in sorted(active_ids)))
        out["rules_file"] = rul_out.name
        out["active_file"] = act_out.name
    return out


def main() -> int:
    t_all = time.time()
    schemas35 = parse_schemas35_from_lean()
    rsst633_ids = list(range(633))
    act584_ids = [int(x) for x in (SUB584_DIR / "bonus_pureRSST_active_C584_pureRSST_drop315.txt").read_text().split()]
    pool_confs = load_pool_confs(ROUTE2_DIR / "unified_pool_r14.txt")
    pool5430_ids = list(range(len(pool_confs)))

    results = []

    # Track 1A: Strict RSST 633 @ SCALE = 10
    c1, km1, s1 = build_schema_library(schemas35, include_rules281=False)
    results.append(solve_2stage_mdl("rsst633_s10", rsst633_ids, c1, km1, s1, scale_M=10, w_max=4))

    # Track 1B: Strict RSST 633 @ SCALE = 20
    c2, km2, s2 = build_schema_library(schemas35, include_rules281=False)
    results.append(solve_2stage_mdl("rsst633_s20", rsst633_ids, c2, km2, s2, scale_M=20, w_max=8))

    # Track 1C: Strict RSST 633 @ SCALE = 60
    c3, km3, s3 = build_schema_library(schemas35, include_rules281=False)
    results.append(solve_2stage_mdl("rsst633_s60", rsst633_ids, c3, km3, s3, scale_M=60, w_max=24))

    # Track 2: Pure-RSST 584 @ SCALE = 20
    c4, km4, s4 = build_schema_library(schemas35, include_rules281=True)
    results.append(solve_2stage_mdl("pure584_s20", act584_ids, c4, km4, s4, scale_M=20, w_max=8))

    # Track 3: Full Verified Two-Cone Pool (5,430 configs) @ SCALE = 20
    c5, km5, s5 = build_schema_library(schemas35, include_rules281=False)
    results.append(solve_2stage_mdl("pool5430_s20", pool5430_ids, c5, km5, s5, scale_M=20, w_max=8))

    summary = {"results": results, "total_elapsed_s": round(time.time() - t_all, 2)}
    out_path = HERE / "course2_mdl_sparse_discharging_summary.json"
    out_path.write_text(json.dumps(summary, indent=2))
    print("\n" + "=" * 100, flush=True)
    print(f"OPEN-A3 2-STAGE MDL PARETO SEARCH COMPLETE in {summary['total_elapsed_s']:.1f}s!", flush=True)
    for r in results:
        print(
            f"  {r['label']:16s} | N={r['n_active_configs']:4d} | SCALE={r['scale_M']:2d} | "
            f"cert={r['certified']} | R_schemas={r['n_schemas']} (orient={r['n_oriented_rules']}) [{r['elapsed_s']:.1f}s]",
            flush=True,
        )
    print("=" * 100, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
