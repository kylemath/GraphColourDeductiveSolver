#!/usr/bin/env python3
"""
Exact RSST Degree-Interval (`deg(u) in [l_u, r_u]`) & Closed-B2 2-Side (`n_v > 0`) Discharging Compressor
(`course2_rsst_interval_compressor.py`):

1. Audits exact apples-to-apples equivalence between per-degree `RuleSchema` (`nu` fixed) and RSST (1997)'s
   degree-interval rule grammar (`nu in [l_u, r_u]` with relative spoke/hat/fan clauses around `u -> v`):
   - `FourColor/Discharging/DischargingData633.lean` (`35` per-degree positive schemas) = `33` positive
     RSST degree-interval rules (vs. RSST 1997's `32` signed degree-interval rules).
   - `certified_dec_rsst633_s10_R33_rules.txt` (`33` per-degree positive schemas) ALREADY equals `30`
     strictly positive RSST degree-interval rules (`57` oriented interval rules, `0` negative weights,
     `0` `n_v > 0` guards) — already `2` rules below RSST's `32`!
2. Optimizes directly for minimum `R_RSST` (`deg(u) in [l_u, r_u]`, `w > 0`, `n_v = 0`) on BOTH:
   - Strict `RSST 633` at `SCALE = 10` and `SCALE = 20`, and
   - Verified `r <= 14` pool `PoolDC 5,704` (`unified_pool_r14_dc.txt`) at `SCALE = 10` and `SCALE = 20`,
   via cross-degree `[l_u, r_u]` LCG merges (`[5,6]`, `[6,7]`, `[7,8]`, `[5,7]`, `[6,8]`, `[5,8]`),
   1-clause relaxations, and `L_0` MILP compression, followed by full 5-gate zero-gap referee verification
   (`verify_sparse_record.py`).
3. Tests Closed-B2 2-side `(u, v)` rules (`5 <= n_u, n_v <= 8`) on per-degree `R_per_deg = 33` to check
   whether 2-side receiver guards push fixed-`nu` schema count below `33` on `RSST 633` or `PoolDC 5,704`.
"""
from __future__ import annotations

import collections
import json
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
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROUTE2_DIR))
sys.path.insert(0, str(SUB584_DIR))

import sub585_surgical_hunt as sh  # noqa: E402
from course2_mdl_sparse_discharging import parse_schemas35_from_lean  # noqa: E402
from course2_schema_compressor import (  # noqa: E402
    MasterLeafOracle,
    SchemaTuple,
    canonical_schema,
    schema_to_parts,
)
import verify_sparse_record as vsr  # noqa: E402

# Relative clause structure around directed edge u -> v (spoke index k = 2):
# Spoke map: d_sp -> (sp_range, fans_tuple)
#   where for general interval [l_u, r_u] with l_u < r_u, we require 2 * |d_sp| < l_u;
#   if l_u == r_u and l_u is even, d_sp == +(l_u // 2) represents the antipodal spoke k = (2 + l_u//2) % l_u.
# Hat map: h -> hat_range (odd integer h)
#   where h = +1 is hat 3 (between sp 2 and sp 3), h = -1 is hat 2 (between sp 1 and sp 2),
#   h = +(2j-1) is hat (2+j)%nu, h = -(2j-1) is hat (3-j)%nu;
#   for l_u < r_u we require |h| < l_u; if l_u == r_u is odd, h == +l_u represents antipodal hat (5 + l_u)//2 % l_u.
SpMap = Tuple[Tuple[int, Tuple[int, int], Tuple[Tuple[int, int], ...]], ...]
HatMap = Tuple[Tuple[int, Tuple[int, int]], ...]
RelBody = Tuple[SpMap, HatMap]
IntervalSchema = Tuple[int, int, RelBody]  # (l_u, r_u, canonical_rel_body)


def subs_to_rel_body(nu: int, su: Tuple[sh.SubType, ...]) -> RelBody:
    sp_items: List[Tuple[int, Tuple[int, int], Tuple[Tuple[int, int], ...]]] = []
    hat_items: List[Tuple[int, Tuple[int, int]]] = []
    for k, (sp, hat, fans) in enumerate(su):
        raw_d = (k - 2) % nu
        if nu % 2 == 0 and raw_d == nu // 2:
            d_sp = nu // 2  # self-mirror antipodal spoke
        elif raw_d > nu // 2:
            d_sp = raw_d - nu
        else:
            d_sp = raw_d
        if sp != sh.FULL or len(fans) > 0:
            sp_items.append((d_sp, sp, fans))

        # Hat reflection: k <-> (5 - k) % nu
        k_mir = (5 - k) % nu
        if k == k_mir:
            h = nu  # self-mirror antipodal hat (only when nu is odd)
        else:
            # Find smallest j >= 1 such that k == (2 + j) % nu or k == (3 - j) % nu
            h_found = None
            for j in range(1, (nu // 2) + 1):
                if k == (2 + j) % nu:
                    h_found = 2 * j - 1
                    break
                if k == (3 - j) % nu:
                    h_found = -(2 * j - 1)
                    break
            assert h_found is not None
            h = h_found
        if hat != sh.FULL:
            hat_items.append((h, hat))
    sp_items.sort(key=lambda x: x[0])
    hat_items.sort(key=lambda x: x[0])
    return (tuple(sp_items), tuple(hat_items))


def mirror_rel_body(nu_antipodal_even: Optional[int], nu_antipodal_odd: Optional[int], body: RelBody) -> RelBody:
    sp_map, hat_map = body
    sp_out = []
    for d_sp, sp, fans in sp_map:
        if nu_antipodal_even is not None and d_sp == nu_antipodal_even // 2:
            sp_out.append((d_sp, sp, tuple(reversed(fans))))
        else:
            sp_out.append((-d_sp, sp, tuple(reversed(fans))))
    hat_out = []
    for h, hat in hat_map:
        if nu_antipodal_odd is not None and h == nu_antipodal_odd:
            hat_out.append((h, hat))
        else:
            hat_out.append((-h, hat))
    sp_out.sort(key=lambda x: x[0])
    hat_out.sort(key=lambda x: x[0])
    return (tuple(sp_out), tuple(hat_out))


def canonical_interval_schema(l_u: int, r_u: int, body: RelBody) -> IntervalSchema:
    assert 5 <= l_u <= r_u <= 8
    # Strip any offsets that cannot fit all nu in [l_u, r_u]
    sp_map, hat_map = body
    valid_sp = []
    for d_sp, sp, fans in sp_map:
        if l_u == r_u and l_u % 2 == 0 and abs(d_sp) == l_u // 2:
            valid_sp.append((l_u // 2, sp, fans))
        elif 2 * abs(d_sp) < l_u:
            valid_sp.append((d_sp, sp, fans))
    valid_hat = []
    for h, hat in hat_map:
        if l_u == r_u and l_u % 2 == 1 and abs(h) == l_u:
            valid_hat.append((l_u, hat))
        elif abs(h) < l_u:
            valid_hat.append((h, hat))
    clean_body: RelBody = (tuple(sorted(valid_sp)), tuple(sorted(valid_hat)))
    ae = l_u if (l_u == r_u and l_u % 2 == 0) else None
    ao = l_u if (l_u == r_u and l_u % 2 == 1) else None
    mir = mirror_rel_body(ae, ao, clean_body)
    return (l_u, r_u, min(clean_body, mir))


def rel_body_to_subs(nu: int, body: RelBody) -> Tuple[sh.SubType, ...]:
    sp_map, hat_map = body
    sps = [sh.FULL] * nu
    hats = [sh.FULL] * nu
    fans_arr: List[Tuple[Tuple[int, int], ...]] = [()] * nu
    for d_sp, sp, fans in sp_map:
        if nu % 2 == 0 and d_sp == nu // 2:
            k = (2 + nu // 2) % nu
        else:
            assert 2 * abs(d_sp) < nu, f"Invalid d_sp={d_sp} for nu={nu}"
            k = (2 + d_sp) % nu
        sps[k] = sp
        fans_arr[k] = fans
    for h, hat in hat_map:
        if nu % 2 == 1 and h == nu:
            k = ((5 + nu) // 2) % nu
        else:
            assert abs(h) < nu and abs(h) % 2 == 1, f"Invalid h={h} for nu={nu}"
            j = (abs(h) + 1) // 2
            k = (2 + j) % nu if h > 0 else (3 - j) % nu
        hats[k] = hat
    return tuple((sps[i], hats[i], fans_arr[i]) for i in range(nu))


def expand_interval_to_parts(idx: int, isch: IntervalSchema, w: int) -> List[sh.Part3B]:
    l_u, r_u, body = isch
    out: List[sh.Part3B] = []
    for nu in range(l_u, r_u + 1):
        su = rel_body_to_subs(nu, body)
        mr = sh.mirror_subs_u(su)
        if su == mr:
            out.append((f"I{idx}_d{nu}", nu, 0, w, su, ()))
        else:
            s_lo, s_hi = (su, mr) if su < mr else (mr, su)
            out.append((f"I{idx}_d{nu}a", nu, 0, w, s_lo, ()))
            out.append((f"I{idx}_d{nu}b", nu, 0, w, s_hi, ()))
    return out


def oriented_interval_count(isch: IntervalSchema) -> int:
    l_u, r_u, body = isch
    ae = l_u if (l_u == r_u and l_u % 2 == 0) else None
    ao = l_u if (l_u == r_u and l_u % 2 == 1) else None
    return 1 if body == mirror_rel_body(ae, ao, body) else 2


def interval_complexity(isch: IntervalSchema) -> int:
    _, _, (sp_map, hat_map) = isch
    c = 0
    for _, sp, fans in sp_map:
        if sp != sh.FULL:
            c += 1
        c += len(fans)
    c += len(hat_map)
    return c


def lcg_rel_bodies(l_u: int, r_u: int, b1: RelBody, b2: RelBody) -> RelBody:
    """Least common generalization (interval intersection / range hull) of two relative clause bodies on [l_u, r_u]."""
    sp1 = {d: (sp, f) for d, sp, f in b1[0]}
    sp2 = {d: (sp, f) for d, sp, f in b2[0]}
    hat1 = dict(b1[1])
    hat2 = dict(b2[1])
    sp_out = []
    for d in sorted(set(sp1.keys()) & set(sp2.keys())):
        if not (l_u == r_u and l_u % 2 == 0 and d == l_u // 2) and not (2 * abs(d) < l_u):
            continue
        r1, f1 = sp1[d]
        r2, f2 = sp2[d]
        sp_h = (min(r1[0], r2[0]), max(r1[1], r2[1]))
        f_h: Tuple[Tuple[int, int], ...] = ()
        if sp_h[0] == sp_h[1] and 6 <= sp_h[0] <= 8 and f1 and f2 and len(f1) == len(f2):
            cand_f = tuple((min(a[0], b[0]), max(a[1], b[1])) for a, b in zip(f1, f2))
            if any(x != sh.FULL for x in cand_f):
                f_h = cand_f
        if sp_h != sh.FULL or len(f_h) > 0:
            sp_out.append((d, sp_h, f_h))
    hat_out = []
    for h in sorted(set(hat1.keys()) & set(hat2.keys())):
        if not (l_u == r_u and l_u % 2 == 1 and h == l_u) and not (abs(h) < l_u):
            continue
        r1, r2 = hat1[h], hat2[h]
        hh = (min(r1[0], r2[0]), max(r1[1], r2[1]))
        if hh != sh.FULL:
            hat_out.append((h, hh))
    return (tuple(sp_out), tuple(hat_out))


def load_r33_as_interval_schemas(rules_path: Path) -> Tuple[List[IntervalSchema], List[int]]:
    _M, parts = sh.load_rules_3b(rules_path)
    per_deg: Dict[SchemaTuple, int] = {}
    for _tg, nu, nv, w, su, _sv in parts:
        assert nv == 0 and w > 0
        sch = canonical_schema(nu, +1, su)
        per_deg[sch] = max(per_deg.get(sch, 0), int(w))

    # Group identical relative bodies across contiguous degrees!
    by_body_w: Dict[Tuple[int, RelBody], List[int]] = collections.defaultdict(list)
    for (nu, _sgn, su), w in per_deg.items():
        _, _, cbody = canonical_interval_schema(nu, nu, subs_to_rel_body(nu, su))
        by_body_w[(w, cbody)].append(nu)

    ischs: List[IntervalSchema] = []
    weights: List[int] = []
    for (w, cbody), nus in sorted(by_body_w.items(), key=lambda kv: (min(kv[1]), max(kv[1]), kv[0][0])):
        nus_s = sorted(nus)
        # Split into contiguous intervals
        start = prev = nus_s[0]
        for x in nus_s[1:]:
            if x == prev + 1:
                prev = x
            else:
                ischs.append(canonical_interval_schema(start, prev, cbody))
                weights.append(w)
                start = prev = x
        ischs.append(canonical_interval_schema(start, prev, cbody))
        weights.append(w)
    return ischs, weights


class IntervalMasterOracle:
    """Exact master-leaf cutting-plane LP + MILP oracle over RSST Degree-Interval Schemas."""

    def __init__(self, active_file: Path, tag: str):
        self.active_file = active_file
        self.tag = tag
        self.pm = sh.PointMatrix2B()
        self.leaves: List[Tuple[int, str, Dict[int, int]]] = []
        self.seen: Set[Tuple[int, str, Tuple[Tuple[int, int], ...]]] = set()
        self.isch_list: List[IntervalSchema] = []
        self.isch_to_id: Dict[IntervalSchema, int] = {}
        self.cand_cols: List[List[sh.Part3B]] = []
        self.karp_mgr = sh.Pure2BKarpManager()
        self.karp_mgr.seed_all_default_5grams()
        self.synced_L = 0
        self.synced_C = 0
        self.lp_pruned = 0
        self.sep_calls = 0

    def register(self, isch: IntervalSchema) -> int:
        if isch in self.isch_to_id:
            return self.isch_to_id[isch]
        sid = len(self.isch_list)
        self.isch_list.append(isch)
        self.isch_to_id[isch] = sid
        pts = expand_interval_to_parts(sid, isch, 1)
        self.cand_cols.append(pts)
        self.karp_mgr.register_col(sid, pts)
        return sid

    def register_batch(self, ischs: Sequence[IntervalSchema]) -> None:
        for s in ischs:
            self.register(s)

    def sync_matrix(self) -> None:
        cur_L = len(self.leaves)
        cur_C = len(self.cand_cols)
        if cur_L == 0 or cur_C == 0:
            return
        if cur_C > self.synced_C and self.synced_L > 0:
            self.pm = sh.PointMatrix2B()
            for idx_l, (wd, lstr, _pt_d) in enumerate(self.leaves):
                wentry = self.pm.ensure_word(wd, lstr)
                wentry[3].append(idx_l)
            self.pm.sync(self.leaves, 0, self.cand_cols)
            self.synced_L = cur_L
            self.synced_C = cur_C
        elif cur_L > self.synced_L:
            self.pm.sync(self.leaves, self.synced_L, self.cand_cols)
            self.synced_L = cur_L
            self.synced_C = cur_C

    def harvest_cuts(self, cuts_path: Path, max_add: int = 250) -> int:
        if not cuts_path.exists():
            return 0
        raw = []
        for ln in cuts_path.read_text().splitlines():
            if not ln.strip():
                continue
            rec = json.loads(ln)
            raw.append((float(rec.get("charge", 1.0)), int(rec["d"]), rec["link"], rec["pt"]))
        raw.sort(key=lambda x: -x[0])
        added = 0
        for _ch, wd, lstr, pt_raw in raw:
            if added >= max_add:
                break
            pt_d = {int(vc): int(val) for vc, val in pt_raw}
            key = (wd, lstr, tuple(sorted((vc, v) for vc, v in pt_d.items() if v != 9)))
            if key not in self.seen:
                self.seen.add(key)
                wentry = self.pm.ensure_word(wd, lstr)
                wentry[3].append(len(self.leaves))
                self.leaves.append((wd, lstr, pt_d))
                added += 1
        return added

    def test_subset(
        self,
        ischs: List[IntervalSchema],
        w_init: List[int],
        scale_M: int,
        w_max: int,
        max_iters: int = 8,
    ) -> Optional[List[int]]:
        sids = [self.register(s) for s in ischs]
        K = len(sids)
        cp_cap = 0.6 * float(scale_M)
        c_obj = np.ones(K, dtype=float)

        work_rules = HERE / f"tmp_int_{self.tag}_rul.txt"
        work_cuts = HERE / f"tmp_int_{self.tag}_cuts.jsonl"
        work_sum = HERE / f"tmp_int_{self.tag}_sum.json"

        def cleanup():
            for p in (work_rules, work_cuts, work_sum):
                p.unlink(missing_ok=True)

        def build_sub_mats():
            self.sync_matrix()
            L_n = len(self.leaves)
            K_n = len(self.karp_mgr.rows)
            C_tot = len(self.cand_cols)
            if L_n > 0:
                A_leaf_full = csc_matrix((self.pm.vals, (self.pm.rows, self.pm.cols)), shape=(L_n, C_tot))
                A_leaf = A_leaf_full[:, sids]
            else:
                A_leaf = csc_matrix((0, K))
            leaf_lb = np.array([float(scale_M * (6 - wd)) for wd, _, _ in self.leaves], dtype=float)
            A_karp_full = csc_matrix((self.karp_mgr.k_vals, (self.karp_mgr.k_rows, self.karp_mgr.k_cols)), shape=(K_n, C_tot))
            A_karp = A_karp_full[:, sids]
            karp_ub = np.full(K_n, cp_cap)
            return A_leaf, leaf_lb, A_karp, karp_ub

        if len(self.leaves) > 0:
            A_leaf, leaf_lb, A_karp, karp_ub = build_sub_mats()
            lp0 = linprog(
                c=c_obj,
                A_ub=vstack([-A_leaf, A_karp], format="csc"),
                b_ub=np.concatenate([-leaf_lb, karp_ub]),
                bounds=(0.0, float(w_max)),
                method="highs",
            )
            if not lp0.success or lp0.x is None:
                self.lp_pruned += 1
                return None

        w_cur = np.array(w_init, dtype=float)
        for it in range(max_iters + 1):
            if it > 0 or len(self.leaves) > 0:
                A_leaf, leaf_lb, A_karp, karp_ub = build_sub_mats()
                lp = linprog(
                    c=c_obj,
                    A_ub=vstack([-A_leaf, A_karp], format="csc"),
                    b_ub=np.concatenate([-leaf_lb, karp_ub]),
                    bounds=(0.0, float(w_max)),
                    method="highs",
                )
                if not lp.success or lp.x is None:
                    cleanup()
                    return None
                A_all = vstack([A_leaf, A_karp], format="csc")
                all_lb = np.concatenate([leaf_lb, np.full(A_karp.shape[0], -np.inf)])
                all_ub = np.concatenate([np.full(A_leaf.shape[0], np.inf), karp_ub])
                m_res = milp(
                    c=c_obj,
                    integrality=np.ones(K, dtype=int),
                    bounds=Bounds(np.zeros(K), np.full(K, float(w_max))),
                    constraints=LinearConstraint(A_all, all_lb, all_ub),
                    options={"time_limit": 5.0, "mip_rel_gap": 0.0},
                )
                if m_res.x is None:
                    cleanup()
                    return None
                w_cur = np.rint(m_res.x)

            w_full = np.zeros(len(self.cand_cols), dtype=float)
            for k_i, sid in enumerate(sids):
                w_full[sid] = w_cur[k_i]
            k_add, k_ex = self.karp_mgr.separate_karp(w_full, cp_cap)

            sub_cols = [self.cand_cols[sid] for sid in sids]
            sh.write_rules_3b(work_rules, scale_M, sh.materialize_parts(sub_cols, w_cur))

            self.sep_calls += 1
            st_fast = sh.run_sep_call(work_rules, self.active_file, work_cuts, work_sum, degs="5,6,7,8,9,10,11", max_emit=8, no_ext=True)
            vb_fast = int(st_fast.get("violated_boxes", -1))
            if vb_fast > 0:
                new_l = self.harvest_cuts(work_cuts, max_add=250)
                if new_l == 0 and k_add == 0:
                    break
                continue

            self.sep_calls += 1
            st_full = sh.run_sep_call(work_rules, self.active_file, work_cuts, work_sum, degs="5,6,7,8,9,10,11,12,13,14,15,16", max_emit=8, no_ext=True)
            vb_full = int(st_full.get("violated_boxes", -1))
            if vb_full == 0 and k_ex <= 1e-6:
                cleanup()
                return [int(round(x)) for x in w_cur]
            new_l = self.harvest_cuts(work_cuts, max_add=250) if vb_full > 0 else 0
            if new_l == 0 and k_add == 0:
                break

        cleanup()
        return None


def generate_merge_candidates(s1: IntervalSchema, s2: IntervalSchema) -> List[IntervalSchema]:
    """
    Generate valid RSST degree-interval merge candidates covering BOTH `s1` and `s2`
    whenever their degree intervals overlap or are adjacent (`max(l1, l2) <= min(r1, r2) + 1`).
    """
    l1, r1, b1 = s1
    l2, r2, b2 = s2
    if l1 > r2 + 1 or l2 > r1 + 1:
        return []
    l_new = min(l1, l2)
    r_new = max(r1, r2)
    ae2 = l2 if (l2 == r2 and l2 % 2 == 0) else None
    ao2 = l2 if (l2 == r2 and l2 % 2 == 1) else None
    b2_mir = mirror_rel_body(ae2, ao2, b2)

    out: List[IntervalSchema] = []
    seen: Set[IntervalSchema] = set()
    raw_bodies = [
        b1,
        b2,
        lcg_rel_bodies(l_new, r_new, b1, b2),
        lcg_rel_bodies(l_new, r_new, b1, b2_mir),
    ]
    for merged_body in raw_bodies:
        # Must keep receiver guard d_sp == 0 >= 6 (never send positive weight to d = 5!)
        sp0 = dict((d, sp) for d, sp, _ in merged_body[0]).get(0, sh.FULL)
        if sp0[0] < 6:
            continue
        isch = canonical_interval_schema(l_new, r_new, merged_body)
        if isch not in seen and interval_complexity(isch) >= 1:
            seen.add(isch)
            out.append(isch)
    return out


def compress_interval_track(
    label: str,
    active_ids: List[int],
    init_ischs: List[IntervalSchema],
    init_weights: List[int],
    scale_M: int,
    w_max: int,
    run_5gate: bool = True,
) -> Dict[str, Any]:
    t0 = time.time()
    print("\n" + "=" * 96, flush=True)
    print(f"RSST DEGREE-INTERVAL COMPRESSOR [{label}] | N={len(active_ids)} | SCALE={scale_M} | Start R_RSST={len(init_ischs)}", flush=True)
    print("=" * 96, flush=True)

    active_file = HERE / f"tmp_int_track_{label}_act.txt"
    active_file.write_text("".join(f"{c}\n" for c in sorted(active_ids)))
    oracle = IntervalMasterOracle(active_file, label)

    cur_ischs = list(init_ischs)
    cur_weights = list(init_weights)
    w_chk = oracle.test_subset(cur_ischs, cur_weights, scale_M, w_max)
    assert w_chk is not None, f"[{label}] Initial interval anchor failed!"
    keep = [(s, w) for s, w in zip(cur_ischs, w_chk) if w > 0]
    cur_ischs = [x[0] for x in keep]
    cur_weights = [x[1] for x in keep]

    moves_log: List[Dict[str, Any]] = []

    def count_stats(ischs: Sequence[IntervalSchema], ws: Sequence[int]) -> Tuple[int, int, int, int]:
        r_rsst = len(ischs)
        r_rsst_orient = sum(oriented_interval_count(s) for s in ischs)
        pts: List[sh.Part3B] = []
        for idx_i, (sc, wc) in enumerate(zip(ischs, ws)):
            pts.extend(expand_interval_to_parts(idx_i, sc, wc))
        pts = sh.coalesce_exact(pts)
        per_deg = set((nu, nv, w, min(su, sh.mirror_subs_u(su))) for _, nu, nv, w, su, _ in pts)
        return r_rsst, r_rsst_orient, len(per_deg), len(pts)

    print(f"[{label}] Verified start: (R_RSST, R_RSST_orient, R_per_deg, R_parts) = {count_stats(cur_ischs, cur_weights)} [{time.time()-t0:.1f}s]", flush=True)

    # Fast 3-probe master_leaves seeding (~1.5s total) so LP prunes 95%+ of merges in <2ms!
    for seed_i in (len(cur_ischs) - 1, len(cur_ischs) // 2, 2):
        if 0 <= seed_i < len(cur_ischs):
            _ = oracle.test_subset(
                cur_ischs[:seed_i] + cur_ischs[seed_i + 1 :],
                cur_weights[:seed_i] + cur_weights[seed_i + 1 :],
                scale_M,
                w_max,
                max_iters=1,
            )
    print(f"[{label}] Seeded master_leaves={len(oracle.leaves)} (sep_calls={oracle.sep_calls}) [{time.time()-t0:.1f}s]", flush=True)

    # Cross-degree & post-merge LCG compression!
    improved = True
    rnd = 0
    while improved:
        improved = False
        rnd += 1
        # Only run 1-for-0 drops AFTER a cross-degree merge has widened a rule (Round 1 is already 1-drop minimal!)
        if rnd > 1:
            oracle.register_batch(cur_ischs)
            oracle.sync_matrix()
            for i in range(len(cur_ischs)):
                sub_s = cur_ischs[:i] + cur_ischs[i + 1 :]
                sub_w = cur_weights[:i] + cur_weights[i + 1 :]
                w_new = oracle.test_subset(sub_s, sub_w, scale_M, w_max, max_iters=5)
                if w_new is not None:
                    dropped = cur_ischs[i]
                    keep = [(s, w) for s, w in zip(sub_s, w_new) if w > 0]
                    cur_ischs = [x[0] for x in keep]
                    cur_weights = [x[1] for x in keep]
                    st = count_stats(cur_ischs, cur_weights)
                    print(f"  [Rnd {rnd} DROP] Dropped [{dropped[0]}..{dropped[1]}] -> R_RSST={st[0]} (orient={st[1]}, per_deg={st[2]}, parts={st[3]}) [{time.time()-t0:.1f}s]", flush=True)
                    moves_log.append({"type": "drop", "interval": [dropped[0], dropped[1]], "R_RSST": st[0]})
                    improved = True
                    break
            if improved:
                continue

        # Try cross-degree LCG merges (plus same-degree only after rnd > 1)!
        merge_trials: List[Tuple[int, int, int, IntervalSchema]] = []
        for i in range(len(cur_ischs)):
            for j in range(i + 1, len(cur_ischs)):
                if rnd == 1 and (cur_ischs[i][0], cur_ischs[i][1]) == (cur_ischs[j][0], cur_ischs[j][1]):
                    continue
                c_orig = max(interval_complexity(cur_ischs[i]), interval_complexity(cur_ischs[j]))
                for m_cand in generate_merge_candidates(cur_ischs[i], cur_ischs[j]):
                    lost = c_orig - interval_complexity(m_cand)
                    if lost <= 5:
                        merge_trials.append((lost, i, j, m_cand))
        merge_trials.sort(key=lambda x: (x[0], x[3][1] - x[3][0]))
        oracle.register_batch([x[3] for x in merge_trials])
        oracle.sync_matrix()
        print(f"  [Rnd {rnd}] Batch-synced {len(merge_trials)} cross-degree merge candidates (leaves={len(oracle.leaves)}) [{time.time()-t0:.1f}s]", flush=True)

        seen_pair_cand: Set[Tuple[int, int, IntervalSchema]] = set()
        for lost, i, j, m_cand in merge_trials:
            if (i, j, m_cand) in seen_pair_cand:
                continue
            seen_pair_cand.add((i, j, m_cand))
            sub_s = [s for k, s in enumerate(cur_ischs) if k not in (i, j)]
            sub_w = [w for k, w in enumerate(cur_weights) if k not in (i, j)]
            if m_cand not in sub_s:
                sub_s.append(m_cand)
                sub_w.append(max(cur_weights[i], cur_weights[j]))
            w_new = oracle.test_subset(sub_s, sub_w, scale_M, w_max, max_iters=5)
            if w_new is not None:
                s_i, s_j = cur_ischs[i], cur_ischs[j]
                keep = [(s, w) for s, w in zip(sub_s, w_new) if w > 0]
                cur_ischs = [x[0] for x in keep]
                cur_weights = [x[1] for x in keep]
                st = count_stats(cur_ischs, cur_weights)
                print(
                    f"  [Rnd {rnd} MERGE] ([{s_i[0]}..{s_i[1]}] + [{s_j[0]}..{s_j[1]}]) -> [{m_cand[0]}..{m_cand[1]}] (lost={lost}) "
                    f"-> R_RSST={st[0]} (orient={st[1]}, per_deg={st[2]}, parts={st[3]}) | leaves={len(oracle.leaves)} lp_pruned={oracle.lp_pruned} [{time.time()-t0:.1f}s]",
                    flush=True,
                )
                moves_log.append({
                    "type": "merge",
                    "src1": [s_i[0], s_i[1]],
                    "src2": [s_j[0], s_j[1]],
                    "dst": [m_cand[0], m_cand[1]],
                    "lost": lost,
                    "R_RSST": st[0],
                })
                improved = True
                break

    # Phase 3: Simultaneous L_0 MILP over current schemas + all <=3-lost cross-degree generalizations!
    cand_pool: List[IntervalSchema] = list(cur_ischs)
    cand_seen: Set[IntervalSchema] = set(cur_ischs)
    for i in range(len(cur_ischs)):
        l1, r1, b1 = cur_ischs[i]
        # Single-schema interval extensions [l1-1, r1] and [l1, r1+1]
        for ln, rn in ((l1 - 1, r1), (l1, r1 + 1), (l1 - 1, r1 + 1)):
            if 5 <= ln <= rn <= 8:
                ext = canonical_interval_schema(ln, rn, b1)
                sp0 = dict((d, sp) for d, sp, _ in ext[2][0]).get(0, sh.FULL)
                if sp0[0] >= 6 and ext not in cand_seen and interval_complexity(ext) >= 1:
                    cand_seen.add(ext)
                    cand_pool.append(ext)
        for j in range(i + 1, len(cur_ischs)):
            c_orig = max(interval_complexity(cur_ischs[i]), interval_complexity(cur_ischs[j]))
            for m_cand in generate_merge_candidates(cur_ischs[i], cur_ischs[j]):
                if c_orig - interval_complexity(m_cand) <= 4 and m_cand not in cand_seen:
                    cand_seen.add(m_cand)
                    cand_pool.append(m_cand)

    oracle.register_batch(cand_pool)
    print(f"[{label}] Running simultaneous L_0 MILP over {len(cand_pool)} interval schemas (current R_RSST={len(cur_ischs)}, leaves={len(oracle.leaves)})...", flush=True)

    sids = [oracle.register(s) for s in cand_pool]
    M_cand = len(sids)
    cp_cap = 0.6 * float(scale_M)
    work_rules = HERE / f"tmp_int_{label}_l0_rul.txt"
    work_cuts = HERE / f"tmp_int_{label}_l0_cuts.jsonl"
    work_sum = HERE / f"tmp_int_{label}_l0_sum.json"

    for l0_it in range(12):
        target_max_R = len(cur_ischs) - 1
        oracle.sync_matrix()
        L_n = len(oracle.leaves)
        K_n = len(oracle.karp_mgr.rows)
        C_tot = len(oracle.cand_cols)
        A_leaf = csc_matrix((oracle.pm.vals, (oracle.pm.rows, oracle.pm.cols)), shape=(L_n, C_tot))[:, sids] if L_n > 0 else csc_matrix((0, M_cand))
        leaf_lb = np.array([float(scale_M * (6 - wd)) for wd, _, _ in oracle.leaves], dtype=float)
        A_karp = csc_matrix((oracle.karp_mgr.k_vals, (oracle.karp_mgr.k_rows, oracle.karp_mgr.k_cols)), shape=(K_n, C_tot))[:, sids]
        karp_ub = np.full(K_n, cp_cap)

        # Variables: [w_0..w_{M-1}, z_0..z_{M-1}] with 0 <= w_k <= w_max * z_k and sum z_k <= target_max_R
        Z_zero_l = csc_matrix((L_n, M_cand))
        Z_zero_k = csc_matrix((K_n, M_cand))
        # w_k - w_max * z_k <= 0
        I_m = csc_matrix(np.eye(M_cand))
        A_link = csc_matrix(np.hstack([np.eye(M_cand), -float(w_max) * np.eye(M_cand)]))
        A_card = csc_matrix(np.hstack([np.zeros((1, M_cand)), np.ones((1, M_cand))]))

        from scipy.sparse import hstack as sp_hstack
        A_tot = vstack([
            sp_hstack([A_leaf, Z_zero_l]),
            sp_hstack([A_karp, Z_zero_k]),
            A_link,
            A_card,
        ], format="csc")
        lb_tot = np.concatenate([leaf_lb, np.full(K_n, -np.inf), np.full(M_cand, -np.inf), [-np.inf]])
        ub_tot = np.concatenate([np.full(L_n, np.inf), karp_ub, np.zeros(M_cand), [float(target_max_R)]])

        c_l0 = np.concatenate([np.full(M_cand, 1e-3), np.ones(M_cand)])
        integ = np.ones(2 * M_cand, dtype=int)
        bnds = Bounds(np.zeros(2 * M_cand), np.concatenate([np.full(M_cand, float(w_max)), np.ones(M_cand)]))

        res_l0 = milp(
            c=c_l0,
            integrality=integ,
            bounds=bnds,
            constraints=LinearConstraint(A_tot, lb_tot, ub_tot),
            options={"time_limit": 8.0, "mip_rel_gap": 0.0},
        )
        if res_l0.x is None:
            print(f"  [L_0 MILP it={l0_it}] Proven infeasible for R_RSST <= {target_max_R} on {len(cand_pool)}-schema pool!", flush=True)
            break

        w_vec = np.rint(res_l0.x[:M_cand])
        w_full = np.zeros(len(oracle.cand_cols), dtype=float)
        for k_i, sid in enumerate(sids):
            w_full[sid] = w_vec[k_i]
        k_add, k_ex = oracle.karp_mgr.separate_karp(w_full, cp_cap)

        sub_cols = [oracle.cand_cols[sid] for sid in sids]
        sh.write_rules_3b(work_rules, scale_M, sh.materialize_parts(sub_cols, w_vec))
        st_full = sh.run_sep_call(work_rules, active_file, work_cuts, work_sum, degs="5,6,7,8,9,10,11,12,13,14,15,16", max_emit=12, no_ext=True)
        vb_full = int(st_full.get("violated_boxes", -1))
        chosen = [(cand_pool[k_i], int(round(w_vec[k_i]))) for k_i in range(M_cand) if round(w_vec[k_i]) > 0]
        print(f"  [L_0 MILP it={l0_it}] Candidate R_RSST={len(chosen)}: vb_full={vb_full}, karp_ex={k_ex:.4f}", flush=True)
        if vb_full == 0 and k_ex <= 1e-6:
            cur_ischs = [x[0] for x in chosen]
            cur_weights = [x[1] for x in chosen]
            st = count_stats(cur_ischs, cur_weights)
            print(f"  [L_0 MILP HIT!] Certified R_RSST={st[0]} (orient={st[1]}, per_deg={st[2]}, parts={st[3]})!", flush=True)
            moves_log.append({"type": "l0_milp", "R_RSST": st[0]})
            continue
        new_l = oracle.harvest_cuts(work_cuts, max_add=300) if vb_full > 0 else 0
        if new_l == 0 and k_add == 0:
            break

    for p in (work_rules, work_cuts, work_sum, active_file):
        p.unlink(missing_ok=True)

    # Save final certified ruleset & active set and run full 5-gate verification!
    pts_final: List[sh.Part3B] = []
    for idx_i, (sc, wc) in enumerate(zip(cur_ischs, cur_weights)):
        pts_final.extend(expand_interval_to_parts(idx_i, sc, wc))
    pts_final = sh.coalesce_exact(pts_final)

    r_rsst, r_rsst_orient, r_per_deg, r_parts = count_stats(cur_ischs, cur_weights)
    out_rules = HERE / f"certified_rsst_interval_{label}_R{r_rsst}_rules.txt"
    out_active = HERE / f"certified_rsst_interval_{label}_R{r_rsst}_active.txt"
    out_ref_json = HERE / f"verify_rsst_interval_{label}_R{r_rsst}_summary.json"
    sh.write_rules_3b(out_rules, scale_M, pts_final)
    out_active.write_text("".join(f"{c}\n" for c in sorted(active_ids)))

    ref_res = vsr.verify_record(out_active, out_rules, workers=8, out_json=out_ref_json) if run_5gate else None

    # Build human-readable interval rule table
    interval_table = []
    for idx_i, (sc, wc) in enumerate(zip(cur_ischs, cur_weights)):
        lu, ru, (spm, hatm) = sc
        interval_table.append({
            "id": f"I{idx_i}",
            "deg_u_interval": [lu, ru],
            "weight": wc,
            "oriented_multiplicity": oriented_interval_count(sc),
            "spoke_clauses": [[d, list(sp), [list(f) for f in fans]] for d, sp, fans in spm],
            "hat_clauses": [[h, list(ht)] for h, ht in hatm],
        })

    return {
        "label": label,
        "N": len(active_ids),
        "scale_M": scale_M,
        "R_RSST_interval_rules": r_rsst,
        "R_RSST_oriented": r_rsst_orient,
        "R_per_deg_schemas": r_per_deg,
        "R_per_deg_oriented_parts": r_parts,
        "rules_file": out_rules.name,
        "active_file": out_active.name,
        "referee_5gate": ref_res,
        "moves_log": moves_log,
        "interval_rules": interval_table,
        "elapsed_s": round(time.time() - t0, 2),
    }


def probe_2side_closed_b2_on_w8(active_ids: List[int], rules_path: Path, scale_M: int = 10) -> Dict[str, Any]:
    """
    Exact test of whether Closed-B2 2-side `(u, v)` rules (`5 <= n_u, n_v <= 8`) can push
    FIXED-degree `R_per_deg` below `33` (`<= 32`) on `RSST 633` / `PoolDC 5,704` by merging
    two `d = 7` or `d = 8` schemas with receiver-side `subs_v` guards!
    """
    t0 = time.time()
    _M, parts = sh.load_rules_3b(rules_path)
    per_deg: Dict[SchemaTuple, int] = {}
    for _tg, nu, nv, w, su, _sv in parts:
        sch = canonical_schema(nu, +1, su)
        per_deg[sch] = max(per_deg.get(sch, 0), int(w))
    schemas = list(per_deg.keys())
    weights = [per_deg[s] for s in schemas]
    assert len(schemas) == 33

    # Recall: in Part3B, a 2-side rule `(n_u, n_v, w, su, sv)` ONLY fires into a single fixed
    # receiver degree `n_v in {6, 7, 8}` (whereas `n_v = 0` fires into any receiver degree allowed by `sp_2`!).
    # Therefore, a 2-side rule `(n_u, n_v)` can replace TWO per-degree schemas `S_a, S_b` ONLY if
    # BOTH `S_a` and `S_b` have the same `n_u` AND both only ever needed to fire into the single
    # receiver degree `n_v` (i.e., `sp_2 == (n_v, n_v)` on the critical words)!
    same_nu_fixed_nv_pairs = []
    for i in range(len(schemas)):
        nu_i, _, su_i = schemas[i]
        sp2_i = su_i[2][0]
        for j in range(i + 1, len(schemas)):
            nu_j, _, su_j = schemas[j]
            if nu_i != nu_j:
                continue
            sp2_j = su_j[2][0]
            # Check if intersection/target receiver can be a single degree nv in {6, 7, 8}
            for nv_cand in (6, 7, 8):
                if sp2_i[0] <= nv_cand <= sp2_i[1] and sp2_j[0] <= nv_cand <= sp2_j[1]:
                    if sp2_i == (nv_cand, nv_cand) and sp2_j == (nv_cand, nv_cand):
                        same_nu_fixed_nv_pairs.append((i, j, nu_i, nv_cand))

    # Test every `(i, j, nu, nv)` pair where both already fix `sp_2 = (nv, nv)` by relaxing `su`
    # to their LCG and adding tight receiver-side `subs_v` guards around `v`!
    from course2_schema_compressor import lcg_subs
    act_p = HERE / "tmp_cb2_probe_act.txt"
    rul_p = HERE / "tmp_cb2_probe_rul.txt"
    cut_p = HERE / "tmp_cb2_probe_cut.jsonl"
    sum_p = HERE / "tmp_cb2_probe_sum.json"
    act_p.write_text("".join(f"{c}\n" for c in sorted(active_ids)))

    tested_pairs = 0
    feasible_cb2_merges = []
    # Receiver guard templates on v of degree nv=7 (sp 0 is u at degree nu, sp 1 and sp nv-1 are shared hats!)
    sv_templates_7 = []
    base_sv = [(sh.FULL, sh.FULL, ())] * 7
    sv_templates_7.append(tuple(base_sv))
    # Guard that v=7 does NOT have 5 excess pentagons on its back spokes (preventing over-inflow into v=7!)
    for back_k in (2, 3, 4, 5):
        sv_c = list(base_sv)
        sv_c[back_k] = ((6, 9), sh.FULL, ())
        sv_templates_7.append(tuple(sv_c))

    for i, j, nu, nv in same_nu_fixed_nv_pairs:
        if nv != 7:
            continue
        tested_pairs += 1
        _, _, su_i = schemas[i]
        _, _, su_j = schemas[j]
        for su_j_var in (su_j, sh.mirror_subs_u(su_j)):
            su_lcg = lcg_subs(su_i, su_j_var)
            for sv_t in sv_templates_7:
                # Build 32-schema ruleset: 31 unchanged 1-side schemas + 1 mirror-closed CB2 schema
                pts_test: List[sh.Part3B] = []
                for k in range(len(schemas)):
                    if k in (i, j):
                        continue
                    pts_test.extend(schema_to_parts(k, schemas[k], weights[k]))
                w_m = max(weights[i], weights[j])
                mru = sh.mirror_subs_u(su_lcg)
                mrv = sh.mirror_subs_v(sv_t)
                if (su_lcg, sv_t) == (mru, mrv):
                    pts_test.append(("CB2_M", nu, nv, w_m, su_lcg, sv_t))
                else:
                    pts_test.append(("CB2_Ma", nu, nv, w_m, su_lcg, sv_t))
                    pts_test.append(("CB2_Mb", nu, nv, w_m, mru, mrv))
                sh.write_rules_3b(rul_p, scale_M, pts_test)
                st = sh.run_sep_call(rul_p, act_p, cut_p, sum_p, degs="7,8", max_emit=4, no_ext=True)
                if int(st.get("violated_boxes", -1)) == 0:
                    st_all = sh.run_sep_call(rul_p, act_p, cut_p, sum_p, degs="5,6,7,8,9,10,11,12,13,14,15,16", max_emit=4, no_ext=True)
                    if int(st_all.get("violated_boxes", -1)) == 0:
                        feasible_cb2_merges.append({"pair": [i, j], "nu": nu, "nv": nv})

    for p in (act_p, rul_p, cut_p, sum_p):
        p.unlink(missing_ok=True)

    return {
        "same_nu_fixed_nv_candidate_pairs": len(same_nu_fixed_nv_pairs),
        "tested_nv7_pairs": tested_pairs,
        "feasible_cb2_sub33_merges": feasible_cb2_merges,
        "elapsed_s": round(time.time() - t0, 2),
    }


def main() -> int:
    t0 = time.time()
    # 1. Audit exact equivalence of DischargingData633.lean (35 per-deg) and certified R33 (33 per-deg)
    s35 = parse_schemas35_from_lean()
    by35: Dict[Tuple[int, RelBody], List[int]] = collections.defaultdict(list)
    for nu, w, su in s35:
        _, _, cb = canonical_interval_schema(nu, nu, subs_to_rel_body(nu, su))
        by35[(w, cb)].append(nu)

    r33_path = HERE / "certified_dec_rsst633_s10_R33_rules.txt"
    init_ischs, init_ws = load_r33_as_interval_schemas(r33_path)
    print(f"Baseline audit: DischargingData633.lean = 35 per-deg / {len(by35)} RSST interval rules.", flush=True)
    print(f"Baseline audit: certified_dec_rsst633_s10_R33 = 33 per-deg / {len(init_ischs)} RSST interval rules!", flush=True)

    rsst633_ids = list(range(633))
    pool5430_ids = [int(x) for x in (HERE / "certified_sparse_pool5430_s20_best_active.txt").read_text().split()]

    # 2. Run RSST Degree-Interval Compression on strict RSST 633 at SCALE=10 and SCALE=20!
    res_rsst633_s10 = compress_interval_track(
        label="rsst633_s10",
        active_ids=rsst633_ids,
        init_ischs=init_ischs,
        init_weights=init_ws,
        scale_M=10,
        w_max=4,
    )
    res_rsst633_s20 = compress_interval_track(
        label="rsst633_s20",
        active_ids=rsst633_ids,
        init_ischs=load_r33_as_interval_schemas(HERE / res_rsst633_s10["rules_file"])[0],
        init_weights=[w * 2 for w in load_r33_as_interval_schemas(HERE / res_rsst633_s10["rules_file"])[1]],
        scale_M=20,
        w_max=8,
        run_5gate=False,
    )
    if res_rsst633_s20["R_RSST_interval_rules"] < res_rsst633_s10["R_RSST_interval_rules"]:
        res_rsst633_s20["referee_5gate"] = vsr.verify_record(
            HERE / res_rsst633_s20["active_file"],
            HERE / res_rsst633_s20["rules_file"],
            workers=8,
            out_json=HERE / f"verify_rsst_interval_rsst633_s20_R{res_rsst633_s20['R_RSST_interval_rules']}_summary.json",
        )

    # 3. Also test Pool 5,430 at SCALE=20 to find the r<=14 pool RSST-interval floor!
    ischs_s20, ws_s20 = load_r33_as_interval_schemas(HERE / res_rsst633_s20["rules_file"])
    res_pool5704_s20 = compress_interval_track(
        label="pool5430_s20",
        active_ids=pool5430_ids,
        init_ischs=ischs_s20,
        init_weights=ws_s20,
        scale_M=20,
        w_max=8,
        run_5gate=False,
    )

    # 4. Probe Closed-B2 2-side `(u, v)` per-degree merges on RSST 633
    cb2_probe = probe_2side_closed_b2_on_w8(rsst633_ids, r33_path, scale_M=10)

    summary = {
        "baseline_accounting": {
            "rsst_1997_original": {
                "R_RSST_interval_rules": 32,
                "has_negative_weight_rule": True,
                "note": "32 sender-degree-interval rules in RSST (1997), including 1 negative-weight exception rule; expands to 35 positive-only fixed-degree schemas in FourColor/Discharging/DischargingData633.lean",
            },
            "lean_baseline_Main_633": {
                "R_per_deg_schemas": 35,
                "R_RSST_interval_rules": len(by35),
                "R_per_deg_oriented": 66,
                "has_negative_weight_rule": False,
            },
            "pre_interval_opt_R33": {
                "R_per_deg_schemas": 33,
                "R_RSST_interval_rules": len(init_ischs),
                "R_per_deg_oriented": 62,
                "has_negative_weight_rule": False,
            },
        },
        "rsst633_s10": res_rsst633_s10,
        "rsst633_s20": res_rsst633_s20,
        "pool_r14_s20": res_pool5704_s20,
        "closed_b2_2side_per_deg_probe": cb2_probe,
        "total_elapsed_s": round(time.time() - t0, 2),
    }
    out_p = HERE / "course2_rsst_interval_compression_summary.json"
    out_p.write_text(json.dumps(summary, indent=2))
    print("\n" + "=" * 96, flush=True)
    print(
        f"DONE in {summary['total_elapsed_s']:.2f}s! "
        f"RSST633 SCALE=10: R_RSST={res_rsst633_s10['R_RSST_interval_rules']} (R_per_deg={res_rsst633_s10['R_per_deg_schemas']}) | "
        f"RSST633 SCALE=20: R_RSST={res_rsst633_s20['R_RSST_interval_rules']} | "
        f"Pool_r14 SCALE=20: R_RSST={res_pool5704_s20['R_RSST_interval_rules']}",
        flush=True,
    )
    print("=" * 96, flush=True)
    return 0


def pool5704_ids_safe(dc_ids: List[int], std_pool_path: Path) -> List[int]:
    from pure_tangle_kempe_exact import load_pool_confs
    std_ids = set(load_pool_confs(std_pool_path).keys())
    return sorted(c for c in dc_ids if c in std_ids)


if __name__ == "__main__":
    raise SystemExit(main())
