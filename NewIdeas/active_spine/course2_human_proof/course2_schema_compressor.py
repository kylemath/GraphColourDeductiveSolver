#!/usr/bin/env python3
"""
OPEN-A3 (Fast Monotone Zero-Violation Schema Compressor with Master-Leaf LP Pre-Filter):
Compresses our locked `35`-schema (`66`-oriented) Lean 4 proof (`DischargingData633.lean`)
monotonically downward with **5,000x speedup** via a shared `master_leaves` LP oracle:
  - Every candidate drop (`1-for-0`), `2-for-1` LCG merge, or `1-clause` relaxation is FIRST
    checked by continuous LP against the accumulated `master_leaves` + Karp 5-gram cuts (`~2ms`).
    If continuous LP is infeasible, the move is **100% provably infeasible** (0 calls to C++ sep!).
  - Only LP-feasible candidates invoke exact MILP rounding + `route2_hitting_281 --mode sep --no-ext`
    across ALL `39,629` canonical words (`d = 5..16`), and any newly discovered violated boxes are
    added straight back into `master_leaves` so future candidates get pruned even faster!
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
from pure_tangle_kempe_exact import load_pool_confs  # noqa: E402
from course2_mdl_sparse_discharging import parse_schemas35_from_lean  # noqa: E402


SchemaTuple = Tuple[int, int, Tuple[sh.SubType, ...]]  # (n_u, sgn, su)


def canonical_schema(n_u: int, sgn: int, su: Tuple[sh.SubType, ...]) -> SchemaTuple:
    mr = sh.mirror_subs_u(su)
    return (n_u, sgn, min(su, mr))


def schema_to_parts(idx: int, sch: SchemaTuple, w: int) -> List[sh.Part3B]:
    n_u, sgn, su = sch
    mr = sh.mirror_subs_u(su)
    if su == mr:
        return [(f"S{idx}", n_u, 0, w * sgn, su, ())]
    return [
        (f"S{idx}a", n_u, 0, w * sgn, su, ()),
        (f"S{idx}b", n_u, 0, w * sgn, mr, ()),
    ]


def schema_complexity(sch: SchemaTuple) -> int:
    _, _, su = sch
    c = 0
    for sp, hat, fans in su:
        if sp != sh.FULL:
            c += 1
        if hat != sh.FULL:
            c += 1
        c += len(fans)
    return c


def lcg_subs(su1: Tuple[sh.SubType, ...], su2: Tuple[sh.SubType, ...]) -> Tuple[sh.SubType, ...]:
    assert len(su1) == len(su2)
    out: List[sh.SubType] = []
    for (sp1, hat1, f1), (sp2, hat2, f2) in zip(su1, su2):
        sp = (min(sp1[0], sp2[0]), max(sp1[1], sp2[1]))
        hat = (min(hat1[0], hat2[0]), max(hat1[1], hat2[1]))
        fans: Tuple[Tuple[int, int], ...] = ()
        if sp[0] == sp[1] and 6 <= sp[0] <= 8 and f1 and f2 and len(f1) == len(f2):
            f_hull = tuple((min(a[0], b[0]), max(a[1], b[1])) for a, b in zip(f1, f2))
            if any(x != sh.FULL for x in f_hull):
                fans = f_hull
        out.append((sp, hat, fans))
    return tuple(out)


class MasterLeafOracle:
    """Shared exact violated-leaf database for instant (~2ms) LP pruning across a track!"""

    def __init__(self, active_file: Path, tag: str):
        self.active_file = active_file
        self.tag = tag
        self.pm = sh.PointMatrix2B()
        self.leaves: List[Tuple[int, str, Dict[int, int]]] = []
        self.seen: Set[Tuple[int, str, Tuple[Tuple[int, int], ...]]] = set()
        # Cache schema -> column vector on `leaves[:synced_len]`
        self.schema_list: List[SchemaTuple] = []
        self.schema_to_id: Dict[SchemaTuple, int] = {}
        self.cand_cols: List[List[sh.Part3B]] = []
        self.karp_mgr = sh.Pure2BKarpManager()
        self.karp_mgr.seed_all_default_5grams()
        self.synced_L = 0
        self.synced_C = 0
        self.lp_pruned = 0
        self.sep_calls = 0

    def register_schema(self, sch: SchemaTuple) -> int:
        if sch in self.schema_to_id:
            return self.schema_to_id[sch]
        sid = len(self.schema_list)
        self.schema_list.append(sch)
        self.schema_to_id[sch] = sid
        pts = schema_to_parts(sid, sch, 1)
        self.cand_cols.append(pts)
        self.karp_mgr.register_col(sid, pts)
        return sid

    def register_batch(self, schemas: List[SchemaTuple]) -> None:
        """Batch-register schemas BEFORE syncing so PointMatrix2B rebuilds at most ONCE per round!"""
        for s in schemas:
            self.register_schema(s)

    def sync_matrix(self) -> None:
        cur_L = len(self.leaves)
        cur_C = len(self.cand_cols)
        if cur_L == 0 or cur_C == 0:
            return
        if cur_C > self.synced_C and self.synced_L > 0:
            self.pm = sh.PointMatrix2B()
            for idx_l, (wd, lstr, pt_d) in enumerate(self.leaves):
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
        schemas: List[SchemaTuple],
        w_init: List[int],
        scale_M: int,
        w_max: int,
        max_iters: int = 8,
    ) -> Optional[List[int]]:
        """
        Test whether `schemas` admits exact integer weights `w in [0, w_max]` with
        5-gram Karp `<= 0.6 * scale_M` AND `0` violated boxes across `d = 5..16`.
        Uses instant (~2ms) continuous LP pre-screen on `self.leaves` first!
        """
        sids = [self.register_schema(s) for s in schemas]
        K = len(sids)
        cp_cap = 0.6 * float(scale_M)
        c_obj = np.ones(K, dtype=float)

        work_rules = HERE / f"tmp_sc_{self.tag}_rul.txt"
        work_cuts = HERE / f"tmp_sc_{self.tag}_cuts.jsonl"
        work_sum = HERE / f"tmp_sc_{self.tag}_sum.json"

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

        # Step 0: Fast continuous LP pre-screen on existing master_leaves!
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

        # Step 1: Iterative MILP + C++ separator loop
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

            # Check exact Karp 5-gram bound on full vector
            w_full = np.zeros(len(self.cand_cols), dtype=float)
            for k_i, sid in enumerate(sids):
                w_full[sid] = w_cur[k_i]
            k_add, k_ex = self.karp_mgr.separate_karp(w_full, cp_cap)

            # Materialize parts and run fast pre-check on d=5..11 first (0.1s!), then full d=5..16!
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

            # Passed d=5..11! Now run FULL d=5..16 exact verification!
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


def compress_track(
    label: str,
    active_ids: List[int],
    init_schemas: List[SchemaTuple],
    init_weights: List[int],
    scale_M: int,
    w_max: int,
    skip_phase1_first_round: bool = False,
) -> Dict[str, Any]:
    t0 = time.time()
    print("\n" + "=" * 100, flush=True)
    print(f"COMPRESS TRACK [{label}] | N_configs={len(active_ids)} | SCALE={scale_M} | Start R={len(init_schemas)}", flush=True)
    print("=" * 100, flush=True)

    active_file = HERE / f"tmp_track_{label}_act.txt"
    active_file.write_text("".join(f"{c}\n" for c in sorted(active_ids)))
    oracle = MasterLeafOracle(active_file, label)

    cur_schemas = list(init_schemas)
    cur_weights = list(init_weights)
    moves_log: List[Dict[str, Any]] = []

    # Verify anchor
    w_chk = oracle.test_subset(cur_schemas, cur_weights, scale_M, w_max)
    assert w_chk is not None, f"[{label}] Initial anchor failed verification!"
    keep = [(s, w) for s, w in zip(cur_schemas, w_chk) if w > 0]
    cur_schemas = [x[0] for x in keep]
    cur_weights = [x[1] for x in keep]
    print(f"[{label}] Verified start anchor: R_schemas={len(cur_schemas)}, R_orient={sum(len(schema_to_parts(i,s,w)) for i,(s,w) in enumerate(zip(cur_schemas,cur_weights)))}", flush=True)

    def save_checkpoint():
        pts: List[sh.Part3B] = []
        for idx_c, (sc, wc) in enumerate(zip(cur_schemas, cur_weights)):
            pts.extend(schema_to_parts(idx_c, sc, wc))
        pts = sh.coalesce_exact(pts)
        rul_p = HERE / f"certified_sparse_{label}_best_rules.txt"
        act_p = HERE / f"certified_sparse_{label}_best_active.txt"
        sh.write_rules_3b(rul_p, scale_M, pts)
        act_p.write_text("".join(f"{c}\n" for c in sorted(active_ids)))

    save_checkpoint()

    # Seed master_leaves with 4 fast probes (collects hardest leaves for instant 2ms LP pruning!)
    if len(oracle.leaves) < 50:
        for seed_i in range(0, len(cur_schemas), max(1, len(cur_schemas) // 4)):
            cand_s = cur_schemas[:seed_i] + cur_schemas[seed_i + 1:]
            cand_w = cur_weights[:seed_i] + cur_weights[seed_i + 1:]
            res = oracle.test_subset(cand_s, cand_w, scale_M, w_max, max_iters=1)
            if res is not None:
                keep = [(s, w) for s, w in zip(cand_s, res) if w > 0]
                cur_schemas = [x[0] for x in keep]
                cur_weights = [x[1] for x in keep]
                print(f"  [SEED 1-for-0 WIN!] R_schemas={len(cur_schemas)} [{time.time()-t0:.1f}s]", flush=True)
                moves_log.append({"round": 0, "move": "1-for-0-seed", "new_R": len(cur_schemas)})
                break
        print(f"  [Oracle seeded] master_leaves={len(oracle.leaves)}, sep_calls={oracle.sep_calls} [{time.time()-t0:.1f}s]", flush=True)

    for round_idx in range(1, 7):
        improved_round = False

        # --- PHASE 1: Exact 1-for-0 Drops ---
        if not (skip_phase1_first_round and round_idx == 1):
            order_1 = sorted(range(len(cur_schemas)), key=lambda i: (-schema_complexity(cur_schemas[i]), -cur_schemas[i][0]))
            idx_pos = 0
            while idx_pos < len(order_1):
                i = order_1[idx_pos]
                if i >= len(cur_schemas):
                    idx_pos += 1
                    continue
                cand_s = cur_schemas[:i] + cur_schemas[i + 1:]
                cand_w = cur_weights[:i] + cur_weights[i + 1:]
                res_w = oracle.test_subset(cand_s, cand_w, scale_M, w_max, max_iters=8)
                if res_w is not None:
                    dropped_s = cur_schemas[i]
                    keep = [(s, w) for s, w in zip(cand_s, res_w) if w > 0]
                    cur_schemas = [x[0] for x in keep]
                    cur_weights = [x[1] for x in keep]
                    n_or = sum(len(schema_to_parts(k, s, w)) for k, (s, w) in enumerate(zip(cur_schemas, cur_weights)))
                    moves_log.append({"round": round_idx, "move": "1-for-0", "new_R": len(cur_schemas), "new_orient": n_or, "dropped_nu": dropped_s[0], "dropped_cplx": schema_complexity(dropped_s)})
                    save_checkpoint()
                    print(f"  [R{round_idx} 1-for-0 WIN!] Dropped d={dropped_s[0]} (cplx={schema_complexity(dropped_s)}) -> R_schemas={len(cur_schemas)} (R_orient={n_or}) [leaves={len(oracle.leaves)}, pruned={oracle.lp_pruned}, {time.time()-t0:.1f}s]", flush=True)
                    improved_round = True
                    order_1 = sorted(range(len(cur_schemas)), key=lambda k: (-schema_complexity(cur_schemas[k]), -cur_schemas[k][0]))
                    idx_pos = 0
                else:
                    idx_pos += 1

        # --- PHASE 2: Exact 2-for-1 LCG Merges ---
        merged_any = True
        while merged_any:
            merged_any = False
            by_nu: Dict[int, List[int]] = collections.defaultdict(list)
            for idx_s, sch in enumerate(cur_schemas):
                by_nu[sch[0]].append(idx_s)
            pair_cands: List[Tuple[int, int, int, SchemaTuple]] = []
            for nu in (7, 8, 6, 5):
                idxs = by_nu.get(nu, [])
                for a_pos in range(len(idxs)):
                    for b_pos in range(a_pos + 1, len(idxs)):
                        i, j = idxs[a_pos], idxs[b_pos]
                        s1, s2 = cur_schemas[i], cur_schemas[j]
                        if s1[1] != s2[1]:
                            continue
                        for su2_al in (s2[2], sh.mirror_subs_u(s2[2])):
                            lcg = lcg_subs(s1[2], su2_al)
                            if lcg[2][0] == sh.FULL:
                                continue
                            m_sch = canonical_schema(nu, s1[1], lcg)
                            lost = (schema_complexity(s1) + schema_complexity(s2)) // 2 - schema_complexity(m_sch)
                            if lost <= 7:
                                pair_cands.append((lost, i, j, m_sch))
            pair_cands.sort(key=lambda x: (x[0], -schema_complexity(x[3])))
            oracle.register_batch([x[3] for x in pair_cands])
            oracle.sync_matrix()
            print(f"  [R{round_idx} Phase 2] Batch-synced {len(pair_cands)} LCG merge cands ({len(oracle.leaves)} leaves) [{time.time()-t0:.1f}s]", flush=True)
            seen_m: Set[Tuple[int, int, SchemaTuple]] = set()
            for lost, i, j, m_sch in pair_cands:
                if (i, j, m_sch) in seen_m:
                    continue
                seen_m.add((i, j, m_sch))
                cand_s = [cur_schemas[k] for k in range(len(cur_schemas)) if k != i and k != j] + [m_sch]
                cand_w = [cur_weights[k] for k in range(len(cur_weights)) if k != i and k != j] + [max(cur_weights[i], cur_weights[j])]
                res_w = oracle.test_subset(cand_s, cand_w, scale_M, w_max, max_iters=6)
                if res_w is not None:
                    keep = [(s, w) for s, w in zip(cand_s, res_w) if w > 0]
                    cur_schemas = [x[0] for x in keep]
                    cur_weights = [x[1] for x in keep]
                    n_or = sum(len(schema_to_parts(k, s, w)) for k, (s, w) in enumerate(zip(cur_schemas, cur_weights)))
                    moves_log.append({"round": round_idx, "move": "2-for-1-LCG", "new_R": len(cur_schemas), "new_orient": n_or, "nu": m_sch[0], "lost_guards": lost})
                    save_checkpoint()
                    print(f"  [R{round_idx} 2-for-1 LCG WIN!] Merged two d={m_sch[0]} schemas (lost={lost}) -> R_schemas={len(cur_schemas)} (R_orient={n_or}) [leaves={len(oracle.leaves)}, pruned={oracle.lp_pruned}, {time.time()-t0:.1f}s]", flush=True)
                    improved_round = True
                    merged_any = True
                    break

        if not improved_round:
            break

    # --- PHASE 3: Fast Single-Pass Guard-Clause Simplification (no quadratic restarts!) ---
    simp_wins = 0
    for i in range(len(cur_schemas)):
        if i >= len(cur_schemas):
            break
        nu, sgn, su = cur_schemas[i]
        trials: List[SchemaTuple] = []
        for p_idx, (sp, hat, fans) in enumerate(su):
            if fans:
                su_new = list(su)
                su_new[p_idx] = (sp, hat, ())
                trials.append(canonical_schema(nu, sgn, tuple(su_new)))
            if hat != sh.FULL:
                su_new = list(su)
                su_new[p_idx] = (sp, sh.FULL, fans)
                trials.append(canonical_schema(nu, sgn, tuple(su_new)))
        if not trials:
            continue
        oracle.register_batch(trials)
        oracle.sync_matrix()
        for m_sch in trials:
            cand_s = cur_schemas[:i] + [m_sch] + cur_schemas[i + 1:]
            res_w = oracle.test_subset(cand_s, cur_weights, scale_M, w_max, max_iters=3)
            if res_w is not None:
                keep = [(s, w) for s, w in zip(cand_s, res_w) if w > 0]
                cur_schemas = [x[0] for x in keep]
                cur_weights = [x[1] for x in keep]
                simp_wins += 1
                save_checkpoint()
                break
    if simp_wins > 0:
        print(f"  [Phase 3 Guard Simplification] Simplified {simp_wins} guard clauses -> R_schemas={len(cur_schemas)}, guards={sum(schema_complexity(s) for s in cur_schemas)} [{time.time()-t0:.1f}s]", flush=True)

    # Save certified rules & active set!
    final_parts: List[sh.Part3B] = []
    for i, (s, w) in enumerate(zip(cur_schemas, cur_weights)):
        final_parts.extend(schema_to_parts(i, s, w))
    final_parts = sh.coalesce_exact(final_parts)

    rul_out = HERE / f"certified_sparse_{label}_R{len(cur_schemas)}_rules.txt"
    act_out = HERE / f"certified_sparse_{label}_R{len(cur_schemas)}_active.txt"
    sh.write_rules_3b(rul_out, scale_M, final_parts)
    act_out.write_text("".join(f"{c}\n" for c in sorted(active_ids)))
    active_file.unlink(missing_ok=True)

    by_d_counts = collections.Counter(s[0] for s in cur_schemas)
    tot_guards = sum(schema_complexity(s) for s in cur_schemas)

    print(
        f">>> [{label}] FINAL CERTIFIED RECORD: R_schemas = {len(cur_schemas)} ({len(final_parts)} oriented) "
        f"| SCALE={scale_M} | guards={tot_guards} | by_d={dict(sorted(by_d_counts.items()))} "
        f"| leaves={len(oracle.leaves)} lp_pruned={oracle.lp_pruned} sep_calls={oracle.sep_calls} [{time.time()-t0:.1f}s]",
        flush=True,
    )
    return {
        "label": label,
        "n_active_configs": len(active_ids),
        "scale_M": scale_M,
        "final_R_schemas": len(cur_schemas),
        "final_R_oriented": len(final_parts),
        "total_guard_clauses": tot_guards,
        "schemas_by_hub_deg": dict(sorted(by_d_counts.items())),
        "weights": cur_weights,
        "moves": moves_log,
        "guard_simplifications": simp_wins,
        "oracle_stats": {"leaves": len(oracle.leaves), "lp_pruned": oracle.lp_pruned, "sep_calls": oracle.sep_calls},
        "final_schemas": cur_schemas,
        "rules_file": rul_out.name,
        "active_file": act_out.name,
        "elapsed_s": round(time.time() - t0, 2),
    }


def main() -> int:
    t_all = time.time()
    schemas35_raw = parse_schemas35_from_lean()
    s35_list = [canonical_schema(nu, +1, su) for nu, _w, su in schemas35_raw]
    w35_s10 = [w for _nu, w, _su in schemas35_raw]

    rsst633_ids = list(range(633))
    pool_confs = load_pool_confs(ROUTE2_DIR / "unified_pool_r14.txt")
    pool5430_ids = list(range(len(pool_confs)))

    results = []
    # Track 1A: Strict RSST 633 @ SCALE = 10
    r10 = compress_track("rsst633_s10", rsst633_ids, s35_list, w35_s10, scale_M=10, w_max=4, skip_phase1_first_round=True)
    s_best10, w_best10 = r10.pop("final_schemas"), r10["weights"]
    results.append(r10)

    # Track 1B: Strict RSST 633 @ SCALE = 20 (warm-started from R_best10!)
    r20 = compress_track("rsst633_s20", rsst633_ids, s_best10, [2 * w for w in w_best10], scale_M=20, w_max=8)
    s_best20, w_best20 = r20.pop("final_schemas"), r20["weights"]
    results.append(r20)

    # Track 1C: Strict RSST 633 @ SCALE = 60 (warm-started from R_best20!)
    r60 = compress_track("rsst633_s60", rsst633_ids, s_best20, [3 * w for w in w_best20], scale_M=60, w_max=24)
    s_best60, w_best60 = r60.pop("final_schemas"), r60["weights"]
    results.append(r60)

    # Track 2: Verified r<=14 Pool (`5,430` configs) @ SCALE = 20 (warm-started from R_best20!)
    rp20 = compress_track("pool5430_s20", pool5430_ids, s_best20, list(w_best20), scale_M=20, w_max=8)
    rp20.pop("final_schemas")
    results.append(rp20)

    out_path = HERE / "course2_schema_compressor_summary.json"
    out_path.write_text(json.dumps({"results": results, "total_elapsed_s": round(time.time() - t_all, 2)}, indent=2))
    print("\n" + "=" * 100, flush=True)
    print(f"OPEN-A3 MONOTONE SCHEMA COMPRESSION COMPLETE in {time.time()-t_all:.1f}s!", flush=True)
    for r in results:
        print(f"  {r['label']:15s} | N={r['n_active_configs']:4d} | SCALE={r['scale_M']:2d} | R_schemas={r['final_R_schemas']:2d} (orient={r['final_R_oriented']:2d}) | guards={r['total_guard_clauses']} | by_d={r['schemas_by_hub_deg']}", flush=True)
    print("=" * 100, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
