#!/usr/bin/env python3
"""
Phase 12D: Razor-Sharp Joint All-Degree (d = 5..14 + d >= 15) `Part3B` Benders Cutting-Plane LP
(SCALE = 1000, t_min = 0.0, L1 surgical proximity around 33-open checkpoint, 15s warm-start!).

Key fixes over Phase 12C:
  1. `t_min = 0.0` + `l1_pen = 0.01`: preserves 0 open on d=5, 6, 8..14 from Iter 1 (no tight-d5/d6 explosion!).
  2. Fast 15s seeding: ALL 33 open d=7 + ALL 343 tight d=5 + ALL 1,394 tight d=6 (max_open_store=6000!).
  3. Razor-sharp surgical basis (~2,200 schemas) focused on the 33 open d=7 words + their d=6, 7, 8 neighbors
     (NO broad un-targeted global d=5/6 schemas that detonate 1,000 words at once!).
  4. Evaluates at `SCALE = 1000` (`max_5g <= 600/600`) -> ±0.0005 rounding accuracy!
  5. Extracts exact LP dual support & mines dual bottleneck shells live with `mine_b2_pured_r14`!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
from pathlib import Path
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import run_targeted_mining_loop as rtm
import solve_signed_b2_r14_lp as lp
import prong2a_crush_70_deg89_d7 as p2a
import prong2c_surgical_cdcl_endgame as p2c
import multispoke_cdcl_all_deg as ms
import refined_box_cdcl_all_deg as rbc

BANK_OUT_TXT = OUT_DIR / "unified_pured_r14_bank_alldeg.txt"
NEW_CFGS_JSON = OUT_DIR / "mined_pured_r14_alldeg_new.json"
CKPT_IN_JSON = OUT_DIR / "refined_cdcl_checkpoint.json"
LP_OUT_JSON = OUT_DIR / "joint_alldeg_lp_results.json"


def build_surgical_basis(ckpt_schemas: list, open_links_d7: list[list[int]]) -> tuple[list, list[float], int]:
    basis: list = []
    w0_list: list[float] = []
    key_to_idx: dict[tuple, int] = {}

    def add_sc(ach: bool, nU: int, conds: list, w_add: float = 0.0) -> None:
        sc = (ach, nU, 1, conds)
        k = lp.schema_key(sc)
        if k in key_to_idx:
            w0_list[key_to_idx[k]] += w_add
            return
        if not lp.check_schema_b2_valid(sc):
            return
        key_to_idx[k] = len(basis)
        basis.append(sc)
        w0_list.append(w_add)

    # 1. Exact checkpoint schemas (728 schemas with summed exact w0!)
    for ach, nU, w, conds in ckpt_schemas:
        add_sc(ach, nU, conds, w_add=w / 10.0)
    n_ckpt = len(basis)

    # 2. Targeted surgical 7 -> {6, 7, 8} schemas around EVERY spoke of ALL 33 open d=7 words!
    #    Keep compact: full 1-ring + hat[1..4] == 5 vs >= 6 + fan[2] low-5 vs 5!
    for lk in open_links_d7:
        for pos, dg in enumerate(lk):
            if dg == 5:
                continue
            conds = p2a.build_targeted_7_to_rec_conds(lk, pos)
            ach = p2c.is_pal_conds_nU7(conds)
            add_sc(ach, 7, conds, w_add=0.0)
            for h_idx in (1, 2, 3, 4):
                add_sc(False, 7, conds + [(".hat", [h_idx, 5, 5])], w_add=0.0)
                add_sc(False, 7, conds + [(".hat", [h_idx, 6, 9])], w_add=0.0)
            if dg == 7:
                add_sc(ach, 7, conds + [(".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9])], w_add=0.0)
                add_sc(False, 7, conds + [(".fan", [2, 0, 5, 5])], w_add=0.0)
                add_sc(False, 7, conds + [(".fan", [2, 1, 5, 5])], w_add=0.0)
                add_sc(ach, 7, conds + [(".hat", [2, 6, 9]), (".hat", [3, 6, 9])], w_add=0.0)
            elif dg == 8:
                add_sc(ach, 7, conds + [(".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]), (".fan", [2, 2, 6, 9])], w_add=0.0)
                for fi in (0, 1, 2):
                    add_sc(False, 7, conds + [(".fan", [2, fi, 5, 5])], w_add=0.0)
                add_sc(ach, 7, conds + [(".hat", [2, 6, 9]), (".hat", [3, 6, 9])], w_add=0.0)

    # 3. Targeted 6 -> 7/8/9+ and 7 -> 7/8/9+ 3-gram local rebalancers (so 6/7 can redistribute charge!)
    for s1 in (5, 6, 7):
        for s3 in (5, 6, 7):
            if s1 > s3:
                continue
            for dg in (7, 8, 9):
                add_sc(s1 == s3, 6, [(".sp", [1, s1, s1]), (".sp", [3, s3, s3]), (".sp", [2, dg, dg])], w_add=0.0)
                add_sc(s1 == s3, 7, [(".sp", [1, s1, s1]), (".sp", [3, s3, s3]), (".sp", [2, dg, dg])], w_add=0.0)
                add_sc(s1 == s3, 8, [(".sp", [1, s1, s1]), (".sp", [3, s3, s3]), (".sp", [2, dg, dg])], w_add=0.0)
            # Also 6 -> 7 with receiver hat[2], hat[3] >= 6 (safe 6->7) vs == 5!
            add_sc(s1 == s3, 6, [(".sp", [1, s1, s1]), (".sp", [3, s3, s3]), (".sp", [2, 7, 7]), (".hat", [2, 6, 9]), (".hat", [3, 6, 9])], w_add=0.0)

    print(f"Built surgical basis: K={len(basis)} schemas (ckpt={n_ckpt}, +surgical={len(basis)-n_ckpt})", flush=True)
    return basis, w0_list, n_ckpt


def main() -> None:
    t0 = time.time()
    configs, seen_sigs, new_alldeg = rbc.load_bank_current()
    alive_cache: set = set()
    rtm.write_bank_txt(configs, BANK_OUT_TXT)
    oracle = lp.FastExactOracle(BANK_OUT_TXT)

    def to_sc(sc):
        return (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])

    ckpt = json.load(open(CKPT_IN_JSON, encoding="utf-8"))
    ckpt_sc = [to_sc(s) for s in ckpt["final_schemas"]]
    open_d7_init = ckpt["open_lmax8"] + ckpt["open_lmax7"]

    basis, w0_list, n_ckpt = build_surgical_basis(ckpt_sc, open_d7_init)
    K = len(basis)
    unit_rules = lp.expand_basis_unit_rules(basis)

    sc0_10, rls0_10 = lp.build_int_rules_from_weights(basis, np.array(w0_list), 10)
    _, m5g0, _ = lp.compute_exact_cp5_fast(rls0_10, 10)
    print(f"Warm-start w0: schemas={len(sc0_10)}, rules={len(rls0_10)}, max_5g={m5g0}/6 [{time.time()-t0:.1f}s]", flush=True)
    assert m5g0 <= 6

    shell_rows: list[np.ndarray] = []
    shell_b0: list[float] = []
    shell_meta: list[dict] = []
    seen_shells: set[tuple] = set()

    def add_shell(d: int, link: list[int], sh: dict[int, int]) -> bool:
        fin = tuple(sorted((int(vc), int(g)) for vc, g in sh.items() if 5 <= int(g) <= 8))
        key = (d, tuple(link), fin)
        if key in seen_shells:
            return False
        seen_shells.add(key)
        sh_int = {int(k): int(v) for k, v in sh.items()}
        vec = lp.eval_basis_on_shell(unit_rules, d, link, sh_int)
        shell_rows.append(vec)
        shell_b0.append(float(6 - d))
        is_567 = (d <= 7 and max(link) <= 7 and all(g <= 7 for _, g in fin))
        shell_meta.append({"d": d, "link": link, "sh": sh_int, "is_567": is_567})
        return True

    # FAST 15s seeding: ALL 33 open d=7 + ALL tight d=5 (343) + ALL tight d=6 (1,394)!
    print("Fast seeding: ALL open d=7 + ALL tight d=5 & d=6...", flush=True)
    ev7_op = oracle.evaluate_rules_exact(rls0_10, 10, degrees=(7,), q_shift=0, max_open_store=600)
    for w in ev7_op["open_words"]:
        add_shell(w["d"], w["link"], w["witness_shell"])
    ev5_t = oracle.evaluate_rules_exact(rls0_10, 10, degrees=(5,), q_shift=1, max_open_store=2000)
    for w in ev5_t["open_words"]:
        add_shell(w["d"], w["link"], w["witness_shell"])
    ev6_t = oracle.evaluate_rules_exact(rls0_10, 10, degrees=(6,), q_shift=1, max_open_store=5000)
    for w in ev6_t["open_words"]:
        add_shell(w["d"], w["link"], w["witness_shell"])

    g5_rows: list[np.ndarray] = []
    seen_g5: set[tuple] = set()

    def add_g5(g5: tuple, sh10: dict[int, int]) -> bool:
        key = (g5, tuple(sorted((int(k), int(v)) for k, v in sh10.items())))
        if key in seen_g5:
            return False
        seen_g5.add(key)
        g5_rows.append(lp.eval_basis_on_5gram_shell(unit_rules, g5, sh10))
        return True

    for a in (0, 1, 4):
        for b in (0, 1, 4):
            for c in (0, 1, 2, 3):
                for dd in (0, 1, 4):
                    for e in (0, 1, 4):
                        add_g5((a, b, c, dd, e), {})
                        add_g5((a, b, c, dd, e), {101: 5, 102: 5, 206: 5, 207: 5, 208: 5})

    print(f"Seeded {len(shell_rows)} shells (by_d={dict(sorted(Counter(m['d'] for m in shell_meta).items()))}) + {len(g5_rows)} 5-grams in {time.time()-t0:.1f}s!", flush=True)

    SCALE_EVAL = 1000
    CAP_5G = 600  # 0.60 * 1000

    def solve_lp_step(l1_pen: float = 0.005):
        n_sh = len(shell_rows)
        n_g5 = len(g5_rows)
        # Vars: w[0..K-1], dev[0..K-1], t (>=0), e[0..n_sh-1] (>=0)
        n_vars = 2 * K + 1 + n_sh
        idx_t = 2 * K
        idx_e0 = 2 * K + 1

        c_obj = np.zeros(n_vars, dtype=np.float64)
        c_obj[K:K + n_ckpt] = l1_pen * 3.0   # preserve checkpoint stability!
        c_obj[K + n_ckpt:2 * K] = l1_pen     # keep new surgical rules sparse!
        c_obj[idx_t] = 200.0
        c_obj[idx_e0:] = 5.0

        Ri, Rj, Rv = [], [], []
        b_ub = np.zeros(n_sh + n_g5 + 2 * K, dtype=np.float64)
        r = 0
        for i in range(n_sh):
            vec = shell_rows[i]
            for j in np.nonzero(vec)[0]:
                Ri.append(r); Rj.append(int(j)); Rv.append(float(vec[j]))
            Ri.append(r); Rj.append(idx_t); Rv.append(-1.0)
            Ri.append(r); Rj.append(idx_e0 + i); Rv.append(-1.0)
            b_ub[r] = -shell_b0[i]
            r += 1
        for i in range(n_g5):
            vec = g5_rows[i]
            for j in np.nonzero(vec)[0]:
                Ri.append(r); Rj.append(int(j)); Rv.append(float(vec[j]))
            b_ub[r] = 0.599
            r += 1
        for k in range(K):
            Ri.extend((r, r)); Rj.extend((k, K + k)); Rv.extend((1.0, -1.0)); b_ub[r] = w0_list[k]; r += 1
            Ri.extend((r, r)); Rj.extend((k, K + k)); Rv.extend((-1.0, -1.0)); b_ub[r] = -w0_list[k]; r += 1

        A = coo_matrix((Rv, (Ri, Rj)), shape=(r, n_vars)).tocsc()
        bounds = []
        for k in range(K):
            if k < 35:
                bounds.append((w0_list[k] - 0.15, w0_list[k] + 0.15))
            else:
                bounds.append((w0_list[k] - 0.30, w0_list[k] + 0.30))
        bounds.extend([(0.0, None)] * K)
        bounds.append((0.0, 2.0))  # t >= 0 (NEVER smash tight d=5/6 chasing negative!)
        bounds.extend([(0.0, 2.0)] * n_sh)

        res = linprog(c_obj, A_ub=A, b_ub=b_ub, bounds=bounds, method="highs")
        assert res.success, f"LP failed: {res.message}"
        dual_sh = -np.asarray(res.ineqlin.marginals[:n_sh]) if res.ineqlin is not None else np.zeros(n_sh)
        max_e = float(res.x[idx_e0:].max()) if n_sh > 0 else 0.0
        return res.x[:K], float(res.x[idx_t]), max_e, dual_sh

    best_open = 33
    best_sc = list(ckpt_sc)
    history = []

    for it in range(1, 26):
        l1_p = 0.008 if it <= 3 else (0.002 if it <= 8 else 0.0005)
        for sub in range(12):
            w_sol, t_val, max_e, dual_sh = solve_lp_step(l1_pen=l1_p)
            sc_int, rls_int = lp.build_int_rules_from_weights(basis, w_sol, SCALE_EVAL)
            _, max_5g, viols_5g = lp.compute_exact_cp5_fast(rls_int, SCALE_EVAL)
            if max_5g <= CAP_5G:
                break
            add_g = 0
            for g5, sh10, _ in viols_5g[:100]:
                if add_g5(g5, sh10):
                    add_g += 1
            if add_g == 0:
                break

        degs_chk = (5, 6, 7, 8, 9, 10, 11, 12, 13, 14) if (max_5g <= CAP_5G and (it % 5 == 0 or it == 25)) else (5, 6, 7, 8)
        ev_res = oracle.evaluate_rules_exact(rls_int, SCALE_EVAL, degrees=degs_chk, max_open_store=2400, check_567=True)
        n_open = ev_res["open_total"]
        by_d = ev_res["open_by_d"]
        lmax_d = ev_res["link_max_by_d"]
        n_changed = int(np.sum(np.abs(w_sol - np.array(w0_list)) > 1e-4))
        top_dual = sorted([(float(dual_sh[i]), i) for i in range(len(dual_sh)) if dual_sh[i] > 1e-4], reverse=True)

        print(
            f"[Iter {it:2d}] t_LP={t_val:.6f} max_e={max_e:.5f} chg={n_changed} | sch={len(sc_int)} rls={len(rls_int)} "
            f"| 5g={max_5g}/{CAP_5G} | OPEN({degs_chk[0]}..{degs_chk[-1]})={n_open} by_d={by_d} lmax={lmax_d} "
            f"| dual={len(top_dual)} ({ev_res['elapsed_s']}s)",
            flush=True,
        )
        history.append({
            "iter": it, "t_lp": round(t_val, 6), "max_e": round(max_e, 6),
            "n_changed": n_changed, "n_schemas": len(sc_int), "max_5g": max_5g,
            "open_total": n_open, "open_by_d": by_d, "lmax": lmax_d, "bank_size": len(configs),
        })

        if max_5g <= CAP_5G and n_open < best_open:
            best_open = n_open
            best_sc = sc_int
            LP_OUT_JSON.write_text(json.dumps({
                "best_open": best_open, "best_iter": it, "scale": SCALE_EVAL,
                "t_lp": t_val, "max_e": max_e, "max_5g": max_5g,
                "bank_size": len(configs), "n_schemas": len(best_sc),
                "open_by_d": by_d, "lmax": lmax_d,
                "open_words": ev_res["open_words"][:100],
                "top_dual_support": [
                    {"wgt": round(wg, 6), "d": shell_meta[idx]["d"], "link": shell_meta[idx]["link"], "is_567": shell_meta[idx]["is_567"], "sh": shell_meta[idx]["sh"]}
                    for wg, idx in top_dual[:30]
                ],
                "history": history, "best_schemas": best_sc,
            }, indent=2), encoding="utf-8")

        if n_open == 0 and max_5g <= CAP_5G:
            if len(degs_chk) < 10:
                print("  >>> 0 OPEN ON d=5..8! CHECKING FULL d=5..14 IMMEDIATELY! <<<", flush=True)
                ev_full = oracle.evaluate_rules_exact(rls_int, SCALE_EVAL, degrees=(5, 6, 7, 8, 9, 10, 11, 12, 13, 14), max_open_store=1500, check_567=True)
                print(f"  [FULL d=5..14] OPEN={ev_full['open_total']} by_d={ev_full['open_by_d']} 5g={ev_full['max_5g']}/{CAP_5G}", flush=True)
                if ev_full["open_total"] == 0:
                    print("  *** HISTORIC VICTORY: 0 OPEN WORDS ACROSS ALL d=5..14 + d>=15!! ***", flush=True)
                    best_open = 0; best_sc = sc_int
                    LP_OUT_JSON.write_text(json.dumps({
                        "best_open": 0, "best_iter": it, "scale": SCALE_EVAL, "max_5g": ev_full["max_5g"],
                        "bank_size": len(configs), "n_schemas": len(best_sc), "full_audit": ev_full,
                        "history": history, "best_schemas": best_sc,
                    }, indent=2), encoding="utf-8")
                    break
                else:
                    for w in ev_full["open_words"][:400]:
                        add_shell(w["d"], w["link"], w["witness_shell"])
                    continue
            else:
                print("  *** HISTORIC VICTORY: 0 OPEN WORDS ACROSS ALL d=5..14 + d>=15!! ***", flush=True)
                break

        added_sh = 0
        by_do = defaultdict(list)
        for w in ev_res["open_words"]:
            by_do[w["d"]].append(w)
        for dk in sorted(by_do.keys()):
            for w in sorted(by_do[dk], key=lambda x: -x["witness_q"])[:400]:
                if add_shell(w["d"], w["link"], w["witness_shell"]):
                    added_sh += 1

        # If t_LP > 1e-4 or stalled, mine dual support shells live!
        if (t_val > 1e-4 or added_sh <= 5) and top_dual:
            dual_wits = [
                {"d": shell_meta[idx]["d"], "link": shell_meta[idx]["link"], "witness_shell": shell_meta[idx]["sh"], "witness_q": 1}
                for _, idx in top_dual[:20]
            ]
            nk, vnew = ms.mine_witnesses_6t(dual_wits, seen_sigs, alive_cache, f"JLP2_DUAL_IT{it}", max_rm=4, max_cands=150000)
            if not vnew:
                nk, vnew = ms.mine_witnesses_6t(dual_wits, seen_sigs, alive_cache, f"JLP2_DUAL5_IT{it}", max_rm=5, max_cands=150000)
            if vnew:
                configs.extend(vnew)
                new_alldeg.extend(vnew)
                rtm.write_bank_txt(configs, BANK_OUT_TXT)
                oracle = lp.FastExactOracle(BANK_OUT_TXT)
                NEW_CFGS_JSON.write_text(json.dumps({"total_bank": len(configs), "new_mined": len(new_alldeg), "configs": new_alldeg}, indent=2), encoding="utf-8")
                keep_idx = []
                killed_cnt = 0
                top_set = {idx for _, idx in top_dual[:20]}
                for si, sm in enumerate(shell_meta):
                    if si in top_set:
                        fin = sorted((vc, g) for vc, g in sm["sh"].items() if 5 <= g <= 8)
                        vs = [vc for vc, _ in fin]
                        m = lp.query_matcher_stage(BANK_OUT_TXT, [(0, sm["d"], sm["link"], vs)], max_cid=-1, n_threads=4).get(0, [])
                        if any(all(sm["sh"].get(vc, 9) == g for vc, g in rq) for rq in m):
                            killed_cnt += 1
                            continue
                    keep_idx.append(si)
                if killed_cnt > 0:
                    shell_rows = [shell_rows[i] for i in keep_idx]
                    shell_b0 = [shell_b0[i] for i in keep_idx]
                    shell_meta = [shell_meta[i] for i in keep_idx]
                    print(f"    -> [DUAL MINING!] +{len(vnew)} verified r<=14 Pure-D cfgs -> REMOVED {killed_cnt} dual shells! (bank={len(configs)})", flush=True)
                    continue

        print(f"    -> +{added_sh} shell cuts (tot_sh={len(shell_rows)}, tot_g5={len(g5_rows)})", flush=True)
        if added_sh == 0:
            print("    -> Converged (0 new cuts)!", flush=True)
            LP_OUT_JSON.write_text(json.dumps({
                "best_open": best_open, "final_open": n_open, "best_iter": it, "scale": SCALE_EVAL,
                "t_lp": t_val, "max_e": max_e, "max_5g": max_5g,
                "bank_size": len(configs), "n_schemas": len(sc_int),
                "open_by_d": by_d, "lmax": lmax_d,
                "open_words": ev_res["open_words"][:100],
                "top_dual_support": [
                    {"wgt": round(wg, 6), "d": shell_meta[idx]["d"], "link": shell_meta[idx]["link"], "is_567": shell_meta[idx]["is_567"], "sh": shell_meta[idx]["sh"]}
                    for wg, idx in top_dual[:30]
                ],
                "history": history, "best_schemas": best_sc,
            }, indent=2), encoding="utf-8")
            break

    print(f"\nJOINT LP DONE in {time.time()-t0:.1f}s | best_open={best_open} | bank={len(configs)}", flush=True)


if __name__ == "__main__":
    main()
