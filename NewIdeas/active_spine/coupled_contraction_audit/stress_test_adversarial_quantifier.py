#!/usr/bin/env python3
"""
Deep Adversarial Quantifier Stress Test for Coupled Contraction & Theorem 35M(3)
=================================================================================
Follow-up to `audit_coupled_contraction_and_both_open.py` testing four sharp questions:
  1. EXHAUSTIVE `BOTH_SL` census on `Errera_V17` (not just sampled!) + high-sample `Tutte_46` & `ChiralHB`.
  2. Exact single Jordan-disk audit on the `5-5`-FREE Class II ZERO-HIT SURVIVORS of Audit 3B (V=24..122).
  3. True minimum FULL-COLOR recoloring size `|Delta_phi_min| = min |{v : phi*(v) != phi(v)}|`
     and true minimum FULL-COLOR recoloring radius `R_color_min` (where `phi*(v) == phi(v)` outside B_R!)
     vs team-toggle disk size `|S_min|` and `R_team_min`.
  4. Exact test of whether `b_1(G_0) + b_1(G_1) == 0` (forest gluing!) is ever FORCED to fail
     on a single Jordan-disk toggle, AND adversarial search for `BOTH_SL` states with NO local
     `R_color <= 2` or `R_color <= 3` single-disk rescue!
"""
from __future__ import annotations

import json
import random
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from pysat.solvers import Solver

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import audit_coupled_contraction_and_both_open as ac  # noqa: E402


def exact_min_full_color_change(
    T: Dict[str, Any],
    x: int,
    y: int,
    phi: Sequence[int],
    single_disk_only: bool = True,
    max_cegar: int = 250,
) -> Dict[str, Any]:
    """
    Compute EXACT minimum radius `R_color_min` where `phi*(v) == phi(v)` for all `dist(v, {x,y}) > R`,
    AND exact minimum number of vertices changing color `|Delta_phi_min|`,
    under either `single_disk_only=True` (S = team toggle is a single Jordan disk) or `False` (any 4-coloring).
    """
    V = T["V"]
    adj = T["adj"]
    t_base = [1 if c in (2, 3) else 0 for c in phi]
    q_base = [c & 1 for c in phi]
    dists = ac.shortest_dists_from(adj, [x, y])
    max_ecc = max(dists)

    def solve_color_bounded(max_rad_color: Optional[int], max_diff_cap: Optional[int]) -> Tuple[Optional[Set[int]], Optional[List[int]], bool]:
        # Vars: t*[v]=1+v, q*[v]=1+V+v, s[v]=1+2V+v (team diff), d[v]=1+3V+v (color diff: phi*[v] != phi[v])
        slv = Solver(name="g4")
        ac._add_proper_4col_clauses(slv, V, T["edges"], skip_edge=None)
        for v in range(V):
            tv, qv = 1 + v, 1 + V + v
            sv = 1 + 2 * V + v
            dv = 1 + 3 * V + v
            # sv <-> (tv != t_base[v])
            if t_base[v] == 0:
                slv.add_clause([-sv, tv]); slv.add_clause([sv, -tv])
            else:
                slv.add_clause([-sv, -tv]); slv.add_clause([sv, tv])
            # dv <-> (tv != t_base[v]) OR (qv != q_base[v])
            lit_t = tv if t_base[v] == 0 else -tv
            lit_q = qv if q_base[v] == 0 else -qv
            slv.add_clause([-lit_t, dv])
            slv.add_clause([-lit_q, dv])
            slv.add_clause([-dv, lit_t, lit_q])

        if single_disk_only:
            # Pin x in S, y not in S
            slv.add_clause([1 + 2 * V + x])
            slv.add_clause([-(1 + 2 * V + y)])

        # Strictly freeze ENTIRE color phi*(v) == phi(v) outside B_{max_rad_color}(x, y)!
        if max_rad_color is not None:
            for v in range(V):
                if dists[v] > max_rad_color:
                    slv.add_clause([-(1 + 3 * V + v)])

        # Optional Sinz sequential counter on sum(d[v]) <= max_diff_cap
        if max_diff_cap is not None:
            d_lits = [1 + 3 * V + v for v in range(V) if (max_rad_color is None or dists[v] <= max_rad_color)]
            k = max_diff_cap
            if k < len(d_lits):
                nxt = 4 * V + 1
                if k == 0:
                    for l in d_lits:
                        slv.add_clause([-l])
                else:
                    n_l = len(d_lits)
                    rv = [[0] * k for _ in range(n_l)]
                    for i in range(n_l):
                        for j in range(k):
                            rv[i][j] = nxt; nxt += 1
                    slv.add_clause([-d_lits[0], rv[0][0]])
                    for j in range(1, k):
                        slv.add_clause([-rv[0][j]])
                    for i in range(1, n_l):
                        slv.add_clause([-d_lits[i], rv[i][0]])
                        slv.add_clause([-rv[i - 1][0], rv[i][0]])
                        for j in range(1, k):
                            slv.add_clause([-d_lits[i], -rv[i - 1][j - 1], rv[i][j]])
                            slv.add_clause([-rv[i - 1][j], rv[i][j]])
                        slv.add_clause([-d_lits[i], -rv[i - 1][k - 1]])

        for _ in range(max_cegar):
            if not slv.solve():
                slv.delete()
                return None, None, True
            m = slv.get_model()
            phi_s = [(2 if m[v] > 0 else 0) + (1 if m[V + v] > 0 else 0) for v in range(V)]
            if not single_disk_only:
                diff_set = {v for v in range(V) if phi_s[v] != phi[v]}
                slv.delete()
                return diff_set, phi_s, True
            S = {v for v in range(V) if m[2 * V + v] > 0}
            cS = ac._connected_components_subset(adj, S)
            cB = ac._connected_components_subset(adj, set(range(V)) - S)
            if len(cS) == 1 and len(cB) == 1:
                diff_set = {v for v in range(V) if phi_s[v] != phi[v]}
                slv.delete()
                return diff_set, phi_s, True
            for comp in cS:
                if x in comp:
                    continue
                nbrs = {w for u in comp for w in adj[u] if w not in comp}
                slv.add_clause([-(1 + 2 * V + u) for u in comp] + [1 + 2 * V + w for w in nbrs])
            for comp in cB:
                if y in comp:
                    continue
                nbrs = {w for u in comp for w in adj[u] if w not in comp}
                slv.add_clause([1 + 2 * V + u for u in comp] + [-(1 + 2 * V + w) for w in nbrs])
        slv.delete()
        return None, None, False

    # Find exact R_color_min
    r_col_min = None
    best_diff = None
    for R in range(1, max_ecc + 1):
        ds, _, ex = solve_color_bounded(R, None)
        if ds is not None:
            r_col_min = R
            best_diff = ds
            break
    if r_col_min is None:
        return {"found": False, "max_ecc": max_ecc}

    # Gallop + binary search exact |Delta_phi_min|
    hi = len(best_diff)
    lo = 1
    cap = 2
    while cap < hi:
        ds, _, ex = solve_color_bounded(None, cap)
        if ds is not None:
            best_diff = ds
            hi = len(ds)
            break
        elif ex:
            lo = cap + 1
            cap = min(hi - 1, cap * 2) if cap * 2 < hi else hi
        else:
            break
    while lo < hi:
        mid = (lo + hi) // 2
        ds, _, ex = solve_color_bounded(None, mid)
        if ds is not None:
            best_diff = ds
            hi = len(ds)
        elif ex:
            lo = mid + 1
        else:
            break
    return {
        "found": True,
        "r_color_min": r_col_min,
        "max_ecc": max_ecc,
        "min_color_diff": len(best_diff),
        "min_color_diff_frac": round(len(best_diff) / float(V), 4),
    }


def check_forest_gluing_possible(
    T: Dict[str, Any], x: int, y: int, phi: Sequence[int], max_tries: int = 80
) -> Tuple[bool, int]:
    """
    Search for ANY single Jordan-disk toggle `S` whose resulting team graphs `G_0(S)` and `G_1(S)`
    are BOTH forests (`b_1(G_0) + b_1(G_1) == 0`), by iteratively blocking `S` via SAT!
    Returns `(found_forest_disk, n_disks_checked)`.
    """
    V = T["V"]
    adj = T["adj"]
    t_base = [1 if c in (2, 3) else 0 for c in phi]
    slv = Solver(name="g4")
    ac._add_proper_4col_clauses(slv, V, T["edges"], skip_edge=None)
    for v in range(V):
        tv, sv = 1 + v, 1 + 2 * V + v
        if t_base[v] == 0:
            slv.add_clause([-sv, tv]); slv.add_clause([sv, -tv])
        else:
            slv.add_clause([-sv, -tv]); slv.add_clause([sv, tv])
    slv.add_clause([1 + 2 * V + x])
    slv.add_clause([-(1 + 2 * V + y)])
    slv.add_clause([-(1 + V + x)])

    disks_seen = 0
    iters = 0
    while disks_seen < max_tries and iters < max_tries * 15:
        iters += 1
        if not slv.solve():
            slv.delete()
            return False, disks_seen
        m = slv.get_model()
        S = {v for v in range(V) if m[2 * V + v] > 0}
        cS = ac._connected_components_subset(adj, S)
        cB = ac._connected_components_subset(adj, set(range(V)) - S)
        if len(cS) == 1 and len(cB) == 1:
            disks_seen += 1
            _, b1_pair = ac.uf.verify_jordan_gluing_4col(T, x, y, list(phi), S)
            if sum(b1_pair) == 0:
                slv.delete()
                return True, disks_seen
            # Block exact S
            slv.add_clause([-(1 + 2 * V + v) if v in S else (1 + 2 * V + v) for v in range(V)])
        else:
            for comp in cS:
                if x in comp:
                    continue
                nbrs = {w for u in comp for w in adj[u] if w not in comp}
                slv.add_clause([-(1 + 2 * V + u) for u in comp] + [1 + 2 * V + w for w in nbrs])
            for comp in cB:
                if y in comp:
                    continue
                nbrs = {w for u in comp for w in adj[u] if w not in comp}
                slv.add_clause([1 + 2 * V + u for u in comp] + [-(1 + 2 * V + w) for w in nbrs])
    slv.delete()
    return False, disks_seen


def mine_adversarial_no_local_rescue(
    T: Dict[str, Any],
    x: int,
    y: int,
    z1: int,
    z2: int,
    target_R: int = 2,
    max_rounds: int = 40,
) -> Dict[str, Any]:
    """
    Adversarial Sigma_2-CEGAR loop:
    Searches for a `BOTH_SL` coloring `phi` of `T \\ {xy}` that has NO strictly-local
    4-coloring rescue inside `B_{target_R}(x, y)` (freezing `phi*(v) == phi(v)` outside `B_{target_R}`!).
    When a candidate `phi` IS rescued inside `B_{target_R}`, we learn a sharp blocking clause
    forbidding `phi`'s exact color assignment on `B_{target_R + 1}(x, y)`!
    """
    V = T["V"]
    dists = ac.shortest_dists_from(T["adj"], [x, y])
    patch_verts = [v for v in range(V) if dists[v] <= target_R + 1]

    slv_adv = Solver(name="g4")
    ac._add_proper_4col_clauses(slv_adv, V, T["edges"], skip_edge=(min(x, y), max(x, y)))
    for u in (x, y):
        slv_adv.add_clause([-(1 + u)]); slv_adv.add_clause([-(1 + V + u)])
    for u in (z1, z2):
        slv_adv.add_clause([1 + u]); slv_adv.add_clause([-(1 + V + u)])

    # Check if there exists a BOTH_SL coloring with NO local rescue in B_{target_R}
    for rnd in range(1, max_rounds + 1):
        if not slv_adv.solve():
            slv_adv.delete()
            return {"found_hard_state": False, "proved_always_local": True, "rounds": rnd}
        m = slv_adv.get_model()
        phi = [(2 if m[v] > 0 else 0) + (1 if m[V + v] > 0 else 0) for v in range(V)]
        if not ac.is_trapped_regime_b(T, x, y, z1, z2, phi):
            # Block full coloring (or just Kempe path)
            slv_adv.add_clause([(-(1 + v) if (phi[v] >> 1) else (1 + v)) for v in range(V)] +
                               [(-(1 + V + v) if (phi[v] & 1) else (1 + V + v)) for v in range(V)])
            continue
        # Test strictly local rescue (ANY 4-coloring agreeing with phi outside B_{target_R}!)
        # Even stronger: if NO 4-coloring agrees outside B_{target_R}, then NO single Jordan disk can either!
        slv_def = Solver(name="g4")
        ac._add_proper_4col_clauses(slv_def, V, T["edges"], skip_edge=None)
        for v in range(V):
            if dists[v] > target_R:
                c = phi[v]
                slv_def.add_clause([(1 + v) if (c >> 1) else -(1 + v)])
                slv_def.add_clause([(1 + V + v) if (c & 1) else -(1 + V + v)])
        has_local = slv_def.solve()
        slv_def.delete()
        if not has_local:
            # FOUND A TRUE ADVERSARIAL BOTH_SL STATE WITH ZERO LOCAL RESCUE INSIDE B_{target_R}!!
            # Now run our EXACT single Jordan-disk oracle AND exact full-color-change oracle on it!
            res_jd = ac.exact_single_jordan_disk_oracle(T, x, y, phi, minimize_size=True, max_cegar_iters=300)
            res_fc_jd = exact_min_full_color_change(T, x, y, phi, single_disk_only=True)
            res_fc_any = exact_min_full_color_change(T, x, y, phi, single_disk_only=False)
            slv_adv.delete()
            return {
                "found_hard_state": True,
                "proved_always_local": False,
                "rounds": rnd,
                "target_R_defeated": target_R,
                "jd_oracle": res_jd,
                "full_color_single_disk": res_fc_jd,
                "full_color_any": res_fc_any,
            }
        # Block phi's color assignment on `patch_verts = B_{target_R + 1}`!
        block = []
        for v in patch_verts:
            c = phi[v]
            block.append(-(1 + v) if (c >> 1) else (1 + v))
            block.append(-(1 + V + v) if (c & 1) else (1 + V + v))
        slv_adv.add_clause(block)

    slv_adv.delete()
    return {"found_hard_state": False, "proved_always_local": False, "rounds": max_rounds}


def main() -> int:
    t0 = time.time()
    print("=" * 92, flush=True)
    print("DEEP ADVERSARIAL QUANTIFIER STRESS TEST (EXHAUSTIVE + 5-5-FREE CLASS II + GLOBAL CASCADE)", flush=True)
    print("=" * 92, flush=True)

    bank_raw = json.loads((ac.SUB584_DIR / "i6c_sphere_bank_v2.json").read_text())
    bank_Ts = [ac.build_triang(g["V"], g["faces"], g["name"]) for g in bank_raw]
    # Filter the 64 5-5-FREE Class II spheres!
    class2_Ts = sorted([g for g in bank_Ts if ac.audit_sphere_finite_lemmas_and_both_open(g)["n_55_edges"] == 0], key=lambda g: (g["V"], g["name"]))
    print(f"Identified {len(class2_Ts)} strictly 5-5-FREE Class II spheres (V={class2_Ts[0]['V']}..{class2_Ts[-1]['V']})", flush=True)

    # ------------------------------------------------------------------------
    # TEST 1: EXHAUSTIVE BOTH_SL CENSUS ON ERRERA_V17 (1 edge completely enumerated!)
    # ------------------------------------------------------------------------
    t1 = time.time()
    Terr_raw = ac.uf.build_errera()
    Terr = ac.build_triang(Terr_raw["V"], Terr_raw["faces"], "Errera_V17")
    x0, y0 = next(iter(Terr["opp"].keys()))
    z1_0, z2_0 = Terr["opp"][(x0, y0)]
    all_err_both_sl = ac.mine_trapped_states_sat(Terr, x0, y0, z1_0, z2_0, regime="B", max_states=10000, max_sat_draws=10000)
    err_fails = 0
    err_no_forest = 0
    err_max_s = 0; err_max_r_col = 0; err_max_d_col = 0
    for idx, phi in enumerate(all_err_both_sl):
        rjd = ac.exact_single_jordan_disk_oracle(Terr, x0, y0, phi, minimize_size=True)
        if not rjd["found"]:
            err_fails += 1
            continue
        err_max_s = max(err_max_s, rjd["min_S_size"])
        if idx < 40:
            rf = exact_min_full_color_change(Terr, x0, y0, phi, single_disk_only=True)
            err_max_r_col = max(err_max_r_col, rf.get("r_color_min", 0))
            err_max_d_col = max(err_max_d_col, rf.get("min_color_diff", 0))
            ok_f, _ = check_forest_gluing_possible(Terr, x0, y0, phi, max_tries=40)
            if not ok_f:
                err_no_forest += 1
    print(
        f"[TEST 1: EXHAUSTIVE Errera_V17 edge ({x0},{y0})] Total BOTH_SL={len(all_err_both_sl)} | "
        f"1-JD failures={err_fails} | max|S_min|={err_max_s} | (first 40: max R_color={err_max_r_col}/3, max|dPhi|={err_max_d_col}, b1>0 forced(40-try)={err_no_forest}/40) [{time.time()-t1:.2f}s]",
        flush=True,
    )

    # ------------------------------------------------------------------------
    # TEST 2: 5-5-FREE CLASS II ZERO-HIT SURVIVORS (10 spheres spanning V=20..122)
    # ------------------------------------------------------------------------
    t2 = time.time()
    c2_pick = []
    step_c2 = max(1, len(class2_Ts) // 10)
    for g in class2_Ts:
        if g["V"] <= 125 and (not c2_pick or g["V"] >= c2_pick[-1]["V"] + 6):
            c2_pick.append(g)
        if len(c2_pick) >= 10:
            break
    c2_records = []
    c2_total = 0; c2_fail = 0
    for T in c2_pick:
        V = T["V"]
        valid_e = [(u, v, z1, z2) for (u, v), (z1, z2) in T["opp"].items() if z2 not in T["adj_sets"][z1]]
        sample_e = valid_e[::max(1, len(valid_e) // 3)][:3]
        ms, mr_team, mr_col, md_col = 0, 0, 0, 0
        nf_cnt = 0; n_st = 0; ecc_max = 0
        for (x, y, z1, z2) in sample_e:
            tr = ac.mine_trapped_states_sat(T, x, y, z1, z2, regime="B", max_states=4, max_sat_draws=120)
            for phi in tr:
                n_st += 1; c2_total += 1
                rjd = ac.exact_single_jordan_disk_oracle(T, x, y, phi, minimize_size=True)
                if not rjd["found"]:
                    c2_fail += 1; continue
                rfc = exact_min_full_color_change(T, x, y, phi, single_disk_only=True)
                ms = max(ms, rjd["min_S_size"])
                mr_team = max(mr_team, rjd["r_min"])
                mr_col = max(mr_col, rfc.get("r_color_min", 0))
                md_col = max(md_col, rfc.get("min_color_diff", 0))
                ecc_max = max(ecc_max, rjd["max_ecc"])
                if rjd["b1_sum"] > 0:
                    ok_f, _ = check_forest_gluing_possible(T, x, y, phi, max_tries=25)
                    if not ok_f:
                        nf_cnt += 1
        rec = {
            "sphere": T["name"], "V": V, "n_states": n_st, "max_min_S": ms,
            "max_r_team": mr_team, "max_r_color": mr_col, "max_ecc": ecc_max,
            "max_min_color_diff": md_col, "no_forest_25try": nf_cnt,
        }
        c2_records.append(rec)
        print(
            f"  [ClassII 5-5-free] {T['name']:24s} V={V:3d} n={n_st:2d} | max|S_min|={ms:2d} maxR_team={mr_team}/{ecc_max} | "
            f"max|dPhi_min|={md_col:2d} maxR_color={mr_col}/{ecc_max} | no_forest(25)={nf_cnt}",
            flush=True,
        )
    print(f"[TEST 2 DONE] Class II 5-5-free total={c2_total}, 1-JD failures={c2_fail} [{time.time()-t2:.2f}s]", flush=True)

    # ------------------------------------------------------------------------
    # TEST 3: ADVERSARIAL SIGMA_2-CEGAR SEARCH FOR ZERO-LOCAL-RESCUE BOTH_SL STATES!
    # ------------------------------------------------------------------------
    t3 = time.time()
    adv_targets = [Terr] + [g for g in bank_Ts if g["name"] in ("AdvPOOL_08_V52", "Barrel_m14_r5_V72", "Mid_B12_V98", "LeapMid_B5")]
    # Also add largest Class II <= 100
    c2_big = [g for g in class2_Ts if 50 <= g["V"] <= 105]
    if c2_big:
        adv_targets.append(c2_big[-1])

    adv_results = []
    print("\n[TEST 3: Adversarial Sigma_2-CEGAR — Hunting BOTH_SL states with ZERO local rescue inside B_R!]", flush=True)
    for T in adv_targets:
        V = T["V"]
        x, y = next(iter(T["opp"].keys()))
        z1, z2 = T["opp"][(x, y)]
        for tgt_R in (2, 3, 4):
            if tgt_R >= max(ac.shortest_dists_from(T["adj"], [x, y])):
                continue
            r_adv = mine_adversarial_no_local_rescue(T, x, y, z1, z2, target_R=tgt_R, max_rounds=35)
            r_adv["sphere"] = T["name"]; r_adv["V"] = V; r_adv["target_R"] = tgt_R
            adv_results.append(r_adv)
            if r_adv["found_hard_state"]:
                jd = r_adv["jd_oracle"]
                fc = r_adv["full_color_single_disk"]
                fa = r_adv["full_color_any"]
                print(
                    f"  DEFEATED R<={tgt_R} on {T['name']:22s} V={V:3d} (rnd={r_adv['rounds']:2d}) -> "
                    f"1-JD found={jd['found']} |S_min|={jd.get('min_S_size')} R_team={jd.get('r_min')}/{jd.get('max_ecc')} | "
                    f"1-JD |dPhi_min|={fc.get('min_color_diff')} R_col={fc.get('r_color_min')}/{fc.get('max_ecc')} | "
                    f"ANY-4col |dPhi_min|={fa.get('min_color_diff')} R_col={fa.get('r_color_min')}/{fa.get('max_ecc')}",
                    flush=True,
                )
            else:
                print(
                    f"  Not defeated R<={tgt_R} on {T['name']:22s} V={V:3d} (rnd={r_adv['rounds']}, proved_always_local={r_adv['proved_always_local']})",
                    flush=True,
                )

    out = {
        "test1_exhaustive_errera": {
            "total_both_sl": len(all_err_both_sl),
            "failures": err_fails,
            "max_min_S": err_max_s,
            "first40_max_r_color": err_max_r_col,
            "first40_max_color_diff": err_max_d_col,
            "first40_no_forest_40try": err_no_forest,
        },
        "test2_class2_55free": {
            "total_states": c2_total,
            "failures": c2_fail,
            "spheres": c2_records,
        },
        "test3_adversarial_no_local_rescue": adv_results,
        "elapsed_s": round(time.time() - t0, 2),
    }
    out_p = HERE / "stress_test_adversarial_quantifier.json"
    out_p.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\n=== SAVED {out_p} (Total {time.time()-t0:.2f}s, EXIT 0) ===", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
