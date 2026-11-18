#!/usr/bin/env python3
"""
Part 2 Independent Audit for @tangle-induction:
1. V4CT verify_admissible_x + verify_fold_safe_x + cfast --fixed + kc -C2 on fam2 (k=1..8)
   for BOTH X={I0-I3} and X={R6-I0,I0-I1}.
2. Direct 172x172 parity-coupled boolean matrix period check vs shortcut formula across
   all 178 RSST elementary bimodules.
3. Independent NC2 (122.7566, 126.363) and NC3a/b/c behavioral checks against dfast.
"""

import collections
import json
import subprocess
import sys

BEAT_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
)
FULLSTACK_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/fullstack_t0"
)
FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
TANGLE_DIR = "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/tangle_induction"

sys.path.insert(0, TANGLE_DIR)
sys.path.insert(1, BEAT_DIR)
sys.path.insert(2, FULLSTACK_DIR)
sys.path.insert(3, FAM_CODE)

import analyze_tangle_induction as ati
import build_registry as br
import verify_compact_4ct as V4CT
from canon import cfg_from_pool

POOL_JSON = f"{BEAT_DIR}/data/pool_configs.json"
RESULTS_JSON = f"{TANGLE_DIR}/tangle_induction_results.json"


def x_str_to_eq_lbl(cfg, x_str):
    m, r = cfg["m"], cfg["ring"]
    eqR, eqI = [], []
    parent = list(range(m + r))

    def find(u):
        while parent[u] != u:
            parent[u] = parent[parent[u]]
            u = parent[u]
        return u

    def union(u, v):
        ru, rv = find(u), find(v)
        if ru != rv:
            if ru >= m:
                parent[rv] = ru
            else:
                parent[ru] = rv

    for tok in x_str.split(","):
        s1, s2 = tok.split("-")
        k1, v1 = s1[0], int(s1[1:])
        k2, v2 = s2[0], int(s2[1:])
        if k1 == "R" and k2 == "I":
            eqR.append((v1, v2))
            union(m + v1, v2)
        elif k1 == "I" and k2 == "R":
            eqR.append((v2, v1))
            union(m + v2, v1)
        elif k1 == "I" and k2 == "I":
            eqI.append((v1, v2))
            union(v1, v2)
        else:
            raise ValueError(tok)
    lbl = [find(u) for u in range(m + r)]
    return eqR, eqI, lbl


def main():
    cfgs = json.load(open(POOL_JSON))["configs"]
    res = json.load(open(RESULTS_JSON))

    # 1. Check fam2 k=1..8 on V4CT admissibility + fold_safe_x + cfast --fixed + kc -C2
    fam2 = [f for f in res["extrapolated_families"] if f["family_id"] == "fam2"][0]
    print("[1] Verifying fam2 (2.126 C-reducible ladder) k=1..8 on V4CT + cfast + kc:")
    for mem in fam2["members"]:
        k = mem["k"]
        if k < 1:
            continue
        ent = br.kc_to_entry(mem["kc_line"])
        ent["id"] = 9000 + k
        ent["kind"] = "C"
        for x_str in ("I0-I3", "R6-I0,I0-I1"):
            eqR, eqI, lbl = x_str_to_eq_lbl(ent, x_str)
            adm_ok = V4CT.verify_admissible_x(ent, eqR, eqI, lbl, check_ring_distinct=True)
            fold_ok = V4CT.verify_fold_safe_x(ent, eqR, eqI, lbl)
            cf_out = ati.run_cfast_fixed(mem["kc_line"], x_str)
            assert adm_ok, f"V4CT adm failed at k={k}, X={x_str}"
            assert fold_ok, f"V4CT fold_safe failed at k={k}, X={x_str}"
            assert cf_out["c_reducible"] and cf_out["leftover"] == 0, f"cfast failed at k={k}, X={x_str}: {cf_out}"
        kc_1 = ati.run_kc_c2_single_edge(mem["kc_line"])
        assert kc_1["c_reducible"] and kc_1["X"] == "I0-I3" and kc_1["size"] == 1
        print(
            f"  k={k} (r={ent['ring']:2d}, m={ent['m']:2d}): "
            f"X={{I0-I3}} & X={{R6-I0,I0-I1}} BOTH V4CT adm=True, fold_safe=True, cfast leftover=0, kc X={{I0-I3}}!"
        )

    # 2. Direct 172x172 parity-coupled boolean matrix period check across all 178 RSST bimodules!
    print("[2] Checking explicit 172x172 parity-coupled boolean matrix powers across all 178 RSST bimodules:")
    canon_chains = {"full_noncrossing": {}, "corridor_disjoint": {}}
    for i in range(633):
        c = cfgs[i]
        for chain_kind in ("full_noncrossing", "corridor_disjoint"):
            best_key = None
            best_M_os = None
            for is_mir in (False, True):
                cm = ati.mirror_config(c) if is_mir else c
                rm = cfg_from_pool(cm)
                dcuts = ati.get_dir_cuts(cm, rm)
                if not dcuts:
                    continue
                n_d = len(dcuts)
                order = sorted(range(n_d), key=lambda idx: len(dcuts[idx]["L_int"]))
                best_len = [1] * n_d
                adj_dag = [[] for _ in range(n_d)]
                for ap in range(n_d):
                    a = order[ap]
                    d1 = dcuts[a]
                    for bp in range(ap + 1, n_d):
                        b = order[bp]
                        d2 = dcuts[b]
                        if {d1["u"], d1["v"]} == {d2["u"], d2["v"]}:
                            continue
                        if d1["L_int"] < d2["L_int"] and d2["R_int"] < d1["R_int"]:
                            if chain_kind == "corridor_disjoint" and ({d1["u"], d1["v"]} & {d2["u"], d2["v"]}):
                                continue
                            if best_len[a] + 1 > best_len[b]:
                                best_len[b] = best_len[a] + 1
                max_s = max(best_len)
                for ap in range(n_d):
                    a = order[ap]
                    d1 = dcuts[a]
                    for bp in range(ap + 1, n_d):
                        b = order[bp]
                        d2 = dcuts[b]
                        if {d1["u"], d1["v"]} == {d2["u"], d2["v"]}:
                            continue
                        if d1["L_int"] < d2["L_int"] and d2["R_int"] < d1["R_int"]:
                            if chain_kind == "corridor_disjoint" and ({d1["u"], d1["v"]} & {d2["u"], d2["v"]}):
                                continue
                            if best_len[a] + 1 == best_len[b]:
                                adj_dag[a].append(b)
                rem_len = [1] * n_d
                for ap in range(n_d - 1, -1, -1):
                    a = order[ap]
                    for b in adj_dag[a]:
                        if 1 + rem_len[b] > rem_len[a]:
                            rem_len[a] = 1 + rem_len[b]
                starts = [a for a in range(n_d) if best_len[a] == 1 and rem_len[a] == max_s]
                chains = []

                def dfs(u_idx, path):
                    if len(path) == max_s:
                        chains.append(list(path))
                        return
                    for v_idx in adj_dag[u_idx]:
                        if best_len[u_idx] + rem_len[v_idx] == max_s:
                            path.append(v_idx)
                            dfs(v_idx, path)
                            path.pop()

                for st_idx in starts:
                    dfs(st_idx, [st_idx])
                for ch in chains:
                    L_o = ati.extract_cap_left(cm, dcuts[ch[0]])
                    M_os = [ati.extract_bimodule_exact(cm, dcuts[ch[j]], dcuts[ch[j + 1]]) for j in range(len(ch) - 1)]
                    R_o = ati.extract_cap_right(cm, dcuts[ch[-1]])
                    key = (L_o, tuple(M_os), R_o)
                    if best_key is None or key < best_key:
                        best_key = key
                        best_M_os = M_os
            if best_M_os is not None:
                canon_chains[chain_kind][i] = best_M_os

    rsst_full_M_cnt = collections.Counter(mo for ms in canon_chains["full_noncrossing"].values() for mo in ms)
    rsst_corr_M_cnt = collections.Counter(mo for ms in canon_chains["corridor_disjoint"].values() for mo in ms)
    eval_M_set = set(rsst_full_M_cnt.keys()) | {mo for mo, cnt in rsst_corr_M_cnt.items() if mo[4] <= 6 or cnt >= 2}
    assert len(eval_M_set) == 178

    for mo in eval_M_set:
        op = ati.solve_bimodule(mo, keep_arc_dict=False)
        k0_86, p_86, nnz_86 = ati.bool_mat_period(op["B_orb"])
        assert nnz_86 > 0, "Nilpotent bimodule found!"
        # Build explicit 172x172 boolean matrix: rows 0..85 = parity 0, rows 86..171 = parity 1
        B172 = [0] * 172
        shift_par = 0 if op["eps"] == 1 else 86
        for o1 in range(86):
            row_bits = op["B_orb"][o1]
            if shift_par == 0:
                B172[o1] = row_bits
                B172[86 + o1] = row_bits << 86
            else:
                B172[o1] = row_bits << 86
                B172[86 + o1] = row_bits
        k0_172, p_172, nnz_172 = ati.bool_mat_period(B172)
        formula_p = p_86 if (op["eps"] == 1 or p_86 % 2 == 0 or nnz_86 == 0) else 2 * p_86
        assert k0_172 == k0_86 and p_172 == formula_p and nnz_172 == 2 * nnz_86
    print("  [OK] Explicit 172x172 boolean matrix powers match (k0_86, p_coupled) on 178/178 bimodules!")

    # 3. Showcase NC2 & NC3a/b/c against dfast
    print("[3] Verifying NC2 & NC3a/b/c showcase cases directly against dfast:")
    for cid, expected_name in [(32, "122.7566"), (34, "126.363")]:
        c = cfgs[cid]
        assert c["name"] == expected_name
        best_key = None
        best_data = None
        for is_mir in (False, True):
            cm = ati.mirror_config(c) if is_mir else c
            rm = cfg_from_pool(cm)
            dcuts = ati.get_dir_cuts(cm, rm)
            n_d = len(dcuts)
            order = sorted(range(n_d), key=lambda idx: len(dcuts[idx]["L_int"]))
            best_len = [1] * n_d
            adj_dag = [[] for _ in range(n_d)]
            for ap in range(n_d):
                a = order[ap]
                d1 = dcuts[a]
                for bp in range(ap + 1, n_d):
                    b = order[bp]
                    d2 = dcuts[b]
                    if {d1["u"], d1["v"]} != {d2["u"], d2["v"]} and d1["L_int"] < d2["L_int"] and d2["R_int"] < d1["R_int"]:
                        if best_len[a] + 1 > best_len[b]:
                            best_len[b] = best_len[a] + 1
            max_s = max(best_len)
            for ap in range(n_d):
                a = order[ap]
                d1 = dcuts[a]
                for bp in range(ap + 1, n_d):
                    b = order[bp]
                    d2 = dcuts[b]
                    if {d1["u"], d1["v"]} != {d2["u"], d2["v"]} and d1["L_int"] < d2["L_int"] and d2["R_int"] < d1["R_int"]:
                        if best_len[a] + 1 == best_len[b]:
                            adj_dag[a].append(b)
            rem_len = [1] * n_d
            for ap in range(n_d - 1, -1, -1):
                a = order[ap]
                for b in adj_dag[a]:
                    if 1 + rem_len[b] > rem_len[a]:
                        rem_len[a] = 1 + rem_len[b]
            starts = [a for a in range(n_d) if best_len[a] == 1 and rem_len[a] == max_s]
            chains = []

            def dfs(u_idx, path):
                if len(path) == max_s:
                    chains.append(list(path))
                    return
                for v_idx in adj_dag[u_idx]:
                    if best_len[u_idx] + rem_len[v_idx] == max_s:
                        path.append(v_idx)
                        dfs(v_idx, path)
                        path.pop()

            for st_idx in starts:
                dfs(st_idx, [st_idx])
            rlen = cm["ring"]
            cm2 = ati.mirror_config(cm)
            for ch in chains:
                L_o = ati.extract_cap_left(cm, dcuts[ch[0]])
                M_os = [ati.extract_bimodule_exact(cm, dcuts[ch[j]], dcuts[ch[j + 1]]) for j in range(len(ch) - 1)]
                R_o = ati.extract_cap_right(cm, dcuts[ch[-1]])
                key = (L_o, tuple(M_os), R_o)
                if best_key is None or key < best_key:
                    M_ts = [
                        ati.extract_bimodule_exact(cm2, ati.tau_cut(dcuts[ch[j]], rlen), ati.tau_cut(dcuts[ch[j + 1]], rlen))
                        for j in range(len(ch) - 1)
                    ]
                    best_key = key
                    best_data = (L_o, M_os, M_ts, R_o)

        L_o, M_os, M_ts, R_o = best_data
        pos = 1
        M_fl = list(M_os)
        M_fl[pos] = M_ts[pos]
        kcl_o = ati.glue_chain(L_o, M_os, R_o, name=f"orig_{cid}")
        kcl_f = ati.glue_chain(L_o, M_fl, R_o, name=f"flip_{cid}")
        df_map = ati.run_engine_parallel([kcl_o, kcl_f], ati.DFAST_BIN, workers=2)
        sol_L = ati.solve_cap_left(L_o)
        sol_R = ati.solve_cap_right(R_o)
        ops_o = [ati.solve_bimodule(m) for m in M_os]
        ops_f = list(ops_o)
        ops_f[pos] = ati.algebraic_tau_bimodule_op(ops_o[pos])
        po, lab_o, alt_o = ati.predict_ext_via_transfer(sol_L, ops_o, sol_R)
        pf, lab_f, alt_f = ati.predict_ext_via_transfer(sol_L, ops_f, sol_R)
        print(
            f"  {expected_name} (id={cid}, flip pos=1): "
            f"orig=(ext={po}, bad={df_map[f'orig_{cid}']['bad']}, D={df_map[f'orig_{cid}']['D']}) -> "
            f"flip=(ext={pf}, alt={alt_f}, lab/24={lab_f/24.0}, bad={df_map[f'flip_{cid}']['bad']}, D={df_map[f'flip_{cid}']['D']})"
        )
        assert po == df_map[f"orig_{cid}"]["ext"]
        assert pf == df_map[f"flip_{cid}"]["ext"]
        if cid == 32:
            assert (po, df_map["orig_32"]["bad"], pf, df_map["flip_32"]["bad"]) == (516, 0, 529, 747)
        if cid == 34:
            assert (po, alt_o, pf, alt_f, lab_f / 24.0) == (527, 0, 538, 1, 537.5)

    print("\nALL PART 2 INDEPENDENT CHECKS PASSED!")


if __name__ == "__main__":
    main()
