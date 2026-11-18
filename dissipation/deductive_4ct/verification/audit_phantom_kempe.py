#!/usr/bin/env python3
"""Independent verification audit for @phantom-kempe (Deductive Idea 2)."""
import collections
import json
import subprocess
import sys

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/phantom_kempe")
sys.path.insert(0, "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633")

import analyze_phantom_kempe as apk
import verify_compact_4ct as V4CT

RES_PATH = "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/phantom_kempe/phantom_kempe_results.json"
POOL_PATH = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"
ACTIVE_588_PATH = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt"

res = json.load(open(RES_PATH))
pool_all = json.load(open(POOL_PATH))["configs"]
by_id = {c["id"]: c for c in pool_all}
active_588 = {int(x) for x in open(ACTIVE_588_PATH).read().split()}

print("=== [1] Checking 4-way subspace identity for r = 4..8 ===")
sys_cache = {}
ks_cache = {}
for r in range(4, 9):
    ks = apk.ring_colourings_u32(r)
    ks_cache[r] = ks
    pnc, M_rio = apk.build_riordan_matrix(r, ks)
    rk_rio, _, _, null_vecs = apk.exact_nullspace_int(M_rio)
    sys_r = apk.precompute_ring_kempe_system(r, ks)
    sys_cache[r] = sys_r
    dim_vk, n_orb, n_bags, rio_in_vk = apk.exact_kempe_subspace_dim_mod_p(sys_r, M_rio)
    j = res["task1_subspaces_and_exteriors"]["four_way_subspace_identity"][str(r)]
    assert len(ks) == j["n_ring_classes"]
    assert len(pnc) == rk_rio == rio_in_vk == dim_vk == j["riordan_number_R_r"] == j["exact_riordan_rank"] == j["v_kempe_exact_dim"]
    assert len(null_vecs) == j["n_tutte_linear_identities"]
    max_coeff = max(abs(x) for v in null_vecs for x in v)
    assert max_coeff == j["max_abs_integer_tutte_coeff"], (r, max_coeff, j["max_abs_integer_tutte_coeff"])
    assert n_orb == j["n_h1_orbits_full_ring"] and n_bags == j["n_catalan_bags_full_ring"]
    print(f"  r={r}: |C_r|={len(ks)}, R_r={len(pnc)}, rk_rio={rk_rio}, dim_VK={dim_vk}, max_tutte={max_coeff} [OK]")

print("=== [2] Checking exhaustive r=5 and r=6 minimal boolean Kempe-closed & LP-phantom counts ===")
for r in (5, 6):
    ks = ks_cache[r]
    k_idx = {k: i for i, k in enumerate(ks)}
    rules = apk.build_kempe_rules(r, ks, k_idx)
    mins = apk.enumerate_all_minimal_closed(len(ks), rules)
    j = res["task1_subspaces_and_exteriors"]["minimal_boolean_kempe_closed_vs_phantom"][str(r)]
    assert len(mins) == j["total_minimal_closed"]
    phantoms = []
    for mask in mins:
        assert mask > 0 and apk.max_kempe_closed_subset(mask, len(ks), rules) == mask
        # Verify minimality: removing any single bit empties max_kempe_closed_subset
        t = mask
        while t:
            lsb = t & -t
            t ^= lsb
            assert apk.max_kempe_closed_subset(mask ^ lsb, len(ks), rules) == 0
        bset = [i for i in range(len(ks)) if (mask >> i) & 1]
        lp = apk.solve_non_phantom_lp(r, ks, bset, precomp_sys=sys_cache[r])
        if not lp["feasible"]:
            phantoms.append((len(bset), mask))
    assert len(phantoms) == j["lp_phantom"]
    print(f"  r={r}: minimal_closed={len(mins)}, lp_phantom={len(phantoms)} [OK]")
    if r == 6:
        sz_hist = dict(sorted(collections.Counter(sz for sz, _ in phantoms).items()))
        print(f"  r=6 phantom sizes: {sz_hist}")
        assert sz_hist == {16: 2, 18: 4, 19: 6, 20: 3}

print("=== [3] Auditing ALL 12 |X|=2, ring_merges=0 upgrades (V4CT admissibility + fold_safe + work/kc) ===")
upgrades = res["task3_reducibility_upgrades"]["kc_verified_size2_nomerge_upgrades"]
assert len(upgrades) == 12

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
            # keep ring representative if one is ring
            if ru >= m:
                parent[rv] = ru
            else:
                parent[ru] = rv
    for tok in x_str.split(","):
        s1, s2 = tok.split("-")
        def dec(s):
            return (s[0], int(s[1:]))
        k1, v1 = dec(s1)
        k2, v2 = dec(s2)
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

fold_failures = []
for up in upgrades:
    cid = up["id"]
    cfg = by_id[cid]
    assert (cid < 633) == up["in_rsst_633"]
    assert (cid in active_588) == up["in_active_588"]
    x_str = up["upgraded_size2_X"]["X"]
    eqR, eqI, lbl = x_str_to_eq_lbl(cfg, x_str)
    adm_ok = V4CT.verify_admissible_x(cfg, eqR, eqI, lbl, check_ring_distinct=True)
    fold_ok = V4CT.verify_fold_safe_x(cfg, eqR, eqI, lbl)
    if not fold_ok:
        fold_failures.append((cid, cfg["name"], x_str))
    p_kc = subprocess.run([apk.KC_BIN, "-C2", "-x", x_str], input=cfg["kc_line"] + "\n", capture_output=True, text=True, check=True)
    kc_line_out = p_kc.stdout.strip().splitlines()[-1] if p_kc.stdout.strip() else ""
    print(f"  id={cid:4d} ({cfg['name']:12s}, r={cfg['ring']:2d}, orig={cfg['kind']:7s}) X={x_str:12s} | adm_distinct={adm_ok} | fold_safe={fold_ok} | kc: {kc_line_out}")

print(f"Summary: fold_failures count = {len(fold_failures)}: {fold_failures}")
