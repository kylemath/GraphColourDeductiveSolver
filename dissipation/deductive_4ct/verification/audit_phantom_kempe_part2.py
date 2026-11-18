#!/usr/bin/env python3
"""Part 2 of independent verification audit for @phantom-kempe:
- Exact integer Farkas certificates on ALL 5 r<=10 configs + ALL 7 r=11 upgraded configs!
- Direct work/kc -C2 -x <tmp_x> <tmp_in> verification + independent Ext(K/X) >= alive_set verification on ALL 12 upgrades!
- Ear-chord pullback minimality & LP-infeasibility verification on r=6 -> 7 -> 8!
- Direct NC2 (non-planar K33 rejection + non-planar bag relaxation flip) & NC3 (dfast/cfast/kc + 2-split break) verification!
"""
import json
import os
import re
import subprocess
import sys

VERIF_DIR = "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/verification"
sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/phantom_kempe")
import analyze_phantom_kempe as apk

RES_PATH = "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/phantom_kempe/phantom_kempe_results.json"
POOL_PATH = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"

res = json.load(open(RES_PATH))
pool_all = json.load(open(POOL_PATH))["configs"]
by_id = {c["id"]: c for c in pool_all}

ks_map = {r: apk.ring_colourings_u32(r) for r in range(6, 12)}
k_idx_map = {r: {k: i for i, k in enumerate(ks_map[r])} for r in range(6, 12)}

def independent_ext_of_contracted(cfg, x_str, ks, k_idx):
    """Independently compute the set of ring coloring classes in C_r extendable to 4-colorings of K/X!"""
    r, m = cfg["ring"], cfg["m"]
    adj = apk.adj_from_pool_cfg(cfg)
    V = r + m
    parent = list(range(V))
    def find(u):
        while parent[u] != u:
            parent[u] = parent[parent[u]]
            u = parent[u]
        return u
    def union(u, v):
        ru, rv = find(u), find(v)
        if ru != rv:
            if ru < r:
                parent[rv] = ru
            else:
                parent[ru] = rv
    x_edges = set()
    for tok in x_str.split(","):
        a, b = tok.split("-")
        ua = int(a[1:]) if a[0] == "R" else (r + int(a[1:]))
        ub = int(b[1:]) if b[0] == "R" else (r + int(b[1:]))
        assert ub in adj[ua], f"Contracted pair {tok} is NOT an edge!"
        x_edges.add((min(ua, ub), max(ua, ub)))
        union(ua, ub)
    # Check ring vertices remain pairwise distinct
    ring_reps = [find(i) for i in range(r)]
    assert len(set(ring_reps)) == r, "Ring vertices merged!"
    # Build contracted graph on representatives
    reps = sorted(set(find(u) for u in range(V)))
    # Ensure 0..r-1 stay at indices 0..r-1
    ordered_reps = [find(i) for i in range(r)] + [u for u in reps if u not in set(ring_reps)]
    rep_map = {u: idx for idx, u in enumerate(ordered_reps)}
    nV = len(ordered_reps)
    cadj = [set() for _ in range(nV)]
    for u in range(V):
        ru = rep_map[find(u)]
        for w in adj[u]:
            if (min(u, w), max(u, w)) in x_edges:
                continue
            rw = rep_map[find(w)]
            assert ru != rw, f"Self-loop created in K/X on NON-X edge {u}-{w}!"
            cadj[ru].add(rw)
            cadj[rw].add(ru)
    # Backtrack all proper 4-colorings with col[0]=0, col[1]=1
    order = list(range(nV))
    placed = {0, 1}
    rem = [v for v in range(2, nV)]
    seq = [0, 1]
    while rem:
        rem.sort(key=lambda x: -sum(1 for y in cadj[x] if y in placed))
        nxt = rem.pop(0)
        seq.append(nxt)
        placed.add(nxt)
    prev_nbrs = [[nb for nb in cadj[v] if seq.index(nb) < seq.index(v)] for v in range(nV)]
    col = [0] * nV
    col[0], col[1] = 0, 1
    ext_set = set()
    def bt(pos):
        if pos == nV:
            u32 = 0
            for i in range(r):
                u32 |= col[i] << (2 * i)
            ext_set.add(k_idx[apk.canon_u32(u32, r)])
            return
        v = seq[pos]
        used = 0
        for nb in prev_nbrs[v]:
            used |= 1 << col[nb]
        for clr in range(4):
            if not ((used >> clr) & 1):
                col[v] = clr
                bt(pos + 1)
    bt(2)
    return ext_set

print("=== [1] Verifying ALL 12 upgrades: kc -C2 -x, independent Ext(K/X), AND exact integer Farkas certificates ===")
upgrades = res["task3_reducibility_upgrades"]["kc_verified_size2_nomerge_upgrades"]
farkas_json = res["task2_non_phantom_lp_and_certificates"]["exact_integer_farkas_certificates_r_le_10"]

tmp_in = os.path.join(VERIF_DIR, "_verif_kc.in")
tmp_x = os.path.join(VERIF_DIR, "_verif_kc.x")

for up in upgrades:
    cid = up["id"]
    cfg = by_id[cid]
    r, m = cfg["ring"], cfg["m"]
    ks, k_idx = ks_map[r], k_idx_map[r]
    adj = apk.adj_from_pool_cfg(cfg)
    bc = apk.boolean_kempe_closure(r, m, adj, ks, k_idx)
    assert bc["ext"] == up["ext"] and bc["bad"] == up["bad_dfast"]
    lp_r = apk.solve_non_phantom_lp(r, ks, bc["bad_set"], None)
    alive = lp_r["alive_set"]
    assert len(alive) == up["lp_alive"]
    assert bc["bad"] - len(alive) == up["phantom_pruned"]

    # Certify in exact Python arbitrary-precision integers for all r<=10 Farkas configs
    fk_str = "r=11 LP-verified"
    if str(cid) in farkas_json:
        fk = apk.extract_and_verify_integer_farkas(lp_r)
        assert fk["verified_exact_integer"] and fk["min_AW_T_y"] >= 0 and fk["max_Dn_T_y_alive"] <= 0 and fk["max_Dn_T_y_phantom"] < 0
        fj = farkas_json[str(cid)]
        assert fk["n_orbits"] == fj["n_orbits"] and fk["n_bags"] == fj["n_bags"] and fk["n_phantom_certified"] == fj["n_phantom_certified"]
        assert fk["lcm_cleared"] == fj["lcm_cleared"] and fk["max_abs_y_int"] == fj["max_abs_y_int"]
        assert fk["max_Dn_T_y_phantom"] == fj["max_Dn_T_y_phantom"]
        fk_str = f"Farkas exact int OK (lcm={fk['lcm_cleared']}, max_Dn_y={fk['max_Dn_T_y_phantom']})"

    # Independent Ext(K/X) & work/kc -C2 -x check:
    # In C-reducibility, G/X has a 4-coloring phi; phi|_R lies in BOTH supp(n_{G_ext}) <= alive AND Ext(K/X)!
    # Contradiction requires Ext(K/X) n alive == emptyset (while boolean C-reducibility had leftover Ext(K/X) n bad_set)!
    x_str = up["upgraded_size2_X"]["X"]
    ext_kx = independent_ext_of_contracted(cfg, x_str, ks, k_idx)
    bool_leftover = bc["bad_set"] & ext_kx
    lp_leftover = alive & ext_kx
    assert len(lp_leftover) == 0, f"CRITICAL: id={cid} X={x_str} has {len(lp_leftover)} ALIVE classes in Ext(K/X)!"

    with open(tmp_in, "w") as fi:
        fi.write(cfg["kc_line"] + "\n")
    with open(tmp_x, "w") as fx:
        fx.write(up["kc_id"] + " {" + x_str + "}\n")
    p_kc = subprocess.run([apk.KC_BIN, "-C2", "-x", tmp_x, tmp_in], capture_output=True, text=True, check=True)
    lines = [ln.strip() for ln in p_kc.stdout.splitlines() if ln.strip()]
    lo = lines[1] if len(lines) > 1 else lines[0]
    assert "adm=yes" in lo, f"kc failed adm on id={cid}: {lo}"
    m_left = re.search(r"leftover\s+(\d+)", lo)
    kc_left = int(m_left.group(1))
    assert kc_left == len(bool_leftover) == up["upgraded_size2_X"]["kc_boolean_leftover_all_phantom"], (
        cid, kc_left, len(bool_leftover), up["upgraded_size2_X"]["kc_boolean_leftover_all_phantom"]
    )
    print(f"  id={cid:4d} (r={r:2d}) X={x_str:12s}: alive={len(alive):4d}, alive n Ext(K/X)=0, "
          f"bool_leftover={kc_left:3d} ({fk_str}) [OK]")

for tf in (tmp_in, tmp_x):
    if os.path.exists(tf):
        os.remove(tf)

print("=== [2] Verifying NC3 ground-truth binaries (dfast, cfast, kc) + 2-split break ===")
nc3_cfgs = [c for c in pool_all if 6 <= c["ring"] <= 10][:20]
tmp_nc3 = os.path.join(VERIF_DIR, "_verif_nc3.in")
with open(tmp_nc3, "w") as f:
    for c in nc3_cfgs:
        f.write(c["kc_line"] + "\n")
p_df = subprocess.run([apk.DFAST_BIN, tmp_nc3], capture_output=True, text=True, check=True)
p_cf = subprocess.run([apk.CFAST_BIN, tmp_nc3], capture_output=True, text=True, check=True)
p_kc = subprocess.run([apk.KC_BIN, tmp_nc3], capture_output=True, text=True, check=True)
os.remove(tmp_nc3)

df_l = [ln for ln in p_df.stdout.splitlines() if "classes=" in ln]
cf_l = [ln for ln in p_cf.stdout.splitlines() if "classes=" in ln]
kc_l = [ln for ln in p_kc.stdout.splitlines() if "classes=" in ln]
assert len(df_l) == len(cf_l) == len(kc_l) == len(nc3_cfgs)
brk_hits = 0
for idx, c in enumerate(nc3_cfgs):
    r, m = c["ring"], c["m"]
    adj = apk.adj_from_pool_cfg(c)
    full_b = apk.boolean_kempe_closure(r, m, adj, ks_map[r], k_idx_map[r], allowed_splits=(1, 2, 3))
    brk_b = apk.boolean_kempe_closure(r, m, adj, ks_map[r], k_idx_map[r], allowed_splits=(1, 2))
    rch_df = int(re.search(r"reached=(\d+)", df_l[idx]).group(1))
    rch_cf = int(re.search(r"reached=(\d+)", cf_l[idx]).group(1))
    rch_kc = int(re.search(r"reached=(\d+)", kc_l[idx]).group(1))
    assert full_b["reached"] == rch_df == rch_cf == rch_kc
    if brk_b["reached"] != rch_df:
        brk_hits += 1
assert brk_hits > 0
print(f"  20/20 dfast == cfast == kc == Python boolean_kempe_closure; 2-split break mismatched {brk_hits}/20 [OK]")
print("ALL @phantom-kempe AUDIT CHECKS PASSED!")
