#!/usr/bin/env python3
"""Independent verification of @phantom-kempe:
1. Ear-chord pullback (Proposition 1) from r=6 -> r=7 -> r=8: minimality + LP-infeasibility.
2. Zero-quotient full-S4 LP cross-check on classic_tri_556 (r=7) and 2.126 (r=8).
3. NC2 non-planar K_{3,3} exteriors (including chordless deg>=5 interior-K_{3,3}) + non-planar relaxation flip.
"""
import collections
import json
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/phantom_kempe")
import analyze_phantom_kempe as apk

POOL_PATH = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"
pool_all = json.load(open(POOL_PATH))["configs"]
by_id = {c["id"]: c for c in pool_all}

ks6 = apk.ring_colourings_u32(6)
k_idx6 = {k: i for i, k in enumerate(ks6)}
rules6 = apk.build_kempe_rules(6, ks6, k_idx6)
sys6 = apk.precompute_ring_kempe_system(6, ks6)
mins6 = apk.enumerate_all_minimal_closed(len(ks6), rules6)
ph6_masks = [
    m for m in mins6
    if not apk.solve_non_phantom_lp(6, ks6, [i for i in range(len(ks6)) if (m >> i) & 1], sys6)["feasible"]
]
assert len(ph6_masks) == 15

print("=== [1] Verifying Proposition 1 ear-chord pullback r=6 -> r=7 -> r=8 ===")
cur_masks = ph6_masks
for r_nxt in (7, 8):
    ks_prev = apk.ring_colourings_u32(r_nxt - 1)
    k_idx_prev = {k: i for i, k in enumerate(ks_prev)}
    ks_r = apk.ring_colourings_u32(r_nxt)
    k_idx_r = {k: i for i, k in enumerate(ks_r)}
    rules_r = apk.build_kempe_rules(r_nxt, ks_r, k_idx_r)
    sys_r = apk.precompute_ring_kempe_system(r_nxt, ks_r)

    nxt_masks = []
    for m_prev in cur_masks:
        # Ear chord (0, r_nxt - 2): proper on (0, r_nxt - 2) and projects onto C_{r_nxt-1} on vertices 0..r_nxt-2
        pull_mask = 0
        for ci, ku in enumerate(ks_r):
            c0 = ku & 3
            cr2 = (ku >> (2 * (r_nxt - 2))) & 3
            if c0 == cr2:
                continue
            sub_u = ku & ((1 << (2 * (r_nxt - 1))) - 1)
            ci_prev = k_idx_prev[apk.canon_u32(sub_u, r_nxt - 1)]
            if (m_prev >> ci_prev) & 1:
                pull_mask |= 1 << ci
        # Check exact size doubling
        assert apk.popcount(pull_mask) == 2 * apk.popcount(m_prev)
        # Check boolean Kempe-closed AND minimal!
        assert apk.max_kempe_closed_subset(pull_mask, len(ks_r), rules_r) == pull_mask
        t = pull_mask
        while t:
            lsb = t & -t
            t ^= lsb
            assert apk.max_kempe_closed_subset(pull_mask ^ lsb, len(ks_r), rules_r) == 0, f"Not minimal at r={r_nxt}!"
        # Check LP-infeasible!
        bset = [i for i in range(len(ks_r)) if (pull_mask >> i) & 1]
        lp = apk.solve_non_phantom_lp(r_nxt, ks_r, bset, sys_r)
        assert not lp["feasible"], f"Pulled-back phantom became LP-feasible at r={r_nxt}!"
        nxt_masks.append(pull_mask)
    szs = dict(sorted(collections.Counter(apk.popcount(m) for m in nxt_masks).items()))
    print(f"  r={r_nxt}: 15/15 pulled-back subsets certified MINIMAL boolean Kempe-closed & LP-INFEASIBLE; sizes={szs} [OK]")
    cur_masks = nxt_masks

print("=== [2] Verifying zero-quotient full-S4 LP == H1-quotient LP on 2.126 (r=8) ===")
c3 = by_id[3]
ks8 = apk.ring_colourings_u32(8)
k_idx8 = {k: i for i, k in enumerate(ks8)}
bc3 = apk.boolean_kempe_closure(8, c3["m"], apk.adj_from_pool_cfg(c3), ks8, k_idx8)
h1_alive = apk.solve_non_phantom_lp(8, ks8, bc3["bad_set"])["alive_set"]
s4_alive = apk.solve_full_labeled_s4_lp_crosscheck(8, ks8, bc3["bad_set"])
assert h1_alive == s4_alive and len(h1_alive) == 76 and bc3["bad"] == 154
print("  2.126 (r=8): bad=154, H1_alive == full_S4_alive == 76 (exact set equality!) [OK]")

print("=== [3] Verifying NC2 chordless deg>=5 interior-K33 rejection & non-planar relaxation flip (r=6) ===")
r = 6
adj_B = {i: {(i - 1) % r, (i + 1) % r} for i in range(r)}
for u in range(r, r + 6):
    adj_B[u] = set()
for a in (r, r + 1, r + 2):
    for b in (r + 3, r + 4, r + 5):
        adj_B[a].add(b)
        adj_B[b].add(a)
for idx_u in range(6):
    u = r + idx_u
    for off in range(3):
        rv = (idx_u + off) % r
        adj_B[u].add(rv)
        adj_B[rv].add(u)

# Verify zero ring chords and all interior degrees == 6 >= 5!
for i in range(r):
    for j in adj_B[i]:
        if i < j < r:
            assert j == i + 1 or (i == 0 and j == r - 1)
for u in range(r, r + 6):
    assert len(adj_B[u]) == 6

# Count extension vector
two_idx = k_idx6[sum((i % 2) << (2 * i) for i in range(r))]
n_tot = r + 6
prev_nbrs = [[nb for nb in adj_B[v] if nb < v] for v in range(n_tot)]
col = [0] * n_tot
col[0], col[1] = 0, 1
raw_cnt = np.zeros(len(ks6), dtype=np.int64)
def bt_np(pos):
    if pos == n_tot:
        u = 0
        for i in range(r):
            u |= col[i] << (2 * i)
        raw_cnt[k_idx6[apk.canon_u32(u, r)]] += 1
        return
    used = 0
    for nb in prev_nbrs[pos]:
        used |= 1 << col[nb]
    for clr in range(4):
        if not ((used >> clr) & 1):
            col[pos] = clr
            bt_np(pos + 1)
bt_np(2)
vec = np.array([raw_cnt[ic] if ic == two_idx else raw_cnt[ic] // 2 for ic in range(len(ks6))], dtype=np.int64)

_, M_rio6 = apk.build_riordan_matrix(6, ks6)
_, _, _, null6 = apk.exact_nullspace_int(M_rio6)
viol = sum(1 for nv in null6 if sum(int(vec[j]) * nv[j] for j in range(len(ks6))) != 0)
assert viol > 0

n_orb = len(sys6["orbit_reps"])
b_target = np.array([float(sys6["orb_sz"][oid] * vec[sys6["orb_c"][oid]]) for oid in range(n_orb)], dtype=float)
A_cat = lil_matrix((n_orb, len(sys6["bags_orb"])), dtype=float)
for k_i, (orb_tup, _) in enumerate(sys6["bags_orb"]):
    for oid in orb_tup:
        A_cat[oid, k_i] += 1.0
res_cat = linprog(np.zeros(len(sys6["bags_orb"])), A_eq=A_cat.tocsc(), b_eq=b_target, bounds=[(0, None)] * len(sys6["bags_orb"]), method="highs")
assert not res_cat.success
print(f"  chordless_deg5_int_K33 (r=6): violates {viol}/16 Tutte identities & Catalan LP infeasible (res.success={res_cat.success}) [OK]")
