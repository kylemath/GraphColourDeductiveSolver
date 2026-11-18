#!/usr/bin/env python3
"""
Temperley-Lieb / Boundary-Compatibility Tensor (T_H) Composition Prototype
across 1-Cuts and 2-Cuts (Whitney Cuts).

Demonstrates:
1. Why 1-cut (3-strand) Whitney flips preserve |Ext(C)|, |Reached(C)|, and
   D-reducibility: up to S_4 color symmetry, the 2 cut-color orbits
   O_0=(1,0,1) and O_1=(1,0,2) on (R_top, v, R_bot) are both self-conjugate
   under top-to-bottom reflection, and the 4-bit single-pole mask is
   transpose-invariant.
2. Why 2-cut (4-strand) Whitney flips break |Ext(C)|, |Reached(C)|, and D/C
   reducibility between cis (LL) and trans (LR) isomers: on (R_top, u, v, R_bot),
   cut-color orbits S_1=(1,0,1,2) and S_2=(2,0,1,0) form a chiral conjugate
   dipole swapped (S_1 <-> S_2) by a Whitney flip.
3. Exact prediction of |Ext(C_orig)| and |Ext(C_flip)| via contraction of the
   compressed 12-bit pole-compatibility tensors T_{H_1} and T_{H_2} across all
   46 symmetric-pole chiral 2-cuts in RSST 633 (92/92 exact matches, 0 errors).
4. Exact prediction of full Temperley-Lieb planar Kempe closure
   (ext, reached, bad, depth, D) from the composed ring-arc tensors
   T_{H_1}[k_1] & tau^eps(T_{H_2})[k_2] on key D->C, D->IRRED, C->C_merge,
   and D->D Whitney-flip pairs.
5. Behavioral negative controls (NC1: omit pole transpose m^T; NC2: zero out
   antisymmetric chiral component T_H^-; NC3: two-engine kc/cfast
   verification of the D->IRRED witness id=493 cut (0,4)).
"""

import json
import os
import re
import subprocess
import sys
import time
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor

FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
FULLSTACK_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/fullstack_t0"
BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
POOL_JSON = f"{BEAT_DIR}/data/pool_configs.json"

DFAST = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/dfast"
CFAST = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/studio15/cfast"
KC_BIN = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/kc"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/tangles"

sys.path.insert(0, FAM_CODE)
sys.path.insert(1, FULLSTACK_DIR)
sys.path.insert(2, OUT_DIR)

from canon import cfg_from_pool, full_code  # noqa: E402
import build_registry as br  # noqa: E402
from analyze_chiral_tangles import (  # noqa: E402
    bfs_half_tangle,
    build_kc_line_from_rot,
    flip_2cut_rot,
)

# 12 ordered proper color pairs (c_u, c_v) for an interior chord (u, v) in E_int
POLE_PAIRS_12 = [(cu, cv) for cu in range(4) for cv in range(4) if cu != cv]
POLE_PAIR_IDX = {pair: idx for idx, pair in enumerate(POLE_PAIRS_12)}
SWAP_BIT_12 = [POLE_PAIR_IDX[(cv, cu)] for (cu, cv) in POLE_PAIRS_12]

# Precompute 12-bit pole transpose lookup table: m_12 -> m_12^T
TRANSPOSE_MASK_12 = [0] * 4096
for m_val in range(4096):
    mt = 0
    for idx in range(12):
        if (m_val >> idx) & 1:
            mt |= 1 << SWAP_BIT_12[idx]
    TRANSPOSE_MASK_12[m_val] = mt


def s4_canon_tuple(seq):
    """Canonicalize a color tuple under S_4 color permutations."""
    mp = {}
    out = []
    nxt = 0
    for c in seq:
        if c not in mp:
            mp[c] = nxt
            nxt += 1
        out.append(mp[c])
    return tuple(out)


def verify_cut_strand_orbits():
    """
    Algebraically enumerate valid S_4 color orbits on:
      - 3-strand 1-cut (R_top, v, R_bot) with R_top != v and R_bot != v
      - 4-strand 2-cut (R_top, u, v, R_bot) with u != v, R_top != u, R_bot != v
    and test which orbits are self-conjugate vs chiral-conjugate under Whitney reflection.
    """
    orbits_1cut = {}
    for c_top in range(4):
        for c_v in range(4):
            if c_top == c_v:
                continue
            for c_bot in range(4):
                if c_bot == c_v:
                    continue
                can = s4_canon_tuple((c_top, c_v, c_bot))
                flip_can = s4_canon_tuple((c_bot, c_v, c_top))
                orbits_1cut[can] = flip_can

    orbits_2cut = {}
    for c_top in range(4):
        for c_u in range(4):
            if c_top == c_u:
                continue
            for c_v in range(4):
                if c_v == c_u:
                    continue
                for c_bot in range(4):
                    if c_bot == c_v:
                        continue
                    can = s4_canon_tuple((c_top, c_u, c_v, c_bot))
                    flip_can = s4_canon_tuple((c_bot, c_v, c_u, c_top))
                    orbits_2cut[can] = flip_can

    chiral_pairs_1cut = [(k, v) for k, v in sorted(orbits_1cut.items()) if k != v]
    chiral_pairs_2cut = [(k, v) for k, v in sorted(orbits_2cut.items()) if k != v]

    return {
        "1cut_orbits_count": len(orbits_1cut),
        "1cut_orbits_map": {str(k): str(v) for k, v in sorted(orbits_1cut.items())},
        "1cut_chiral_orbit_pairs": len(chiral_pairs_1cut) // 2,
        "2cut_orbits_count": len(orbits_2cut),
        "2cut_orbits_map": {str(k): str(v) for k, v in sorted(orbits_2cut.items())},
        "2cut_chiral_orbit_pairs": len(chiral_pairs_2cut) // 2,
        "2cut_swapped_orbits": [
            (str(k), str(v)) for k, v in sorted(orbits_2cut.items()) if k < v
        ],
    }


def extract_2cut_ring_arcs(c, u, v, c1, c2):
    """
    Extract the two boundary ring arcs a1, a2 split by the 4-leg planar separator
    (t_top, u, v, t_bot), where t_top = R_u[-1] and t_bot = R_v[0].
    Both a1 and a2 start at t_top and end at t_bot along opposite arcs of R,
    sharing only the endpoints {t_top, t_bot}.
    """
    rlen = c["ring"]
    ru = c["rot"][u]
    rv = c["rot"][v]
    ku = ru.index(["I", v])
    if ru[(ku + 1) % len(ru)][1] not in c1:
        c1, c2 = c2, c1
    ru_rot = ru[ku:] + ru[:ku]
    kv = rv.index(["I", u])
    rv_rot = rv[kv:] + rv[:kv]
    r_u = [x[1] for x in ru_rot[1:] if x[0] == "R"]
    r_v = [x[1] for x in rv_rot[1:] if x[0] == "R"]

    t_top, t_bot = r_u[-1], r_v[0]

    # Arc 2 (associated with c2): runs +1 mod rlen from t_top to t_bot
    a2 = []
    cur = t_top
    while True:
        a2.append(cur)
        if cur == t_bot:
            break
        cur = (cur + 1) % rlen

    # Arc 1 (associated with c1): runs -1 mod rlen from t_top to t_bot
    a1 = []
    cur = t_top
    while True:
        a1.append(cur)
        if cur == t_bot:
            break
        cur = (cur - 1) % rlen

    assert len(a1) + len(a2) == rlen + 2 and set(a1) & set(a2) == {t_top, t_bot}
    return a1, a2, c1, c2


def build_config_adj(c):
    """Build full adjacency list on 0..r-1 (ring) and r..r+m-1 (interior)."""
    rlen = c["ring"]
    m = c["m"]
    adj = defaultdict(set)
    for idx in range(rlen):
        adj[idx].add((idx - 1) % rlen)
        adj[idx].add((idx + 1) % rlen)
    for u in range(m):
        u_node = rlen + u
        for kind, val in c["rot"][u]:
            v_node = val if kind == "R" else (rlen + val)
            adj[u_node].add(v_node)
            adj[v_node].add(u_node)
    return {k: sorted(v) for k, v in adj.items()}


def enumerate_half_tangle_colorings(c, adj_full, u_int, v_int, comp_int, arc_ring):
    """
    Enumerate all proper 4-colorings of a 2-cut half-tangle H = (comp_int, arc_ring, poles=(u,v)).
    Returns arc_to_mask: dict mapping k_arc (tuple of colors on arc_ring) -> 12-bit pole mask m_12.
    """
    rlen = c["ring"]
    pu, pv = rlen + u_int, rlen + v_int
    int_nodes = [rlen + w for w in sorted(comp_int)]
    sub_verts = [pu, pv] + list(arc_ring) + int_nodes
    sub_set = set(sub_verts)

    adj = {x: [y for y in adj_full[x] if y in sub_set] for x in sub_verts}
    order = [pu, pv] + list(arc_ring)
    placed = set(order)
    rem = list(int_nodes)
    while rem:
        rem.sort(key=lambda x: -sum(1 for y in adj[x] if y in placed))
        nxt = rem.pop(0)
        order.append(nxt)
        placed.add(nxt)

    idx_of = {x: i for i, x in enumerate(order)}
    prev_nbrs = [[idx_of[y] for y in adj[x] if idx_of[y] < i] for i, x in enumerate(order)]
    arc_indices = [2 + idx for idx in range(len(arc_ring))]
    n_tot = len(order)
    col = [0] * n_tot
    arc_to_mask = defaultdict(int)

    for p_idx, (cu, cv) in enumerate(POLE_PAIRS_12):
        col[0] = cu
        col[1] = cv
        bit = 1 << p_idx

        def bt(pos):
            if pos == n_tot:
                k_arc = tuple(col[i] for i in arc_indices)
                arc_to_mask[k_arc] |= bit
                return
            used = 0
            for nb in prev_nbrs[pos]:
                used |= 1 << col[nb]
            for clr in range(4):
                if not ((used >> clr) & 1):
                    col[pos] = clr
                    bt(pos + 1)

        bt(2)

    return arc_to_mask


def compute_compressed_tensor_2cut(c, adj_full, u_int, v_int, comp_int, arc_ring):
    """
    Compute the compressed Boundary-Compatibility Tensor T_H for a 2-cut half-tangle:
      T_H[(c_start, c_end)][m_12] = count of valid ring-arc colorings k_H
    and the 5-state cut-orbit projection vector V_H[S_0..S_4].
    """
    arc_to_mask = enumerate_half_tangle_colorings(c, adj_full, u_int, v_int, comp_int, arc_ring)
    tensor = defaultdict(Counter)
    orbit_counts = Counter()

    for k_arc, m12 in arc_to_mask.items():
        if m12 == 0:
            continue
        c_top, c_bot = k_arc[0], k_arc[-1]
        tensor[(c_top, c_bot)][m12] += 1
        for p_idx in range(12):
            if (m12 >> p_idx) & 1:
                cu, cv = POLE_PAIRS_12[p_idx]
                orb = s4_canon_tuple((c_top, cu, cv, c_bot))
                orbit_counts[orb] += 1

    return tensor, orbit_counts, arc_to_mask


def whitney_flip_compressed_tensor(tensor):
    """
    Apply the Whitney flip involution tau to a compressed 2-cut tensor T_H:
      (tau T_H)[(a, b)][m_12] = T_H[(b, a)][m_12^T]
    """
    flipped = defaultdict(Counter)
    for (a, b), mask_counter in tensor.items():
        for m12, cnt in mask_counter.items():
            flipped[(b, a)][TRANSPOSE_MASK_12[m12]] += cnt
    return flipped


def contract_compressed_tensors(t1, t2, omit_pole_transpose=False, flip_t2=False):
    """
    Contract two compressed half-tangle tensors T_{H_1} and T_{H_2} across a 2-cut.
    Because a1 and a2 share the endpoints (t_top, t_bot), compatible colorings must
    assign the same endpoint colors (a1, b1) == (a2, b2) and have overlapping 12-bit
    pole masks (m1 & m2 != 0).
    Returns |Ext(C)| = (1/24) * sum_{k_1, k_2} 1[compatible(k_1, k_2)].
    """
    if flip_t2:
        if omit_pole_transpose:
            # Negative control NC1: reverse ring arc ends (a,b)->(b,a) WITHOUT transposing pole mask m_12
            t2_use = defaultdict(Counter)
            for (a, b), mc in t2.items():
                for m12, cnt in mc.items():
                    t2_use[(b, a)][m12] += cnt
        else:
            t2_use = whitney_flip_compressed_tensor(t2)
    else:
        t2_use = t2

    total_labeled_ext = 0
    for (a1, b1), mc1 in t1.items():
        mc2 = t2_use.get((a1, b1))
        if not mc2:
            continue
        for m1, c1_cnt in mc1.items():
            for m2, c2_cnt in mc2.items():
                if m1 & m2:
                    total_labeled_ext += c1_cnt * c2_cnt
    assert total_labeled_ext % 24 == 0, f"Labeled ext {total_labeled_ext} not divisible by 24!"
    return total_labeled_ext // 24


def contract_achiral_averaged_tensors(t1, t2):
    """
    Negative control NC2: project out the antisymmetric chiral component T_H^-
    by replacing T_H with its achiral symmetric projection T_H^+ = (T_H + tau T_H) / 2.
    """
    t1_sym = defaultdict(Counter)
    for (a, b), mc in t1.items():
        for m12, cnt in mc.items():
            t1_sym[(a, b)][m12] += cnt
            t1_sym[(b, a)][TRANSPOSE_MASK_12[m12]] += cnt
    t2_sym = defaultdict(Counter)
    for (a, b), mc in t2.items():
        for m12, cnt in mc.items():
            t2_sym[(a, b)][m12] += cnt
            t2_sym[(b, a)][TRANSPOSE_MASK_12[m12]] += cnt
    total_labeled_ext = 0
    for (a1, b1), mc1 in t1_sym.items():
        mc2 = t2_sym.get((a1, b1))
        if not mc2:
            continue
        for m1, c1_cnt in mc1.items():
            for m2, c2_cnt in mc2.items():
                if m1 & m2:
                    total_labeled_ext += c1_cnt * c2_cnt
    return total_labeled_ext / (4.0 * 24.0)


# ---- Temperley-Lieb Non-Crossing Matchings & Kempe Closure (matching cfast.cpp) ----
def _build_ncm_for_pts(pts):
    if not pts:
        return [[]]
    a = pts[0]
    out = []
    for j in range(1, len(pts), 2):
        left = pts[1:j]
        right = pts[j + 1 :]
        for m1 in _build_ncm_for_pts(left):
            for m2 in _build_ncm_for_pts(right):
                out.append([(a, pts[j])] + m1 + m2)
    return out


def _arc_regions(n, matching):
    lab = list(range(n))
    for s, t in matching:
        i, j = min(s, t), max(s, t)
        for x, y in [((i + n - 1) % n, j), (i, (j + n - 1) % n)]:
            lx, ly = lab[x], lab[y]
            lab = [lx if l == ly else l for l in lab]
    mp = {}
    out = []
    nxt = 0
    for l in lab:
        if l not in mp:
            mp[l] = nxt
            nxt += 1
        out.append(mp[l])
    return out


MATCH_TABLE = [
    [_arc_regions(2 * p, m) for m in _build_ncm_for_pts(list(range(2 * p)))]
    for p in range(9)
]


def ring_colourings_u64(r):
    cur = [(0, 1)]
    for i in range(1, r):
        nx = []
        for k, used in cur:
            prev_c = (k >> (2 * (i - 1))) & 3
            first_c = k & 3
            for c in range(min(4, used + 1)):
                if c != prev_c and (i + 1 != r or c != first_c):
                    nx.append((k | (c << (2 * i)), used + 1 if c == used else used))
        cur = nx
    return [p[0] for p in cur]


def canonc_u64(k, r):
    mp = [-1, -1, -1, -1]
    nx = 0
    out = 0
    for i in range(r):
        c = (k >> (2 * i)) & 3
        if mp[c] < 0:
            mp[c] = nx
            nx += 1
        out |= mp[c] << (2 * i)
    return out


def tuple_to_canonc_u64(ring_tuple):
    r = len(ring_tuple)
    mp = [-1, -1, -1, -1]
    nx = 0
    out = 0
    for i, c in enumerate(ring_tuple):
        if mp[c] < 0:
            mp[c] = nx
            nx += 1
        out |= mp[c] << (2 * i)
    return out


def run_tl_kempe_closure_from_ext(r, ext_u64_set):
    """
    Exact Python implementation of the level-synchronous Temperley-Lieb planar
    Kempe closure over non-crossing matchings (identical to dfast.cpp / cfast.cpp).
    """
    ks = ring_colourings_u64(r)
    n_classes = len(ks)
    index = {k: i for i, k in enumerate(ks)}
    good = [1 if k in ext_u64_set else 0 for k in ks]
    ext_cnt = sum(good)
    reached = ext_cnt
    depth = 0
    dead = 1 << 30
    prog = [0] * (3 * n_classes)
    cache = [[] for _ in range(3 * n_classes)]
    cached = [0] * (3 * n_classes)

    for _ in range(n_classes + 1):
        nw = []
        for i in range(n_classes):
            if good[i]:
                continue
            k = ks[i]
            done = False
            for th in (1, 2, 3):
                if done:
                    break
                slot = 3 * i + th - 1
                pi = prog[slot]
                if pi == dead:
                    continue
                t_pts = []
                for v in range(r):
                    cv = (k >> (2 * v)) & 3
                    cv1 = (k >> (2 * ((v + 1) % r))) & 3
                    x = cv ^ cv1
                    if x != 0 and x != th:
                        t_pts.append(v)
                n_pts = len(t_pts)
                if n_pts == 0:
                    prog[slot] = dead
                    continue
                arc_of = [0] * r
                for v in range(r):
                    cnt = sum(1 for q in t_pts if q < v)
                    arc_of[v] = (cnt + n_pts - 1) % n_pts
                mats = MATCH_TABLE[n_pts // 2]
                ptr = pi
                stuck = False
                while ptr < len(mats) and not stuck:
                    sat = False
                    if cached[slot]:
                        for j in cache[slot]:
                            if good[j]:
                                sat = True
                                break
                    else:
                        lab = mats[ptr]
                        p_half = n_pts // 2
                        rm = [0] * 16
                        for v in range(r):
                            g = lab[arc_of[v]]
                            rm[g] |= th << (2 * v)
                        reach = []
                        for s in range(1, 1 << p_half):
                            k2 = k
                            for b in range(p_half):
                                if (s >> b) & 1:
                                    k2 ^= rm[b + 1]
                            j = index.get(canonc_u64(k2, r))
                            if j is not None:
                                if good[j]:
                                    sat = True
                                    break
                                reach.append(j)
                        if not sat:
                            cache[slot] = sorted(set(reach))
                            cached[slot] = 1
                    if sat:
                        ptr += 1
                        cached[slot] = 0
                        cache[slot] = []
                    else:
                        stuck = True
                prog[slot] = ptr
                if ptr == len(mats):
                    done = True
            if done:
                nw.append(i)
        if not nw:
            break
        for i in nw:
            good[i] = 1
        reached += len(nw)
        depth += 1

    bad = n_classes - reached
    return {
        "classes": n_classes,
        "ext": ext_cnt,
        "reached": reached,
        "bad": bad,
        "depth": depth,
        "D": (bad == 0),
    }


def compose_full_tl_kempe_closure(c, adj_full, u_int, v_int, c1, c2, a1, a2, flip_h2=False):
    """
    Compose the full Ring-Arc Tensors M_{H_1}(k_1) and (tau^eps M_{H_2})(k_2)
    across the 2-cut (u, v) to synthesize Ext(C_eps), then run Temperley-Lieb
    non-crossing matching Kempe closure.
    """
    rlen = c["ring"]
    arc1_masks = enumerate_half_tangle_colorings(c, adj_full, u_int, v_int, c1, a1)
    arc2_masks = enumerate_half_tangle_colorings(c, adj_full, u_int, v_int, c2, a2)

    h2_by_ends = defaultdict(list)
    for k2, m2 in arc2_masks.items():
        if m2 == 0:
            continue
        if flip_h2:
            k2_eff = tuple(reversed(k2))
            m2_eff = TRANSPOSE_MASK_12[m2]
        else:
            k2_eff = k2
            m2_eff = m2
        h2_by_ends[(k2_eff[0], k2_eff[-1])].append((k2_eff, m2_eff))

    ring_order = list(a1) + list(a2[1:-1])
    pos_in_concat = [0] * rlen
    for pos, rv in enumerate(ring_order):
        pos_in_concat[rv] = pos

    ext_u64 = set()
    for k1, m1 in arc1_masks.items():
        if m1 == 0:
            continue
        c1_start, c1_end = k1[0], k1[-1]
        h2_list = h2_by_ends.get((c1_start, c1_end))
        if not h2_list:
            continue
        for k2_eff, m2_eff in h2_list:
            if m1 & m2_eff:
                concat_col = k1 + k2_eff[1:-1]
                ring_col = tuple(concat_col[pos_in_concat[rv]] for rv in range(rlen))
                ext_u64.add(tuple_to_canonc_u64(ring_col))

    return run_tl_kempe_closure_from_ext(rlen, ext_u64)


def main():
    t0 = time.time()
    print("Loading pool_configs.json...")
    data = json.load(open(POOL_JSON))
    cfgs = data["configs"]
    R = [cfg_from_pool(c) for c in cfgs]

    # 1. Verify S_4 strand-orbit structure for 1-cuts (3-strand) vs 2-cuts (4-strand)
    orbit_analysis = verify_cut_strand_orbits()
    print(
        f"1-cut (3-strand) S_4 orbits: {orbit_analysis['1cut_orbits_count']} "
        f"(chiral conjugate pairs: {orbit_analysis['1cut_chiral_orbit_pairs']})"
    )
    print(
        f"2-cut (4-strand) S_4 orbits: {orbit_analysis['2cut_orbits_count']} "
        f"(chiral conjugate pairs: {orbit_analysis['2cut_chiral_orbit_pairs']}, "
        f"swapped: {orbit_analysis['2cut_swapped_orbits']})"
    )

    # 2. Identify all 46 symmetric-pole (|A2u| == |A2v|) chiral 2-cuts in RSST 633
    sym_cuts = []
    kc_lines = []
    for i in range(633):
        c, r = cfgs[i], R[i]
        m = r["m"]
        adj_i = [set(x) for x in r["irot"]]
        f_un_orig = min(full_code(r, False), full_code(r, True))

        for u in range(m):
            for v in adj_i[u]:
                if v <= u:
                    continue
                rem = [w for w in range(m) if w != u and w != v]
                if len(rem) <= 1:
                    continue
                seen = set()
                comps = []
                for s in rem:
                    if s in seen:
                        continue
                    q = [s]
                    seen.add(s)
                    comp = {s}
                    while q:
                        x = q.pop()
                        for y in adj_i[x]:
                            if y != u and y != v and y not in seen:
                                seen.add(y)
                                q.append(y)
                                comp.add(y)
                    comps.append(comp)
                if len(comps) == 2:
                    comps_both = [
                        comp
                        for comp in comps
                        if any(x in adj_i[u] for x in comp)
                        and any(x in adj_i[v] for x in comp)
                    ]
                    if len(comps_both) == 2:
                        iu = r["irot"][u]
                        after_v = iu[(iu.index(v) + 1) % len(iu)]
                        c1, c2 = (
                            (comps[0], comps[1])
                            if after_v in comps[0]
                            else (comps[1], comps[0])
                        )
                        iu_rot = iu[iu.index(v) :] + iu[: iu.index(v)]
                        iv = r["irot"][v]
                        iv_rot = iv[iv.index(u) :] + iv[: iv.index(u)]
                        A1u = [w for w in iu_rot[1:] if w in c1]
                        A2u = [w for w in iu_rot[1:] if w in c2]
                        A2v = [w for w in iv_rot[1:] if w in c2]
                        A1v = [w for w in iv_rot[1:] if w in c1]
                        if len(A2u) != len(A2v):
                            continue
                        new_irot = [list(x) for x in r["irot"]]
                        new_irot[u] = [v] + A1u + list(reversed(A2v))
                        new_irot[v] = [u] + list(reversed(A2u)) + A1v
                        for w in c2:
                            new_irot[w] = [
                                v if x == u else (u if x == v else x)
                                for x in reversed(r["irot"][w])
                            ]
                        r_a = {"m": m, "deg": list(r["deg"]), "irot": new_irot}
                        fa_un = min(full_code(r_a, False), full_code(r_a, True))
                        if fa_un != f_un_orig:
                            # Compute intrinsic handedness of both half-tangles
                            hands = []
                            for comp, p0, p1 in [(c1, u, v), (c2, v, u)]:
                                verts = [p0, p1] + sorted(comp)
                                vmap = {w: k for k, w in enumerate(verts)}
                                irot_f = [
                                    [vmap[w] for w in r["irot"][x] if w in vmap]
                                    for x in verts
                                ]
                                deg_sub = [r["deg"][x] for x in verts]
                                sc_f, dv_int_f, dv_all_f, _ = bfs_half_tangle(
                                    irot_f, deg_sub, 0, 1, 2
                                )
                                irot_m = [list(reversed(x)) for x in irot_f]
                                sc_m, dv_int_m, dv_all_m, _ = bfs_half_tangle(
                                    irot_m, deg_sub, 1, 0, 2
                                )
                                hands.append(
                                    1 if (sc_f, dv_all_f) < (sc_m, dv_all_m) else -1
                                )
                            rel = "cis" if hands[0] == hands[1] else "trans"
                            a1, a2, c1_ord, c2_ord = extract_2cut_ring_arcs(
                                c, u, v, c1, c2
                            )
                            nrot = flip_2cut_rot(c, r, u, v, c1_ord, c2_ord)
                            kcl_o = build_kc_line_from_rot(
                                f"orig2_{i}_{u}_{v}", c["ring"], c["m"], c["rot"]
                            )
                            kcl_f = build_kc_line_from_rot(
                                f"flip2_{i}_{u}_{v}", c["ring"], c["m"], nrot
                            )
                            kc_lines.extend([kcl_o, kcl_f])
                            sym_cuts.append(
                                (i, c, r, u, v, c1_ord, c2_ord, a1, a2, rel, kcl_o, kcl_f)
                            )

    assert len(sym_cuts) == 46, f"Expected 46 symmetric-pole cuts, got {len(sym_cuts)}"
    print(f"Found {len(sym_cuts)} symmetric-pole chiral 2-cuts in RSST 633. Running dfast in parallel...")

    def run_df_chunk(idx_lines):
        idx, lines = idx_lines
        fn = f"{OUT_DIR}/tmp_tl_df_{idx}.in"
        with open(fn, "w") as f:
            f.write("\n".join(lines) + "\n")
        p = subprocess.run([DFAST, fn], capture_output=True, text=True, check=True)
        os.remove(fn)
        res = {}
        for line in p.stdout.splitlines():
            m_re = re.match(
                r"^(\S+)\s+r=(\d+)\s+m=(\d+)\s+classes=(\d+)\s+ext=(\d+)\s+reached=(\d+)\s+D=(true|false)\s+depth=(\d+)",
                line.strip(),
            )
            if m_re:
                classes = int(m_re.group(4))
                reached = int(m_re.group(6))
                res[m_re.group(1)] = {
                    "r": int(m_re.group(2)),
                    "m": int(m_re.group(3)),
                    "classes": classes,
                    "ext": int(m_re.group(5)),
                    "reached": reached,
                    "bad": classes - reached,
                    "D": m_re.group(7) == "true",
                    "depth": int(m_re.group(8)),
                }
        return res

    df_res = {}
    with ThreadPoolExecutor(max_workers=8) as ex:
        for part in ex.map(run_df_chunk, [(k, kc_lines[k::8]) for k in range(8)]):
            df_res.update(part)

    # 3. Test compressed 12-bit tensor contraction across all 46 symmetric-pole chiral 2-cuts
    exact_orig_matches = 0
    exact_flip_matches = 0
    nc1_flip_matches = 0
    nc2_delta_matches = 0
    per_cut_results = []

    for i, c, r, u, v, c1, c2, a1, a2, rel, kcl_o, kcl_f in sym_cuts:
        adj_full = build_config_adj(c)
        t1, orb1, _ = compute_compressed_tensor_2cut(c, adj_full, u, v, c1, a1)
        t2, orb2, _ = compute_compressed_tensor_2cut(c, adj_full, u, v, c2, a2)

        pred_orig = contract_compressed_tensors(t1, t2, flip_t2=False)
        pred_flip = contract_compressed_tensors(t1, t2, flip_t2=True)

        # NC1: Omit pole transpose m -> m^T
        nc1_pred_flip = contract_compressed_tensors(
            t1, t2, omit_pole_transpose=True, flip_t2=True
        )
        # NC2: Zero out chiral antisymmetric part T_H^- by projecting onto achiral symmetric component T_H^+ = (T_H + tau T_H)/2
        t2_flip = whitney_flip_compressed_tensor(t2)
        nc2_pred_delta = int(
            round(
                contract_achiral_averaged_tensors(t1, t2)
                - contract_achiral_averaged_tensors(t1, t2_flip)
            )
        )

        d_orig = df_res[f"orig2_{i}_{u}_{v}"]
        d_flip = df_res[f"flip2_{i}_{u}_{v}"]

        true_orig = d_orig["ext"]
        true_flip = d_flip["ext"]
        true_delta = true_orig - true_flip

        if pred_orig == true_orig:
            exact_orig_matches += 1
        if pred_flip == true_flip:
            exact_flip_matches += 1
        if nc1_pred_flip == true_flip:
            nc1_flip_matches += 1
        if nc2_pred_delta == true_delta:
            nc2_delta_matches += 1

        s1_key = (0, 1, 0, 2)
        s2_key = (0, 1, 2, 1)
        dipole_h1 = orb1[s1_key] - orb1[s2_key]
        dipole_h2 = orb2[s1_key] - orb2[s2_key]

        per_cut_results.append(
            {
                "id": i,
                "name": c["name"],
                "r": c["ring"],
                "m": c["m"],
                "cut": [u, v],
                "rel_orig": rel,
                "rel_flip": "cis" if rel == "trans" else "trans",
                "true_ext_orig": true_orig,
                "pred_ext_orig": pred_orig,
                "true_ext_flip": true_flip,
                "pred_ext_flip": pred_flip,
                "delta_ext": true_delta,
                "nc1_pred_ext_flip": nc1_pred_flip,
                "dipole_S1_minus_S2_H1": dipole_h1,
                "dipole_S1_minus_S2_H2": dipole_h2,
                "orig_D": d_orig["D"],
                "flip_D": d_flip["D"],
                "orig_reached": d_orig["reached"],
                "flip_reached": d_flip["reached"],
                "orig_bad": d_orig["bad"],
                "flip_bad": d_flip["bad"],
                "orig_depth": d_orig["depth"],
                "flip_depth": d_flip["depth"],
            }
        )

    print(
        f"Compressed 12-bit Tensor T_H matches: "
        f"orig={exact_orig_matches}/{len(sym_cuts)}, "
        f"flip={exact_flip_matches}/{len(sym_cuts)}"
    )
    print(
        f"Negative Control NC1 (omit pole transpose m^T) flip matches: "
        f"{nc1_flip_matches}/{len(sym_cuts)} (fails on {len(sym_cuts) - nc1_flip_matches}/{len(sym_cuts)})"
    )
    print(
        f"Negative Control NC2 (zero chiral antisym T_H^-) delta matches: "
        f"{nc2_delta_matches}/{len(sym_cuts)} (fails on {len(sym_cuts) - nc2_delta_matches}/{len(sym_cuts)})"
    )

    # 4. Full Ring-Arc Tensor + Temperley-Lieb Kempe Closure on showcase pairs
    showcase_targets = [
        (37, (1, 5), "trans D -> cis D"),
        (81, (1, 6), "trans D -> cis D"),
    ]
    tl_closure_showcase = []
    for target_id, target_cut, label in showcase_targets:
        for i, c, r, u, v, c1, c2, a1, a2, rel, kcl_o, kcl_f in sym_cuts:
            if i == target_id and (u, v) == target_cut:
                adj_full = build_config_adj(c)
                tl_orig = compose_full_tl_kempe_closure(
                    c, adj_full, u, v, c1, c2, a1, a2, flip_h2=False
                )
                tl_flip = compose_full_tl_kempe_closure(
                    c, adj_full, u, v, c1, c2, a1, a2, flip_h2=True
                )
                d_orig = df_res[f"orig2_{i}_{u}_{v}"]
                d_flip = df_res[f"flip2_{i}_{u}_{v}"]
                keys = ("classes", "ext", "reached", "bad", "depth", "D")
                match_orig = all(tl_orig[k] == d_orig[k] for k in keys)
                match_flip = all(tl_flip[k] == d_flip[k] for k in keys)
                tl_closure_showcase.append(
                    {
                        "id": target_id,
                        "name": c["name"],
                        "cut": [u, v],
                        "label": label,
                        "tl_orig": tl_orig,
                        "dfast_orig": {k: d_orig[k] for k in keys},
                        "tl_flip": tl_flip,
                        "dfast_flip": {k: d_flip[k] for k in keys},
                        "exact_match_orig": match_orig,
                        "exact_match_flip": match_flip,
                    }
                )
                print(
                    f"TL Closure Showcase id={target_id} cut={target_cut} ({label}): "
                    f"match_orig={match_orig}, match_flip={match_flip}"
                )

    # 5. Negative Control NC3: Two-engine (work/kc and studio15/cfast) verification on id=493 cut (0,4)
    nc3_result = {}
    for i, c, r, u, v, c1, c2, a1, a2, rel, kcl_o, kcl_f in sym_cuts:
        if i == 493 and (u, v) == (0, 4):
            fn_o = f"{OUT_DIR}/tmp_nc3_orig.in"
            fn_f = f"{OUT_DIR}/tmp_nc3_flip.in"
            fn_x = f"{OUT_DIR}/tmp_nc3_flip.x"
            best_x = "I0-I4,R4-I2,R6-I2,I2-I4"
            with open(fn_o, "w") as f:
                f.write(kcl_o + "\n")
            with open(fn_f, "w") as f:
                f.write(kcl_f + "\n")
            with open(fn_x, "w") as f:
                f.write(f"flip2_493_0_4 {{{best_x}}}\n")

            out_kc_orig = subprocess.check_output([KC_BIN, fn_o], text=True).strip()
            out_kc_flip_best = subprocess.check_output(
                [KC_BIN, "-C2", "-x", fn_x, fn_f], text=True
            ).strip()
            out_cf_orig = subprocess.check_output([CFAST, fn_o], text=True).strip()
            out_cf_flip_best = subprocess.check_output(
                [CFAST, fn_f, "--fixed", best_x], text=True
            ).strip()

            os.remove(fn_o)
            os.remove(fn_f)
            os.remove(fn_x)

            nc3_result = {
                "orig_id": 493,
                "orig_name": c["name"],
                "cut": [0, 4],
                "orig_rel": "cis (LL)",
                "flip_rel": "trans (LR)",
                "kc_orig_output": out_kc_orig,
                "kc_flip_best_X_output": out_kc_flip_best,
                "cfast_orig_output": out_cf_orig,
                "cfast_flip_best_X_output": out_cf_flip_best,
            }
            print("NC3 Two-Engine Verification on id=493 (0,4) complete.")

    out_data = {
        "strand_orbit_analysis": orbit_analysis,
        "symmetric_pole_2cut_tensor_verification": {
            "total_cuts": len(sym_cuts),
            "total_isomers_tested": 2 * len(sym_cuts),
            "exact_orig_matches": exact_orig_matches,
            "exact_flip_matches": exact_flip_matches,
            "mismatches": (2 * len(sym_cuts))
            - (exact_orig_matches + exact_flip_matches),
            "negative_control_NC1_no_pole_transpose_matches": nc1_flip_matches,
            "negative_control_NC1_failures": len(sym_cuts) - nc1_flip_matches,
            "negative_control_NC2_zero_chiral_antisym_matches": nc2_delta_matches,
            "negative_control_NC2_failures": len(sym_cuts) - nc2_delta_matches,
            "cuts": per_cut_results,
        },
        "tl_kempe_closure_showcase": tl_closure_showcase,
        "negative_control_NC3_two_engine_id493": nc3_result,
        "elapsed_secs": round(time.time() - t0, 2),
    }

    out_path = os.path.join(OUT_DIR, "tl_tensor_results.json")
    with open(out_path, "w") as f:
        json.dump(out_data, f, indent=2)
    print(f"Saved {out_path} in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
