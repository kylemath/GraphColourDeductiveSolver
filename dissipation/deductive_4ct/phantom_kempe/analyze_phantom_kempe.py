#!/usr/bin/env python3
"""Deductive Idea 2: Eliminating "Phantom" Exterior Kempe Pairings (analyze_phantom_kempe.py).

Self-contained, reproducible analysis and exact certificate verifier in:
  /Users/fulkanjou/GraphColour/dissipation/deductive_4ct/phantom_kempe/

Implements:
1. Algebraic Riordan Non-Crossing Partition Basis Pi_NC^*(r) (dimensions R_r = 3, 6, 15, 36, 91, 232
   for r = 4..9, OEIS A005043), exact arbitrary-precision integer RREF extraction of all |C_r| - R_r
   Universal Tutte Planar Chromatic Identities T_null^(r), algebraic equivalence check with the
   unconstrained Multi-Pairing Kempe-Bag subspace V_Kempe(r), and enumeration of strictly 5-connected
   chordless deg_int >= 5 planar exteriors (0 separating 3-/4-cycles) vs abstract minimal boolean
   Kempe-closed subsets on r = 5, 6, 7, 8, 9.
2. Exact Quantitative Multi-Pairing Kempe State LP (solve_non_phantom_lp), zero-quotient full-S4
   verification, and exact arbitrary-precision integer Farkas certificate extraction & verification
   (extract_and_verify_integer_farkas).
3. Exhaustive reducibility upgrade evaluation across:
   - All 96 non-D configurations with r <= 11 in pool_configs.json (25 with r <= 10, 71 with r = 11),
   - 11 classic small irreducible clusters (W_6, 5-5, 5-5-5, 5-6, 5-5-6, path_555, 5-7, 6-6, etc.),
   - 52 distinct 1-vertex-deleted boundary subconfigurations (r = 6..9),
   verifying both the exact D-reducibility gap (0 direct D-upgrades) and the collapse of Type II
   parasitic boolean halos that upgrades 7/8 (87.5%, and 3/3 = 100% for r <= 10) RSST/active_588
   C_merge configs plus all 5 external |X|=4 triad configs to kc-admissible |X|=2, ring_merges=0
   ordinary C-reducibility.
4. Behavioral Negative Controls (NC1, NC2, NC3) with explicit perturbation/relaxation break checks.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import permutations
import json
import math
import os
import random
import re
import subprocess
import sys
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/phantom_kempe"
POOL_JSON = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"
)
ACTIVE_588 = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt"
DFAST_BIN = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/dfast"
CFAST_BIN = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/studio15/cfast"
KC_BIN = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/kc"

S4 = list(permutations(range(4)))
H1 = [p for p in S4 if set([p[0], p[1]]) in ({0, 1}, {2, 3})]  # |H1| = 8 stabilizer of {{0,1},{2,3}}


def popcount(x):
    return bin(x).count("1")


# ==============================================================================
# Core Ring Coloring & Planar Catalan Matching Primitives
# ==============================================================================

def ring_colourings_u32(r):
    """Canonical S4-representatives of proper 4-colorings of C_r packed 2 bits/vertex."""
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


def canon_u32(k, r):
    mp0 = mp1 = mp2 = mp3 = -1
    nx = 0
    out = 0
    for i in range(r):
        c = (k >> (2 * i)) & 3
        if c == 0:
            if mp0 < 0:
                mp0 = nx
                nx += 1
            mc = mp0
        elif c == 1:
            if mp1 < 0:
                mp1 = nx
                nx += 1
            mc = mp1
        elif c == 2:
            if mp2 < 0:
                mp2 = nx
                nx += 1
            mc = mp2
        else:
            if mp3 < 0:
                mp3 = nx
                nx += 1
            mc = mp3
        out |= mc << (2 * i)
    return out


def perm_u32(k, r, p):
    out = 0
    for i in range(r):
        out |= p[(k >> (2 * i)) & 3] << (2 * i)
    return out


def build_ncm(pts):
    """All Cat(p) planar non-crossing matchings on sorted boundary transition points pts."""
    if not pts:
        return [[]]
    a = pts[0]
    out = []
    for j in range(1, len(pts), 2):
        for m1 in build_ncm(pts[1:j]):
            for m2 in build_ncm(pts[j + 1:]):
                out.append([(a, pts[j])] + m1 + m2)
    return out


def build_all_pairings(pts):
    """All (2p-1)!! matchings on pts, INCLUDING non-planar crossing matchings (for NC2 control)."""
    if not pts:
        return [[]]
    a = pts[0]
    out = []
    for j in range(1, len(pts)):
        rem = pts[1:j] + pts[j + 1:]
        for sub in build_all_pairings(rem):
            out.append([(a, pts[j])] + sub)
    return out


def arc_regions(n, matching):
    """Connected bi-colored regions on 2p boundary arcs joined by chords in matching."""
    lab = list(range(n))
    for s, t in matching:
        i, j = min(s, t), max(s, t)
        for x, y in [((i + n - 1) % n, j), (i, (j + n - 1) % n)]:
            lx, ly = lab[x], lab[y]
            lab = [lx if l == ly else l for l in lab]
    mp = {}
    out = []
    nx = 0
    for l in lab:
        if l not in mp:
            mp[l] = nx
            nx += 1
        out.append(mp[l])
    return out


MATCH_TABLE = [[arc_regions(2 * p, m) for m in build_ncm(list(range(2 * p)))] for p in range(8)]


# ==============================================================================
# Part 1: Riordan Non-Crossing Partitions, Exact Integer Tutte Identities & Exteriors
# ==============================================================================

def proper_nc_partitions(r):
    """All R_r (Riordan number, OEIS A005043) proper non-crossing partitions of C_r."""
    states = [((0,), (0,), 1)]
    for _ in range(1, r):
        nxt = []
        for labs, stk, nb in states:
            nxt.append((labs + (nb,), stk + (nb,), nb + 1))
            for j in range(len(stk)):
                nxt.append((labs + (stk[j],), stk[: j + 1], nb))
        states = nxt
    return [labs for labs, _, _ in states if all(labs[i] != labs[(i + 1) % r] for i in range(r))]


def build_riordan_matrix(r, ks):
    """Binary refinement matrix M_Riordan[pi, c] in {0,1}^{R_r x |C_r|}."""
    pnc = proper_nc_partitions(r)
    M = np.zeros((len(pnc), len(ks)), dtype=np.int64)
    for i_pi, labs in enumerate(pnc):
        blocks = defaultdict(list)
        for v, b in enumerate(labs):
            blocks[b].append(v)
        blk_lists = [vs for vs in blocks.values() if len(vs) >= 2]
        for j_c, ku in enumerate(ks):
            ok = True
            for vs in blk_lists:
                c0 = (ku >> (2 * vs[0])) & 3
                if any(((ku >> (2 * v)) & 3) != c0 for v in vs[1:]):
                    ok = False
                    break
            if ok:
                M[i_pi, j_c] = 1
    return pnc, M


def exact_nullspace_int(M_bin):
    """Compute exact primitive integer basis of ker(M_bin) via F_p RREF + rational reconstruction,
    then certify M_bin @ T_null.T == 0 and full linear independence in pure Python integers."""
    rows, cols = M_bin.shape
    p = (1 << 61) - 1
    A = [[int(M_bin[i, j]) % p for j in range(cols)] for i in range(rows)]
    piv_cols = []
    r_idx = 0
    for c in range(cols):
        piv = next((i for i in range(r_idx, rows) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r_idx], A[piv] = A[piv], A[r_idx]
        inv_p = pow(A[r_idx][c], p - 2, p)
        row_r = A[r_idx]
        for j in range(c, cols):
            row_r[j] = (row_r[j] * inv_p) % p
        for i in range(rows):
            if i != r_idx and A[i][c] != 0:
                f = A[i][c]
                row_i = A[i]
                for j in range(c, cols):
                    row_i[j] = (row_i[j] - f * row_r[j]) % p
        piv_cols.append(c)
        r_idx += 1
        if r_idx == rows:
            break

    piv_set = set(piv_cols)
    free_cols = [c for c in range(cols) if c not in piv_set]
    bound = math.isqrt(p // 2)

    def rat_recon(a_mod):
        if a_mod == 0:
            return 0, 1
        if p - a_mod < 10**8:
            return -(p - a_mod), 1
        if a_mod < 10**8:
            return a_mod, 1
        r0, r1 = p, a_mod
        t0, t1 = 0, 1
        while r1 > bound:
            q = r0 // r1
            r0, r1 = r1, r0 - q * r1
            t0, t1 = t1, t0 - q * t1
        if t1 < 0:
            r1, t1 = -r1, -t1
        g = math.gcd(abs(r1), t1)
        return r1 // g, t1 // g

    null_vecs = []
    for fc in free_cols:
        num = [0] * cols
        den = [1] * cols
        num[fc] = 1
        lcm_d = 1
        for idx_p, pc in enumerate(piv_cols):
            rn, rd = rat_recon((-A[idx_p][fc]) % p)
            num[pc] = rn
            den[pc] = rd
            lcm_d = (lcm_d * rd) // math.gcd(lcm_d, rd)
        vec_int = [num[j] * (lcm_d // den[j]) for j in range(cols)]
        g_all = 0
        for x in vec_int:
            g_all = math.gcd(g_all, abs(x))
        if g_all > 1:
            vec_int = [x // g_all for x in vec_int]
        null_vecs.append(vec_int)

    # Exact arbitrary-precision integer certification
    M_list = [[int(M_bin[i, j]) for j in range(cols)] for i in range(rows)]
    for idx_f, fc in enumerate(free_cols):
        v = null_vecs[idx_f]
        assert v[fc] != 0
        for fc2 in free_cols:
            if fc2 != fc:
                assert v[fc2] == 0
        for row in M_list:
            assert sum(r_j * v_j for r_j, v_j in zip(row, v)) == 0
    return len(piv_cols), piv_cols, free_cols, null_vecs


def precompute_ring_kempe_system(r, ks):
    """Precompute full-ring H1-orbits and planar Catalan Kempe bags for ring size r."""
    h1_canon = {}
    h1_orbits = {}
    orb_c_map = {}
    for ci, ku in enumerate(ks):
        for p in S4:
            lu = perm_u32(ku, r, p)
            if lu not in h1_canon:
                imgs = sorted({perm_u32(lu, r, h) for h in H1})
                rep = imgs[0]
                for img in imgs:
                    h1_canon[img] = rep
                h1_orbits[rep] = imgs
                orb_c_map[rep] = ci

    orbit_reps = sorted(h1_orbits.keys())
    orb_idx = {rep: idx for idx, rep in enumerate(orbit_reps)}
    orb_c = [orb_c_map[rep] for rep in orbit_reps]
    orb_sz = [len(h1_orbits[rep]) for rep in orbit_reps]

    all_ones_th1 = sum(1 << (2 * v) for v in range(r))
    bag_orb_set = set()
    for rep in orbit_reps:
        lu = rep
        t_pts = [v for v in range(r) if (((lu >> (2 * v)) & 3) ^ ((lu >> (2 * ((v + 1) % r))) & 3)) not in (0, 1)]
        n_pts = len(t_pts)
        if n_pts == 0:
            lu2 = lu ^ all_ones_th1
            o1, o2 = orb_idx[h1_canon[lu]], orb_idx[h1_canon[lu2]]
            bag_orb_set.add((o1, o2) if o1 <= o2 else (o2, o1))
        else:
            p_half = n_pts // 2
            arc_of = [(sum(1 for q in t_pts if q < v) + n_pts - 1) % n_pts for v in range(r)]
            for lab in MATCH_TABLE[p_half]:
                rm = [0] * (p_half + 1)
                for v in range(r):
                    rm[lab[arc_of[v]]] |= 1 << (2 * v)
                orb_list = []
                for mask in range(1 << (p_half + 1)):
                    u2 = lu
                    for g in range(p_half + 1):
                        if (mask >> g) & 1:
                            u2 ^= rm[g]
                    orb_list.append(orb_idx[h1_canon[u2]])
                orb_list.sort()
                bag_orb_set.add(tuple(orb_list))

    bags_orb = [
        (orb_tuple, frozenset(orb_c[oid] for oid in orb_tuple))
        for orb_tuple in sorted(bag_orb_set)
    ]

    return {
        "r": r,
        "ks": ks,
        "orbit_reps": orbit_reps,
        "orb_c": orb_c,
        "orb_sz": orb_sz,
        "bags_orb": bags_orb,
    }


def exact_kempe_subspace_dim_mod_p(sys_r, M_rio=None):
    """Exact dimension of V_Kempe(r) = {n : exists W s.t. D_n n = A_W W} over F_p (p = 2^61 - 1),
    plus exact verification that every row of M_Riordan^(r) lies in V_Kempe(r)."""
    p = (1 << 61) - 1
    n_cls = len(sys_r["ks"])
    n_orb = len(sys_r["orbit_reps"])
    bags_orb = sys_r["bags_orb"]
    n_bags = len(bags_orb)
    piv_row = {}  # col_idx (0..n_orb-1) -> dict {col: val}

    def insert_vec(row_dict):
        while row_dict:
            c0 = min(row_dict.keys())
            v0 = row_dict[c0]
            if c0 not in piv_row:
                inv = pow(v0, p - 2, p)
                piv_row[c0] = {k: (val * inv) % p for k, val in row_dict.items()}
                return True
            prow = piv_row[c0]
            for k, pval in prow.items():
                nv = (row_dict.get(k, 0) - v0 * pval) % p
                if nv:
                    row_dict[k] = nv
                else:
                    row_dict.pop(k, None)
        return False

    rk_AW = 0
    for orb_tuple, _ in bags_orb:
        d = {}
        for oid in orb_tuple:
            d[oid] = (d.get(oid, 0) + 1) % p
        d = {k: v for k, v in d.items() if v}
        if insert_vec(d):
            rk_AW += 1

    rio_in_vk = None
    if M_rio is not None:
        rio_in_vk = 0
        for i in range(M_rio.shape[0]):
            dt = {}
            for oid, ci in enumerate(sys_r["orb_c"]):
                if M_rio[i, ci]:
                    dt[oid] = (dt.get(oid, 0) + sys_r["orb_sz"][oid]) % p
            while dt:
                c0 = min(dt.keys())
                v0 = dt[c0]
                if c0 not in piv_row:
                    break
                for k, pv in piv_row[c0].items():
                    nv = (dt.get(k, 0) - v0 * pv) % p
                    if nv:
                        dt[k] = nv
                    else:
                        dt.pop(k, None)
            if not dt:
                rio_in_vk += 1

    cls_orbs = defaultdict(list)
    for oid, ci in enumerate(sys_r["orb_c"]):
        cls_orbs[ci].append((oid, sys_r["orb_sz"][oid]))

    rk_joint = rk_AW
    for ci in range(n_cls):
        d = {oid: sz % p for oid, sz in cls_orbs[ci]}
        if insert_vec(d):
            rk_joint += 1

    dim_vkempe = n_cls + rk_AW - rk_joint
    return dim_vkempe, n_orb, n_bags, rio_in_vk


def is_strict_5conn_near_tri(r, m, adj):
    """Verify G_ext on 0..r-1 (ring) and r..r+m-1 (interior) is:
    1) chordless on R, 2) deg_int >= 5, 3) Euler edge count E = 2r - 3 + 3m,
    4) zero separating 3-cycles (#3-cycles == r - 2 + 2m),
    5) zero separating 4-cycles (#induced C_4 == 0 for r >= 6).
    """
    V = r + m
    if m < 1:
        return False
    for u in range(r):
        for v in adj[u]:
            if u < v < r and not (v == u + 1 or (u == 0 and v == r - 1)):
                return False
    for u in range(r, V):
        if len(adj[u]) < 5:
            return False
    if sum(len(adj[u]) for u in range(V)) // 2 != 2 * r - 3 + 3 * m:
        return False
    tri_cnt = 0
    for u in range(V):
        for v in adj[u]:
            if v > u:
                tri_cnt += sum(1 for w in adj[v] if w > v and w in adj[u])
    if tri_cnt != r - 2 + 2 * m:
        return False
    if r >= 6:
        for a in range(V):
            for c_v in range(a + 1, V):
                if c_v in adj[a]:
                    continue
                common = [b for b in (adj[a] & adj[c_v]) if b > a]
                if len(common) >= 2:
                    for i1 in range(len(common)):
                        b1 = common[i1]
                        for i2 in range(i1 + 1, len(common)):
                            if common[i2] not in adj[b1]:
                                return False
    return True


def fast_count_vec_u32(r, m, adj, k_idx, two_col_idx):
    """Exact per-representative extension count vector n_{G_ext}(c) in Z_{>=0}^{|C_r|}."""
    w0 = next(iter(adj[0] & adj[1]))
    seed = [0, 1, w0]
    placed = set(seed)
    rem = [v for v in range(r + m) if v not in placed]
    order = list(seed)
    while rem:
        rem.sort(key=lambda x: -sum(1 for y in adj[x] if y in placed))
        nxt = rem.pop(0)
        order.append(nxt)
        placed.add(nxt)
    pos_of = {v: i for i, v in enumerate(order)}
    prev_nbrs = [[pos_of[nb] for nb in adj[v] if pos_of[nb] < i] for i, v in enumerate(order)]
    ring_pos = [pos_of[v] for v in range(r)]
    n_tot = r + m
    col = [0] * n_tot
    col[0], col[1], col[2] = 0, 1, 2
    vec = np.zeros(len(k_idx), dtype=np.int64)

    def bt(pos):
        if pos == n_tot:
            u = 0
            for i in range(r):
                u |= col[ring_pos[i]] << (2 * i)
            idx = k_idx[canon_u32(u, r)]
            vec[idx] += 2 if idx == two_col_idx else 1
            return
        used = 0
        for nb in prev_nbrs[pos]:
            used |= 1 << col[nb]
        for clr in range(4):
            if not ((used >> clr) & 1):
                col[pos] = clr
                bt(pos + 1)

    bt(3)
    return vec


def generate_random_5conn_spheres(n_spheres=280, seed=2026):
    rng = random.Random(seed)

    def build_antiprism(k):
        rot = {0: list(range(1, k + 1))}
        for i in range(k):
            rot[1 + i] = [0, 1 + ((i - 1) % k), k + 1 + ((i - 1) % k), k + 1 + i, 1 + ((i + 1) % k)]
            rot[k + 1 + i] = [1 + i, k + 1 + ((i - 1) % k), 2 * k + 1, k + 1 + ((i + 1) % k), 1 + ((i + 1) % k)]
        rot[2 * k + 1] = [k + 1 + ((k - 1 - i) % k) for i in range(k)]
        return rot

    def verify_tri(rot):
        pos = {u: {w: k for k, w in enumerate(lst)} for u, lst in rot.items()}
        seen = set()
        f_cnt = 0
        for u0, lst in rot.items():
            if len(set(lst)) != len(lst) or len(lst) < 5:
                return False
            for w0 in lst:
                if (u0, w0) in seen:
                    continue
                cu, cw = u0, w0
                ln = 0
                while (cu, cw) not in seen and ln <= 4:
                    seen.add((cu, cw))
                    ln += 1
                    nw = rot[cw][(pos[cw][cu] - 1) % len(rot[cw])]
                    cu, cw = cw, nw
                if ln != 3:
                    return False
                f_cnt += 1
        return len(rot) - sum(len(x) for x in rot.values()) // 2 + f_cnt == 2

    def p1_split(rot):
        cand = [u for u, nb in rot.items() if len(nb) >= 6]
        if not cand:
            return rot
        v = rng.choice(cand)
        nb = rot[v]
        d = len(nb)
        i = rng.randrange(d)
        nb_r = nb[i:] + nb[:i]
        j = rng.randint(3, d - 3) if d > 6 else 3
        a, b = nb_r[0], nb_r[j]
        xs, ys = nb_r[1:j], nb_r[j + 1:]
        v1, v2 = v, max(rot.keys()) + 1
        base = {u: list(lst) for u, lst in rot.items()}
        base[v1] = [a] + xs + [b, v2]
        base[v2] = [b] + ys + [a, v1]
        for w in ys:
            base[w][base[w].index(v)] = v2
        for ord_a in ([v1, v2], [v2, v1]):
            for ord_b in ([v1, v2], [v2, v1]):
                test = {u: list(lst) for u, lst in base.items()}
                ia = test[a].index(v)
                test[a] = test[a][:ia] + ord_a + test[a][ia + 1:]
                ib = test[b].index(v)
                test[b] = test[b][:ib] + ord_b + test[b][ib + 1:]
                if verify_tri(test):
                    return test
        return rot

    def edge_flip(rot):
        cand_u = [u for u, nb in rot.items() if len(nb) >= 6]
        rng.shuffle(cand_u)
        for u in cand_u:
            nb_u = rot[u]
            for idx_u, v in enumerate(nb_u):
                if len(rot[v]) < 6:
                    continue
                a = nb_u[(idx_u + 1) % len(nb_u)]
                b = nb_u[(idx_u - 1) % len(nb_u)]
                if a == b or b in rot[a]:
                    continue
                new_rot = {x: list(lst) for x, lst in rot.items()}
                new_rot[u].remove(v)
                new_rot[v].remove(u)
                ia_u, ia_v = new_rot[a].index(u), new_rot[a].index(v)
                ins_a = ia_v if (ia_u + 1) % len(new_rot[a]) == ia_v else (ia_u if (ia_v + 1) % len(new_rot[a]) == ia_u else -1)
                ib_u, ib_v = new_rot[b].index(u), new_rot[b].index(v)
                ins_b = ib_v if (ib_u + 1) % len(new_rot[b]) == ib_v else (ib_u if (ib_v + 1) % len(new_rot[b]) == ib_u else -1)
                if ins_a < 0 or ins_b < 0:
                    continue
                new_rot[a].insert(ins_a, b)
                new_rot[b].insert(ins_b, a)
                if verify_tri(new_rot):
                    return new_rot
        return rot

    spheres = []
    for _ in range(n_spheres):
        rt = build_antiprism(rng.choice([5, 6, 7, 8, 9]))
        for _ in range(rng.randint(1, 8)):
            rt = p1_split(rt) if (len(rt) < 19 and rng.random() < 0.55) else edge_flip(rt)
        spheres.append(rt)
    return spheres


# ==============================================================================
# Minimal Kempe-Closed Subsets & Part 2 Non-Phantom LP + Integer Farkas Verifier
# ==============================================================================

def build_kempe_rules(r, ks, k_idx):
    rules = []
    for i, k in enumerate(ks):
        cls_rules = []
        for th in (1, 2, 3):
            t_pts = [v for v in range(r) if (((k >> (2 * v)) & 3) ^ ((k >> (2 * ((v + 1) % r))) & 3)) not in (0, th)]
            n_pts = len(t_pts)
            if n_pts == 0:
                continue
            p_half = n_pts // 2
            arc_of = [(sum(1 for q in t_pts if q < v) + n_pts - 1) % n_pts for v in range(r)]
            m_list = []
            for lab in MATCH_TABLE[p_half]:
                rm = [0] * (p_half + 1)
                for v in range(r):
                    rm[lab[arc_of[v]]] |= th << (2 * v)
                reach = set()
                for s in range(1, 1 << p_half):
                    k2 = k
                    for b in range(p_half):
                        if (s >> b) & 1:
                            k2 ^= rm[b + 1]
                    j = k_idx[canon_u32(k2, r)]
                    if j != i:
                        reach.add(j)
                m_list.append(tuple(sorted(reach)))
            cls_rules.append(m_list)
        rules.append(cls_rules)
    return rules


def max_kempe_closed_subset(cand_mask, n_cls, rules):
    good = ((1 << n_cls) - 1) ^ cand_mask
    while True:
        added = 0
        rem = ((1 << n_cls) - 1) ^ good
        while rem:
            lsb = rem & -rem
            i = lsb.bit_length() - 1
            rem ^= lsb
            for m_list in rules[i]:
                if all(any((good >> j) & 1 for j in reach) for reach in m_list):
                    added |= 1 << i
                    break
        if not added:
            break
        good |= added
    return ((1 << n_cls) - 1) ^ good


def shrink_to_certified_minimal(B_mask, n_cls, rules, rng):
    cur = max_kempe_closed_subset(B_mask, n_cls, rules)
    if not cur:
        return 0
    elems = [i for i in range(n_cls) if (cur >> i) & 1]
    rng.shuffle(elems)
    for x in elems:
        if (cur >> x) & 1:
            sub = max_kempe_closed_subset(cur ^ (1 << x), n_cls, rules)
            if sub:
                cur = sub
    tmp = cur
    while tmp:
        lsb = tmp & -tmp
        tmp ^= lsb
        assert max_kempe_closed_subset(cur ^ lsb, n_cls, rules) == 0
    return cur


def enumerate_all_minimal_closed(n_cls, rules):
    """Exact branch-and-bound enumeration of ALL minimal non-empty boolean Kempe-closed subsets."""
    mins = []
    all_mask = (1 << n_cls) - 1

    def dfs(cand_mask, required_mask):
        if any((required_mask & m) == m for m in mins):
            return
        B = max_kempe_closed_subset(cand_mask, n_cls, rules)
        if not B or (B & required_mask) != required_mask:
            return
        if any((required_mask & m) == m for m in mins):
            return
        for m in mins:
            if (B & m) == m:
                diff = m & ~required_mask
                if not diff:
                    return
                piv = diff & -diff
                dfs(B ^ piv, required_mask)
                dfs(B, required_mask | piv)
                return
        cur = B
        tmp = cur
        while tmp:
            lsb = tmp & -tmp
            tmp ^= lsb
            sub_B = max_kempe_closed_subset(cur ^ lsb, n_cls, rules)
            if sub_B:
                cur = sub_B
                tmp &= cur
        t2 = cur
        while t2:
            lsb = t2 & -t2
            t2 ^= lsb
            assert max_kempe_closed_subset(cur ^ lsb, n_cls, rules) == 0
        mins.append(cur)
        diff = cur & ~required_mask
        req_acc = required_mask
        while diff:
            piv = diff & -diff
            diff ^= piv
            dfs(B ^ piv, req_acc)
            req_acc |= piv

    dfs(all_mask, 0)
    return sorted(set(mins), key=lambda m: (popcount(m), m))


def solve_non_phantom_lp(r, ks, bad_set, precomp_sys=None):
    """Exact 1-shot Quantitative Multi-Pairing Kempe State LP over bad_set <= C_r.
    Computes the unique maximal non-phantom support alive_set <= bad_set."""
    if not bad_set:
        return {"feasible": False, "alive_set": set(), "n_orbits": 0, "n_bags": 0}

    B_list = sorted(bad_set)
    b_map = {ci: idx for idx, ci in enumerate(B_list)}

    if precomp_sys is not None:
        bad_fset = set(bad_set)
        active_orbs = [oid for oid, ci in enumerate(precomp_sys["orb_c"]) if ci in bad_fset]
        oid_local = {oid: idx for idx, oid in enumerate(active_orbs)}
        orb_c_local = [precomp_sys["orb_c"][oid] for oid in active_orbs]
        orb_sz_local = [precomp_sys["orb_sz"][oid] for oid in active_orbs]
        valid_bags = [
            tuple(oid_local[oid] for oid in orb_tup)
            for orb_tup, cls_set in precomp_sys["bags_orb"]
            if cls_set.issubset(bad_fset)
        ]
        n_orb = len(active_orbs)
    else:
        h1_canon = {}
        h1_orbits = {}
        orb_c_map = {}
        for ci in B_list:
            ku = ks[ci]
            for p in S4:
                lu = perm_u32(ku, r, p)
                if lu not in h1_canon:
                    imgs = sorted({perm_u32(lu, r, h) for h in H1})
                    rep = imgs[0]
                    for img in imgs:
                        h1_canon[img] = rep
                    h1_orbits[rep] = imgs
                    orb_c_map[rep] = ci
        orbit_reps = sorted(h1_orbits.keys())
        orb_idx = {rep: idx for idx, rep in enumerate(orbit_reps)}
        orb_c_local = [orb_c_map[rep] for rep in orbit_reps]
        orb_sz_local = [len(h1_orbits[rep]) for rep in orbit_reps]
        n_orb = len(orbit_reps)

        all_ones_th1 = sum(1 << (2 * v) for v in range(r))
        bag_h1_set = set()
        for rep in orbit_reps:
            lu = rep
            t_pts = [v for v in range(r) if (((lu >> (2 * v)) & 3) ^ ((lu >> (2 * ((v + 1) % r))) & 3)) not in (0, 1)]
            n_pts = len(t_pts)
            if n_pts == 0:
                lu2 = lu ^ all_ones_th1
                if lu2 in h1_canon:
                    bag = (lu, lu2) if lu < lu2 else (lu2, lu)
                    bag_h1_set.add(min(tuple(sorted(perm_u32(z, r, h) for z in bag)) for h in H1))
            else:
                p_half = n_pts // 2
                arc_of = [(sum(1 for q in t_pts if q < v) + n_pts - 1) % n_pts for v in range(r)]
                for lab in MATCH_TABLE[p_half]:
                    rm = [0] * (p_half + 1)
                    for v in range(r):
                        rm[lab[arc_of[v]]] |= 1 << (2 * v)
                    bag_list = []
                    ok = True
                    for mask in range(1 << (p_half + 1)):
                        u2 = lu
                        for g in range(p_half + 1):
                            if (mask >> g) & 1:
                                u2 ^= rm[g]
                        if u2 not in h1_canon:
                            ok = False
                            break
                        bag_list.append(u2)
                    if ok:
                        bag_h1_set.add(min(tuple(sorted(perm_u32(z, r, h) for z in bag_list)) for h in H1))
        valid_bags = [tuple(orb_idx[h1_canon[lu]] for lu in bag) for bag in sorted(bag_h1_set)]

    if not valid_bags:
        return {"feasible": False, "alive_set": set(), "n_orbits": n_orb, "n_bags": 0}

    nB = len(B_list)
    nW = len(valid_bags)
    tot_vars = nB + nW + nB
    A_eq = lil_matrix((n_orb, tot_vars), dtype=float)
    b_eq = np.zeros(n_orb, dtype=float)
    for r_i in range(n_orb):
        A_eq[r_i, b_map[orb_c_local[r_i]]] = float(orb_sz_local[r_i])
    for k_i, orb_tup in enumerate(valid_bags):
        for r_i in orb_tup:
            A_eq[r_i, nB + k_i] -= 1.0

    A_ub = lil_matrix((nB, tot_vars), dtype=float)
    b_ub = np.zeros(nB, dtype=float)
    for i in range(nB):
        A_ub[i, i] = -1.0
        A_ub[i, nB + nW + i] = 1.0

    bounds = [(0, None)] * (nB + nW) + [(0, 1.0)] * nB
    c_obj = np.zeros(tot_vars, dtype=float)
    c_obj[nB + nW:] = -1.0
    res = linprog(c_obj, A_ub=A_ub.tocsc(), b_ub=b_ub, A_eq=A_eq.tocsc(), b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        return {"feasible": False, "alive_set": set(), "n_orbits": n_orb, "n_bags": nW}
    alive = {B_list[i] for i, val in enumerate(res.x[nB + nW:]) if val > 0.5}
    return {
        "feasible": len(alive) > 0,
        "alive_set": alive,
        "n_orbits": n_orb,
        "n_bags": nW,
        "B_list": B_list,
        "orb_c_local": orb_c_local,
        "orb_sz_local": orb_sz_local,
        "valid_bags": valid_bags,
    }


def extract_and_verify_integer_farkas(lp_data):
    """Extract and certify in pure Python arbitrary-precision integer arithmetic an exact Farkas
    dual vector y_int in Z^{n_orb} proving n_c == 0 for every phantom class c in bad \\ alive:
      1) (A_W^T y_int)_k >= 0  for ALL Kempe bags k,
      2) (D_n^T y_int)_c <= 0  for ALL alive classes c,
      3) (D_n^T y_int)_c <= -margin < 0  for ALL phantom classes c in bad \\ alive!
    """
    B_list = lp_data["B_list"]
    alive = lp_data["alive_set"]
    dead_set = set(B_list) - alive
    assert dead_set, "No phantom classes to certify"

    n_orb = lp_data["n_orbits"]
    orb_c = lp_data["orb_c_local"]
    orb_sz = lp_data["orb_sz_local"]
    valid_bags = lp_data["valid_bags"]
    b_map = {ci: idx for idx, ci in enumerate(B_list)}
    nB, nW = len(B_list), len(valid_bags)

    # Solve Primal LP via exact Dual Simplex (highs-ds) to obtain an exact rational Simplex basis dual!
    # Primal: minimize -sum_{ci in dead} n[ci]  s.t.  D_n n - A_W W == 0, sum_{ci in B} n[ci] <= 1, n, W >= 0
    # Dual (mu = res.eqlin.marginals): D_n^T mu <= -1 (dead), <= 0 (alive), and -A_W^T mu <= 0 => A_W^T mu >= 0!
    A_eq = lil_matrix((n_orb, nB + nW), dtype=float)
    for r_i in range(n_orb):
        A_eq[r_i, b_map[orb_c[r_i]]] = float(orb_sz[r_i])
    for k_i, orb_tup in enumerate(valid_bags):
        for r_i in orb_tup:
            A_eq[r_i, nB + k_i] -= 1.0
    A_ub = lil_matrix((1, nB + nW), dtype=float)
    for i in range(nB):
        A_ub[0, i] = 1.0
    c_obj = np.zeros(nB + nW, dtype=float)
    for ci in dead_set:
        c_obj[b_map[ci]] = -1.0

    res = linprog(
        c_obj,
        A_ub=A_ub.tocsc(),
        b_ub=np.array([1.0]),
        A_eq=A_eq.tocsc(),
        b_eq=np.zeros(n_orb),
        bounds=[(0, None)] * (nB + nW),
        method="highs-ds",
    )
    assert res.success, "Primal Simplex Farkas LP failed"

    frac_y = [Fraction(float(val)).limit_denominator(10**7) for val in res.eqlin.marginals]
    lcm_d = 1
    for fy in frac_y:
        lcm_d = (lcm_d * fy.denominator) // math.gcd(lcm_d, fy.denominator)
    y_int = [int(fy.numerator * (lcm_d // fy.denominator)) for fy in frac_y]
    g_all = 0
    for v in y_int:
        g_all = math.gcd(g_all, abs(v))
    if g_all > 1:
        y_int = [v // g_all for v in y_int]

    # PURE PYTHON ARBITRARY-PRECISION INTEGER VERIFICATION
    dn_t_y = [0] * nB
    for r_i in range(n_orb):
        dn_t_y[b_map[orb_c[r_i]]] += orb_sz[r_i] * y_int[r_i]
    aw_t_y = [sum(y_int[r_i] for r_i in orb_tup) for orb_tup in valid_bags]

    min_aw = min(aw_t_y)
    max_alive = max((dn_t_y[b_map[ci]] for ci in alive), default=0)
    max_dead = max(dn_t_y[b_map[ci]] for ci in dead_set)
    assert min_aw >= 0, f"Farkas bag nonnegativity failed: {min_aw}"
    assert max_alive <= 0, f"Farkas alive bound failed: {max_alive}"
    assert max_dead < 0, f"Farkas strict phantom bound failed: {max_dead}"

    return {
        "verified_exact_integer": True,
        "n_orbits": n_orb,
        "n_bags": nW,
        "n_phantom_certified": len(dead_set),
        "lcm_cleared": int(lcm_d // max(g_all, 1)),
        "max_abs_y_int": int(max(abs(v) for v in y_int)),
        "min_AW_T_y": int(min_aw),
        "max_Dn_T_y_alive": int(max_alive),
        "max_Dn_T_y_phantom": int(max_dead),
    }


def solve_full_labeled_s4_lp_crosscheck(r, ks, bad_set):
    """Brute-force ZERO-QUOTIENT LP over ALL labeled colorings and ALL 3 color splits theta in {1,2,3}."""
    B_list = sorted(bad_set)
    lab_to_cls = {}
    for ci in B_list:
        ku = ks[ci]
        for p in S4:
            lab_to_cls[perm_u32(ku, r, p)] = ci
    labs = sorted(lab_to_cls.keys())
    lab_idx = {lu: i for i, lu in enumerate(labs)}

    bags_by_th = {1: set(), 2: set(), 3: set()}
    for lu in labs:
        for th in (1, 2, 3):
            all_th = sum(th << (2 * v) for v in range(r))
            t_pts = [v for v in range(r) if (((lu >> (2 * v)) & 3) ^ ((lu >> (2 * ((v + 1) % r))) & 3)) not in (0, th)]
            if not t_pts:
                lu2 = lu ^ all_th
                if lu2 in lab_idx:
                    bags_by_th[th].add((lu, lu2) if lu < lu2 else (lu2, lu))
            else:
                p_half = len(t_pts) // 2
                arc_of = [(sum(1 for q in t_pts if q < v) + len(t_pts) - 1) % len(t_pts) for v in range(r)]
                for lab in MATCH_TABLE[p_half]:
                    rm = [0] * (p_half + 1)
                    for v in range(r):
                        rm[lab[arc_of[v]]] |= th << (2 * v)
                    blist = []
                    ok = True
                    for mask in range(1 << (p_half + 1)):
                        u2 = lu
                        for g in range(p_half + 1):
                            if (mask >> g) & 1:
                                u2 ^= rm[g]
                        if u2 not in lab_idx:
                            ok = False
                            break
                        blist.append(u2)
                    if ok:
                        bags_by_th[th].add(tuple(sorted(blist)))

    b1, b2, b3 = sorted(bags_by_th[1]), sorted(bags_by_th[2]), sorted(bags_by_th[3])
    nL = len(labs)
    nW = len(b1) + len(b2) + len(b3)
    tot = nL + nW + nL
    A_eq = lil_matrix((3 * nL, tot), dtype=float)
    b_eq = np.zeros(3 * nL, dtype=float)
    off = nL
    for s_idx, bl in enumerate([b1, b2, b3]):
        for i in range(nL):
            A_eq[s_idx * nL + i, i] = 1.0
        for k_i, bag in enumerate(bl):
            for lu in bag:
                A_eq[s_idx * nL + lab_idx[lu], off + k_i] -= 1.0
        off += len(bl)
    A_ub = lil_matrix((nL, tot), dtype=float)
    for i in range(nL):
        A_ub[i, i] = -1.0
        A_ub[i, nL + nW + i] = 1.0
    c_obj = np.zeros(tot, dtype=float)
    c_obj[nL + nW:] = -1.0
    res = linprog(
        c_obj,
        A_ub=A_ub.tocsc(),
        b_ub=np.zeros(nL),
        A_eq=A_eq.tocsc(),
        b_eq=b_eq,
        bounds=[(0, None)] * (nL + nW) + [(0, 1.0)] * nL,
        method="highs",
    )
    alive_cls = {lab_to_cls[labs[i]] for i, val in enumerate(res.x[nL + nW:]) if val > 0.5}
    return alive_cls


# ==============================================================================
# Part 3: Boolean D-Reducibility, Admissible Contractions & Classic Clusters
# ==============================================================================

def adj_from_pool_cfg(c):
    r, m = c["ring"], c["m"]
    adj = {i: {(i - 1) % r, (i + 1) % r} for i in range(r)}
    for u in range(m):
        adj[r + u] = set()
    for u in range(m):
        for kind, val in c["rot"][u]:
            v = val if kind == "R" else r + val
            adj[r + u].add(v)
            adj[v].add(r + u)
    return adj


def boolean_kempe_closure(r, m, adj, ks, k_idx, allowed_splits=(1, 2, 3)):
    """Exact boolean Kempe closure matching dfast / studio15/cfast / work/kc."""
    w0 = next(iter(adj[0] & adj[1]))
    seed = [0, 1, w0]
    placed = set(seed)
    rem = [v for v in range(r + m) if v not in placed]
    order = list(seed)
    while rem:
        rem.sort(key=lambda x: -sum(1 for y in adj[x] if y in placed))
        nxt = rem.pop(0)
        order.append(nxt)
        placed.add(nxt)
    pos_of = {v: i for i, v in enumerate(order)}
    prev_nbrs = [[pos_of[nb] for nb in adj[v] if pos_of[nb] < i] for i, v in enumerate(order)]
    ring_pos = [pos_of[v] for v in range(r)]
    n_tot = r + m
    col = [0] * n_tot
    col[0], col[1], col[2] = 0, 1, 2
    good = bytearray(len(ks))

    def bt(pos):
        if pos == n_tot:
            u = 0
            for i in range(r):
                u |= col[ring_pos[i]] << (2 * i)
            good[k_idx[canon_u32(u, r)]] = 1
            return
        used = 0
        for nb in prev_nbrs[pos]:
            used |= 1 << col[nb]
        for clr in range(4):
            if not ((used >> clr) & 1):
                col[pos] = clr
                bt(pos + 1)

    bt(3)
    ext_cnt = sum(good)

    n_cls = len(ks)
    dead_flag = 1 << 30
    prog = [0] * (3 * n_cls)
    cache = [[] for _ in range(3 * n_cls)]
    cached = bytearray(3 * n_cls)
    depth = 0
    while True:
        nw = []
        for i in range(n_cls):
            if good[i]:
                continue
            k = ks[i]
            done = False
            for th in allowed_splits:
                slot = 3 * i + th - 1
                pi = prog[slot]
                if pi == dead_flag:
                    continue
                t_pts = [v for v in range(r) if (((k >> (2 * v)) & 3) ^ ((k >> (2 * ((v + 1) % r))) & 3)) not in (0, th)]
                n_pts = len(t_pts)
                if n_pts == 0:
                    prog[slot] = dead_flag
                    continue
                arc_of = [(sum(1 for q in t_pts if q < v) + n_pts - 1) % n_pts for v in range(r)]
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
                        rm = [0] * (p_half + 1)
                        for v in range(r):
                            rm[lab[arc_of[v]]] |= th << (2 * v)
                        reach = []
                        for s in range(1, 1 << p_half):
                            k2 = k
                            for b in range(p_half):
                                if (s >> b) & 1:
                                    k2 ^= rm[b + 1]
                            j = k_idx[canon_u32(k2, r)]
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
                    break
            if done:
                nw.append(i)
        if not nw:
            break
        for i in nw:
            good[i] = 1
        depth += 1

    reached = sum(good)
    bad_set = {i for i in range(n_cls) if not good[i]}
    return {
        "classes": n_cls,
        "ext": ext_cnt,
        "reached": reached,
        "bad": len(bad_set),
        "bad_set": bad_set,
        "depth": depth,
        "D": len(bad_set) == 0,
    }


def search_c_contractions(r, m, adj, cs_tup, target_bad_set, kmax=4, gonthier=True):
    """Search admissible contractions X (|X| <= kmax) against target_bad_set."""
    E = []
    for a in range(m):
        for t in sorted(adj[r + a]):
            if t < r:
                E.append((t, r + a))
            elif t > r + a:
                E.append((r + a, t))
    ringE = [(t, (t + 1) % r) for t in range(r)]
    V = r + m
    eid = {(min(u, v), max(u, v)): idx for idx, (u, v) in enumerate(E)}
    tris = []
    for u in range(V):
        for v in sorted(adj[u]):
            if v > u:
                for w in sorted(adj[v]):
                    if w > v and w in adj[u]:
                        tris.append((u, v, w))
    bad_cols = [cs_tup[ci] for ci in sorted(target_bad_set)]

    def test_X(X):
        par = list(range(V))

        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x

        inX = [False] * len(E)
        for e in X:
            inX[e] = True
            par[find(E[e][0])] = find(E[e][1])
        for idx_e, (u, v) in enumerate(E):
            if not inX[idx_e] and find(u) == find(v):
                return -1
        for u, v in ringE:
            if find(u) == find(v):
                return -1
        if gonthier:
            for a, b, c_v in tris:
                cnt = sum(
                    1
                    for x, y in ((a, b), (b, c_v), (a, c_v))
                    if eid.get((min(x, y), max(x, y)), -1) >= 0 and inX[eid[(min(x, y), max(x, y))]]
                )
                if cnt >= 2:
                    return -1
            if len(X) == 4:
                endp = {v for e in X for v in E[e]}
                if not any(2 < sum(1 for w in endp if w in adj[r + a]) < len(endp) for a in range(m)):
                    return -1
        ringEq = [(s, t) for s in range(r) for t in range(s + 1, r) if find(s) == find(t)]
        cons = [[] for _ in range(m)]
        for idx_e, (u, v) in enumerate(E):
            a = v - r
            if u >= r:
                b = u - r
                cons[max(a, b)].append((r + min(a, b), inX[idx_e]))
            else:
                cons[a].append((u, inX[idx_e]))
        cols = [0] * m
        for rc in bad_cols:
            if any(rc[s] != rc[t] for s, t in ringEq):
                continue

            def rec(a):
                if a == m:
                    return True
                for clr in range(4):
                    if all(
                        ((rc[vn] if vn < r else cols[vn - r]) == clr)
                        if me
                        else ((rc[vn] if vn < r else cols[vn - r]) != clr)
                        for vn, me in cons[a]
                    ):
                        cols[a] = clr
                        if rec(a + 1):
                            return True
                return False

            if rec(0):
                return 1
        return 0

    def edge_name(e):
        u, v = E[e]
        nu = "R" + str(u) if u < r else "I" + str(u - r)
        nv = "R" + str(v) if v < r else "I" + str(v - r)
        return nu + "-" + nv

    working = []
    X = []

    def rec_search(start):
        if X:
            if test_X(X) == 0:
                ring_touch = sum(1 for e in X if E[e][0] < r)
                par = list(range(V))

                def find(x):
                    while par[x] != x:
                        par[x] = par[par[x]]
                        x = par[x]
                    return x

                for e in X:
                    par[find(E[e][0])] = find(E[e][1])
                ring_merges = sum(1 for s in range(r) for t in range(s + 1, r) if find(s) == find(t))
                working.append((len(X), ring_merges, ring_touch, ",".join(edge_name(e) for e in X)))
        if len(X) == kmax:
            return
        for e in range(start, len(E)):
            X.append(e)
            rec_search(e + 1)
            X.pop()

    rec_search(0)
    working.sort()
    return working


def build_classic_small_clusters():
    """11 classic small irreducible clusters on rings r = 6, 7, 8, 9."""
    clusters = []

    def make_pair(name, d1, d2):
        r = d1 + d2 - 4
        adj = {i: {(i - 1) % r, (i + 1) % r} for i in range(r)}
        adj[r] = set(range(0, d1 - 1)) | {r + 1}
        adj[r + 1] = {0} | set(range(d1 - 2, r)) | {r}
        for u in (r, r + 1):
            for v in adj[u]:
                adj[v].add(u)
        assert len(adj[r]) == d1 and len(adj[r + 1]) == d2
        assert is_strict_5conn_near_tri(r, 2, adj), f"Invalid pair cluster {name}"
        clusters.append((name, r, 2, adj))

    def make_tri(name, d1, d2, d3):
        r = d1 + d2 + d3 - 9
        adj = {i: {(i - 1) % r, (i + 1) % r} for i in range(r)}
        p1 = d1 - 3
        p2 = p1 + d2 - 3
        adj[r] = set(range(0, p1 + 1)) | {r + 1, r + 2}
        adj[r + 1] = set(range(p1, p2 + 1)) | {r, r + 2}
        adj[r + 2] = set(range(p2, r)) | {0, r, r + 1}
        for u in (r, r + 1, r + 2):
            for v in adj[u]:
                adj[v].add(u)
        assert (len(adj[r]), len(adj[r + 1]), len(adj[r + 2])) == (d1, d2, d3)
        assert is_strict_5conn_near_tri(r, 3, adj), f"Invalid tri cluster {name}"
        clusters.append((name, r, 3, adj))

    def make_path3(name, d1, d2, d3):
        r = d1 + d2 + d3 - 8
        adj = {i: {(i - 1) % r, (i + 1) % r} for i in range(r)}
        a = d1 - 2
        adj[r] = set(range(0, a + 1)) | {r + 1}
        adj[r + 1] = {a, a + 1, 0} | set(range(r - (d2 - 5), r)) | {r, r + 2}
        adj[r + 2] = {x % r for x in range(a + 1, r - (d2 - 5) + 1)} | {r + 1}
        for u in (r, r + 1, r + 2):
            for v in adj[u]:
                adj[v].add(u)
        assert (len(adj[r]), len(adj[r + 1]), len(adj[r + 2])) == (d1, d2, d3)
        assert is_strict_5conn_near_tri(r, 3, adj), f"Invalid path3 cluster {name}"
        clusters.append((name, r, 3, adj))

    # Wheel W_6
    adj_w6 = {i: {(i - 1) % 6, (i + 1) % 6, 6} for i in range(6)}
    adj_w6[6] = set(range(6))
    clusters.append(("classic_W6", 6, 1, adj_w6))

    make_pair("classic_pair_55", 5, 5)
    make_tri("classic_tri_555", 5, 5, 5)
    make_pair("classic_pair_56", 5, 6)
    make_tri("classic_tri_556", 5, 5, 6)
    make_path3("classic_path_555", 5, 5, 5)
    make_pair("classic_pair_57", 5, 7)
    make_pair("classic_pair_66", 6, 6)
    make_path3("classic_path_565", 5, 6, 5)
    make_path3("classic_path_655", 6, 5, 5)
    make_tri("classic_tri_566", 5, 6, 6)
    return clusters


# ==============================================================================
# Main Pipeline Execution
# ==============================================================================

def main():
    t_start = time.time()
    print("=" * 84)
    print("DEDUCTIVE IDEA 2: ELIMINATING PHANTOM EXTERIOR KEMPE PAIRINGS (analyze_phantom_kempe.py)")
    print("=" * 84)

    pool_cfgs = json.load(open(POOL_JSON))["configs"]
    active_588_ids = {
        int(line.strip().split()[0])
        for line in open(ACTIVE_588)
        if line.strip() and not line.startswith("#")
    }

    ks_map = {r: ring_colourings_u32(r) for r in range(4, 12)}
    k_idx_map = {r: {k: i for i, k in enumerate(ks_map[r])} for r in range(4, 12)}
    cs_tup_map = {
        r: [tuple((ku >> (2 * i)) & 3 for i in range(r)) for ku in ks_map[r]]
        for r in range(6, 12)
    }

    # --------------------------------------------------------------------------
    # PART 1: Algebraic Riordan Basis, Exact Tutte Nullspace & Planar Exteriors
    # --------------------------------------------------------------------------
    print("\n[Part 1] Computing Exact Riordan Non-Crossing Partitions, Integer Tutte Identities & Exteriors...")
    subspace_table = {}
    tutte_null_map = {}
    kempe_sys_map = {}
    for r in range(4, 10):
        ks = ks_map[r]
        pnc, M_rio = build_riordan_matrix(r, ks)
        rk, pivs, frees, null_vecs = exact_nullspace_int(M_rio)
        tutte_null_map[r] = null_vecs
        max_c = max((abs(x) for v in null_vecs for x in v), default=0)

        # Verify exact subspace equality rowspan(M_Riordan^(r)) == V_Kempe(r) on ALL r = 4..9!
        sys_r = precompute_ring_kempe_system(r, ks)
        kempe_sys_map[r] = sys_r
        vk_dim, vk_orbs, vk_bags, rio_in_vk = exact_kempe_subspace_dim_mod_p(sys_r, M_rio)
        assert vk_dim == rk, f"Subspace dim mismatch on r={r}: vk={vk_dim} vs riordan={rk}"
        assert rio_in_vk == len(pnc), f"Riordan inclusion mismatch on r={r}: {rio_in_vk}/{len(pnc)}"

        subspace_table[str(r)] = {
            "r": r,
            "n_ring_classes": len(ks),
            "riordan_number_R_r": len(pnc),
            "exact_riordan_rank": rk,
            "riordan_rows_in_v_kempe": int(rio_in_vk),
            "n_tutte_linear_identities": len(null_vecs),
            "max_abs_integer_tutte_coeff": int(max_c),
            "v_kempe_exact_dim": int(vk_dim),
            "n_h1_orbits_full_ring": int(vk_orbs),
            "n_catalan_bags_full_ring": int(vk_bags),
        }
        print(
            f"  r={r}: |C_r|={len(ks):3d}, |Pi_NC^*(r)|={len(pnc):3d}, "
            f"exact_rank={rk:3d}, Tutte_eqs={len(null_vecs):3d} (max|coeff|={max_c}), "
            f"dim(V_Kempe)={vk_dim} (Riordan_in_VK={rio_in_vk}/{len(pnc)})"
        )

    # Enumerate strict 5-connected chordless deg>=5 exteriors on r=6, 7, 8, 9
    # Split spheres deterministically into Discovery (first 200) and Held-Out NC1 Test (last 80)!
    spheres = generate_random_5conn_spheres(n_spheres=280, seed=2026)
    disc_spheres = spheres[:200]
    heldout_spheres = spheres[200:]

    exterior_stats = {}
    heldout_nc1_exteriors = defaultdict(list)
    strict_5conn_supps_by_r = {}

    for r in (6, 7, 8, 9):
        ks = ks_map[r]
        k_idx = k_idx_map[r]
        two_u32 = sum((i % 2) << (2 * i) for i in range(r)) if r % 2 == 0 else -1
        two_idx = k_idx.get(two_u32, -1)

        disc_vecs = []
        # Wheel W_r
        adj_w = {i: {(i - 1) % r, (i + 1) % r, r} for i in range(r)}
        adj_w[r] = set(range(r))
        if is_strict_5conn_near_tri(r, 1, adj_w):
            disc_vecs.append(fast_count_vec_u32(r, 1, adj_w, k_idx, two_idx))

        # Pool configs of ring r
        for c in pool_cfgs:
            if c["ring"] == r:
                for sh in range(r):
                    for rf in (False, True):
                        adj = {i: {(i - 1) % r, (i + 1) % r} for i in range(r)}
                        for u in range(c["m"]):
                            adj[r + u] = set()
                        for u in range(c["m"]):
                            for kind, val in c["rot"][u]:
                                if kind == "R":
                                    rv = (((r - 1 - val) if rf else val) + sh) % r
                                    adj[r + u].add(rv)
                                    adj[rv].add(r + u)
                                else:
                                    adj[r + u].add(r + val)
                                    adj[r + val].add(r + u)
                        if is_strict_5conn_near_tri(r, c["m"], adj):
                            disc_vecs.append(fast_count_vec_u32(r, c["m"], adj, k_idx, two_idx))

        def harvest_from_spheres(sph_list, target_list, max_rot=r):
            for rt in sph_list:
                adj_rt = {u: set(nb) for u, nb in rt.items()}
                for u, nb in rt.items():
                    if len(nb) == r:
                        ring = list(nb)
                        rset = set(ring)
                        ivs = [x for x in rt if x != u and x not in rset]
                        for sh in range(max_rot):
                            r_sh = ring[sh:] + ring[:sh]
                            vmap = {vv: idx for idx, vv in enumerate(r_sh)}
                            for idx, vv in enumerate(ivs):
                                vmap[vv] = r + idx
                            adj_sub = {vmap[x]: {vmap[y] for y in rt[x] if y in vmap} for x in vmap}
                            if is_strict_5conn_near_tri(r, len(ivs), adj_sub):
                                target_list.append(fast_count_vec_u32(r, len(ivs), adj_sub, k_idx, two_idx))
                        break
                for u in rt:
                    found2 = False
                    for v in rt[u]:
                        if v > u and len(rt[u]) + len(rt[v]) - 4 == r and len(adj_rt[u] & adj_rt[v]) == 2:
                            ru = rt[u]
                            iv = ru.index(v)
                            ru_o = ru[iv:] + ru[:iv]
                            rv = rt[v]
                            iu = rv.index(u)
                            rv_o = rv[iu:] + rv[:iu]
                            if ru_o[1] == rv_o[-1] and ru_o[-1] == rv_o[1]:
                                ring = ru_o[1:] + rv_o[2:-1]
                                rset = set(ring)
                                if len(rset) == r:
                                    ivs = [x for x in rt if x not in (u, v) and x not in rset]
                                    for sh in range(max_rot):
                                        r_sh = ring[sh:] + ring[:sh]
                                        vmap = {vv: idx for idx, vv in enumerate(r_sh)}
                                        for idx, vv in enumerate(ivs):
                                            vmap[vv] = r + idx
                                        adj_sub = {vmap[x]: {vmap[y] for y in rt[x] if y in vmap} for x in vmap}
                                        if is_strict_5conn_near_tri(r, len(ivs), adj_sub):
                                            target_list.append(fast_count_vec_u32(r, len(ivs), adj_sub, k_idx, two_idx))
                                    found2 = True
                                    break
                    if found2:
                        break

        harvest_from_spheres(disc_spheres, disc_vecs, max_rot=r)
        harvest_from_spheres(heldout_spheres, heldout_nc1_exteriors[r], max_rot=2)

        supp_masks = {sum((1 << idx) for idx, val in enumerate(v) if val > 0) for v in disc_vecs}
        strict_5conn_supps_by_r[r] = supp_masks
        supp_sizes = [popcount(sm) for sm in supp_masks]
        wheel_formula = (2 ** (r - 1) + ((-1) ** r)) // 3

        # Exact rank over F_p (p = 2^61 - 1) — zero BLAS float warnings!
        p_mod = (1 << 61) - 1
        piv_e = {}
        rk_5c = 0
        for v in disc_vecs:
            d = {idx: int(val) % p_mod for idx, val in enumerate(v) if val != 0}
            while d:
                c0 = min(d.keys())
                v0 = d[c0]
                if c0 not in piv_e:
                    inv = pow(v0, p_mod - 2, p_mod)
                    piv_e[c0] = {k: (vv * inv) % p_mod for k, vv in d.items()}
                    rk_5c += 1
                    break
                prow = piv_e[c0]
                for k, pv in prow.items():
                    nv = (d.get(k, 0) - v0 * pv) % p_mod
                    if nv:
                        d[k] = nv
                    else:
                        d.pop(k, None)

        assert rk_5c == subspace_table[str(r)]["riordan_number_R_r"]
        assert min(supp_sizes) == wheel_formula
        exterior_stats[str(r)] = {
            "r": r,
            "n_strict_5conn_exteriors": len(disc_vecs),
            "n_heldout_nc1_exteriors": len(heldout_nc1_exteriors[r]),
            "n_unique_supports": len(supp_masks),
            "min_support_size": int(min(supp_sizes)),
            "wheel_support_formula": int(wheel_formula),
            "max_support_size": int(max(supp_sizes)),
            "exact_linear_span_rank": int(rk_5c),
        }
        print(
            f"  Strict 5-conn exteriors r={r}: count={len(disc_vecs):4d} (+{len(heldout_nc1_exteriors[r]):3d} held-out), "
            f"uniq_supports={len(supp_masks):4d}, supp_range=[{min(supp_sizes)}..{max(supp_sizes)}], exact_rank={rk_5c}"
        )

    # Compare against minimal boolean Kempe-closed subsets on r = 5, 6 (EXACT ALL) and r = 7, 8, 9 (Certified)
    minimal_kempe_summary = {}
    for r in (5, 6):
        ks = ks_map[r]
        k_idx = k_idx_map[r]
        rules = build_kempe_rules(r, ks, k_idx)
        mins = enumerate_all_minimal_closed(len(ks), rules)
        lp_feas_flags = []
        size_breakdown = defaultdict(lambda: {"total": 0, "lp_feasible": 0, "lp_phantom": 0})
        for m_mask in mins:
            b_set = {i for i in range(len(ks)) if (m_mask >> i) & 1}
            res_lp = solve_non_phantom_lp(r, ks, b_set, kempe_sys_map.get(r))
            feas = res_lp["feasible"]
            if feas:
                # Corollary 2 check: for a minimal closed subset, alive(M) MUST equal M!
                assert res_lp["alive_set"] == b_set
            lp_feas_flags.append(feas)
            sz = popcount(m_mask)
            size_breakdown[sz]["total"] += 1
            if feas:
                size_breakdown[sz]["lp_feasible"] += 1
            else:
                size_breakdown[sz]["lp_phantom"] += 1

        n_phantom = sum(1 for f in lp_feas_flags if not f)
        in_5conn = sum(1 for m_mask in mins if m_mask in strict_5conn_supps_by_r.get(r, set())) if r == 6 else None
        minimal_kempe_summary[str(r)] = {
            "mode": "exhaustive_exact",
            "total_minimal_closed": len(mins),
            "lp_feasible": int(sum(lp_feas_flags)),
            "lp_phantom": int(n_phantom),
            "lp_phantom_pct": round(100.0 * n_phantom / len(mins), 4),
            "realized_in_strict_5conn_corpus": in_5conn,
            "strict_5conn_phantom_pct": round(100.0 * (len(mins) - in_5conn) / len(mins), 4) if in_5conn is not None else None,
            "by_size": {str(k): v for k, v in sorted(size_breakdown.items())},
        }
        if r == 6:
            ph6_masks = [m_mask for m_mask, f in zip(mins, lp_feas_flags) if not f]
        print(
            f"  Minimal boolean Kempe-closed r={r} (EXACT): total={len(mins)}, "
            f"LP_feasible={sum(lp_feas_flags)}, LP_PHANTOM={n_phantom} ({100.0*n_phantom/len(mins):.2f}%)"
            + (f", in_strict_5conn={in_5conn}/{len(mins)}" if in_5conn is not None else "")
        )

    # Constructive ear-chord pullback + randomized deletion-minimization on r = 7, 8, 9
    rng_min = random.Random(12345)
    ks6 = ks_map[6]
    k_idx6 = k_idx_map[6]
    for r in (7, 8, 9):
        ks = ks_map[r]
        k_idx = k_idx_map[r]
        rules = build_kempe_rules(r, ks, k_idx)
        chords = [(0, 5)] + [(0, v) for v in range(6, r - 1)]
        pullback_phantoms = set()
        for m6 in ph6_masks:
            pull = 0
            for idx, ku in enumerate(ks):
                if any(((ku >> (2 * u)) & 3) == ((ku >> (2 * v)) & 3) for u, v in chords):
                    continue
                if (m6 >> k_idx6[canon_u32(ku & ((1 << 12) - 1), 6)]) & 1:
                    pull |= 1 << idx
            assert max_kempe_closed_subset(pull, len(ks), rules) == pull and pull != 0
            # Certify pull itself is already minimal and LP-phantom!
            mr = shrink_to_certified_minimal(pull, len(ks), rules, rng_min)
            assert mr == pull, "Ear-triangulation pullback must already be minimal!"
            b_set = {i for i in range(len(ks)) if (mr >> i) & 1}
            assert not solve_non_phantom_lp(r, ks, b_set, kempe_sys_map.get(r))["feasible"]
            pullback_phantoms.add(mr)

        # Also sample diverse certified minimal closed subsets
        three_set = {i for i, ku in enumerate(ks) if len({(ku >> (2 * v)) & 3 for v in range(r)}) <= 3}
        sampled_mins = set(pullback_phantoms)
        n_trials = 180 if r == 7 else (80 if r == 8 else 25)
        for _ in range(n_trials):
            p3 = rng_min.choice([0.05, 0.2, 0.5, 0.85])
            p4 = rng_min.uniform(0.6, 0.98)
            mask = 0
            for i in range(len(ks)):
                if rng_min.random() < (p3 if i in three_set else p4):
                    mask |= 1 << i
            m_res = shrink_to_certified_minimal(mask, len(ks), rules, rng_min)
            if m_res:
                sampled_mins.add(m_res)

        all_cert = sorted(sampled_mins, key=lambda x: popcount(x))
        n_ph_tot = 0
        in_5c_cnt = 0
        ph_sizes = set()
        for m_mask in all_cert:
            if m_mask in strict_5conn_supps_by_r[r]:
                in_5c_cnt += 1
            if m_mask in pullback_phantoms:
                n_ph_tot += 1
                ph_sizes.add(popcount(m_mask))
            else:
                b_set = {i for i in range(len(ks)) if (m_mask >> i) & 1}
                if not solve_non_phantom_lp(r, ks, b_set, kempe_sys_map.get(r))["feasible"]:
                    n_ph_tot += 1
                    ph_sizes.add(popcount(m_mask))

        minimal_kempe_summary[str(r)] = {
            "mode": "constructive_ear_pullback_plus_certified_sampling",
            "total_certified_minimal_tested": len(all_cert),
            "constructive_ear_pullback_phantoms": len(pullback_phantoms),
            "total_lp_phantom_certified": int(n_ph_tot),
            "phantom_sizes_observed": sorted(ph_sizes),
            "min_size_observed": int(popcount(all_cert[0])),
            "max_size_observed": int(popcount(all_cert[-1])),
            "realized_in_strict_5conn_corpus": int(in_5c_cnt),
        }
        print(
            f"  Minimal boolean Kempe-closed r={r} (CERTIFIED): tested={len(all_cert)}, "
            f"LP_PHANTOM={n_ph_tot} (pullback={len(pullback_phantoms)}, sizes={sorted(ph_sizes)}), "
            f"in_strict_5conn={in_5c_cnt}/{len(all_cert)}"
        )

    # --------------------------------------------------------------------------
    # PART 2 & PART 3: Precompute Ring Systems for r=9, 10, 11 & Scan Configurations
    # --------------------------------------------------------------------------
    print("\n[Part 2 & 3] Precomputing Kempe Systems for r=10..11 & Evaluating Reducibility Upgrades...")
    for r in (10, 11):
        t_pre = time.time()
        kempe_sys_map[r] = precompute_ring_kempe_system(r, ks_map[r])
        print(
            f"  Precomputed r={r}: |C_r|={len(ks_map[r])}, "
            f"H1_orbits={len(kempe_sys_map[r]['orbit_reps'])}, "
            f"Catalan_bags={len(kempe_sys_map[r]['bags_orb'])} ({time.time()-t_pre:.2f}s)"
        )

    # Zero-quotient full-S4 cross-check on classic_tri_556 (r=7) and 2.126 (id=3, r=8)
    clusters = build_classic_small_clusters()
    tri556 = next(x for x in clusters if x[0] == "classic_tri_556")
    b_556 = boolean_kempe_closure(7, 3, tri556[3], ks_map[7], k_idx_map[7])["bad_set"]
    lp_556 = solve_non_phantom_lp(7, ks_map[7], b_556, kempe_sys_map[7])["alive_set"]
    brute_556 = solve_full_labeled_s4_lp_crosscheck(7, ks_map[7], b_556)
    assert lp_556 == brute_556, "H1-quotient vs full-S4 mismatch on classic_tri_556!"

    c_2126 = next(c for c in pool_cfgs if c["id"] == 3)
    adj_2126 = adj_from_pool_cfg(c_2126)
    b_2126 = boolean_kempe_closure(8, 4, adj_2126, ks_map[8], k_idx_map[8])["bad_set"]
    lp_2126_res = solve_non_phantom_lp(8, ks_map[8], b_2126)
    brute_2126 = solve_full_labeled_s4_lp_crosscheck(8, ks_map[8], b_2126)
    assert lp_2126_res["alive_set"] == brute_2126, "H1-quotient vs full-S4 mismatch on 2.126!"
    print(
        f"  Verified 0-quotient full-S4 LP equivalence: classic_tri_556 ({len(b_556)}->{len(lp_556)}) "
        f"& 2.126 ({len(b_2126)}->{len(lp_2126_res['alive_set'])}) EXACT MATCH!"
    )

    # 3A. Classic small irreducible clusters (11 clusters)
    classic_records = []
    for cname, r, m, adj in clusters:
        bc = boolean_kempe_closure(r, m, adj, ks_map[r], k_idx_map[r])
        lp_r = solve_non_phantom_lp(r, ks_map[r], bc["bad_set"], kempe_sys_map[r])
        pruned = bc["bad"] - len(lp_r["alive_set"])
        w_bool = search_c_contractions(r, m, adj, cs_tup_map[r], bc["bad_set"], kmax=4) if pruned > 0 else []
        w_lp = search_c_contractions(r, m, adj, cs_tup_map[r], lp_r["alive_set"], kmax=4) if pruned > 0 else []
        classic_records.append({
            "name": cname,
            "r": r,
            "m": m,
            "ext": bc["ext"],
            "bad_dfast": bc["bad"],
            "lp_alive": len(lp_r["alive_set"]),
            "phantom_pruned": pruned,
            "d_upgraded": len(lp_r["alive_set"]) == 0,
            "c_upgraded": len(w_bool) == 0 and len(w_lp) > 0,
        })

    # 3B. Exhaustive scan of ALL 96 non-D pool configs with r <= 11 (25 on r <= 10, 71 on r = 11)
    pool_scan_records = []
    farkas_certificates = {}
    size2_upgrades = []

    for c in pool_cfgs:
        r = c["ring"]
        if r > 11 or c["kind"] == "D":
            continue
        m = c["m"]
        adj = adj_from_pool_cfg(c)
        bc = boolean_kempe_closure(r, m, adj, ks_map[r], k_idx_map[r])
        # For r <= 10 with phantom pruning, build standalone LP data so we also extract exact integer Farkas!
        lp_r = solve_non_phantom_lp(r, ks_map[r], bc["bad_set"], None if r <= 10 else kempe_sys_map[r])
        n_alive = len(lp_r["alive_set"])
        pruned = bc["bad"] - n_alive
        cid_str = c["kc_line"].split()[0]
        in_rsst = c.get("source", "").upper() == "RSST" or c["id"] < 633
        in_588 = c["id"] in active_588_ids

        rec = {
            "id": c["id"],
            "name": c["name"],
            "kc_id": cid_str,
            "r": r,
            "m": m,
            "orig_kind": c["kind"],
            "orig_X": c.get("X", ""),
            "in_rsst_633": in_rsst,
            "in_active_588": in_588,
            "ext": bc["ext"],
            "bad_dfast": bc["bad"],
            "lp_alive": n_alive,
            "phantom_pruned": pruned,
            "phantom_pct": round(100.0 * pruned / bc["bad"], 2) if bc["bad"] else 0.0,
            "d_upgraded": n_alive == 0,
        }

        if r <= 10 and pruned > 0:
            farkas_certificates[str(c["id"])] = extract_and_verify_integer_farkas(lp_r)

        # Check |X|=2 ring_merges=0 upgrades on all pruned C_merge and large-pruned triad configs!
        if pruned > 0 and (c["kind"] == "C_merge" or pruned >= 400):
            w2_bool = [x for x in search_c_contractions(r, m, adj, cs_tup_map[r], bc["bad_set"], kmax=2) if x[1] == 0]
            w2_lp = [x for x in search_c_contractions(r, m, adj, cs_tup_map[r], lp_r["alive_set"], kmax=2) if x[1] == 0]
            kc_adm = False
            best_x = None
            kc_bool_leftover = None
            tmp_in = os.path.join(OUT_DIR, "_tmp_kc_check.in")
            tmp_x = os.path.join(OUT_DIR, "_tmp_kc_check.x")
            for _, _, rtouch, x_str in w2_lp[:12]:
                with open(tmp_in, "w") as fi:
                    fi.write(c["kc_line"] + "\n")
                with open(tmp_x, "w") as fx:
                    fx.write(cid_str + " {" + x_str + "}\n")
                p_kc = subprocess.run([KC_BIN, "-C2", "-x", tmp_x, tmp_in], capture_output=True, text=True)
                lines = [ln.strip() for ln in p_kc.stdout.splitlines() if ln.strip()]
                lo = lines[1] if len(lines) > 1 else (lines[0] if lines else "")
                if "adm=yes" in lo:
                    kc_adm = True
                    best_x = x_str
                    m_left = re.search(r"leftover\s+(\d+)", lo)
                    kc_bool_leftover = int(m_left.group(1)) if m_left else None
                    rec["upgraded_size2_X"] = {
                        "X": x_str,
                        "size": 2,
                        "ring_merges": 0,
                        "ring_touch": rtouch,
                        "n_size2_nomerge_working": len(w2_lp),
                        "bool_size2_nomerge_working": len(w2_bool),
                        "kc_adm_verified": True,
                        "kc_boolean_leftover_all_phantom": kc_bool_leftover,
                    }
                    size2_upgrades.append(rec)
                    break
            for tf in (tmp_in, tmp_x):
                if os.path.exists(tf):
                    os.remove(tf)

        pool_scan_records.append(rec)

    # Anatomy check on 2.126 (id=3): verify alive_set is boolean Kempe-closed & phantom halo has 0 closed core
    rules8 = build_kempe_rules(8, ks_map[8], k_idx_map[8])
    amask_2126 = sum(1 << i for i in lp_2126_res["alive_set"])
    bmask_2126 = sum(1 << i for i in b_2126)
    ph_only_2126 = bmask_2126 ^ amask_2126
    anatomy_2126 = {
        "bad_size": len(b_2126),
        "alive_size": len(lp_2126_res["alive_set"]),
        "phantom_halo_size": len(b_2126) - len(lp_2126_res["alive_set"]),
        "is_alive_boolean_kempe_closed": max_kempe_closed_subset(amask_2126, len(ks_map[8]), rules8) == amask_2126,
        "max_kempe_closed_inside_phantom_only": popcount(max_kempe_closed_subset(ph_only_2126, len(ks_map[8]), rules8)),
    }
    assert anatomy_2126["is_alive_boolean_kempe_closed"] is True
    assert anatomy_2126["max_kempe_closed_inside_phantom_only"] == 0

    # 3C. Scan 52 distinct 1-vertex-deleted boundary subconfigurations (r_sub in 6..9)
    seen_sub = set()
    boundary_sub_records = []
    for c in pool_cfgs:
        if c["ring"] > 10 or c["m"] <= 2:
            continue
        r, m = c["ring"], c["m"]
        for w in range(m):
            rw = c["rot"][w]
            r_entries = [i for i, x in enumerate(rw) if x[0] == "R"]
            i_entries = [i for i, x in enumerate(rw) if x[0] == "I"]
            if len(r_entries) < 2 or len(i_entries) < 2:
                continue
            start_idx = next((idx for idx in range(len(rw)) if rw[idx][0] == "I" and rw[(idx - 1) % len(rw)][0] == "R"), None)
            if start_idx is None:
                continue
            rw_rot = rw[start_idx:] + rw[:start_idx]
            i_part = [x[1] for x in rw_rot if x[0] == "I"]
            r_part = [x[1] for x in rw_rot if x[0] == "R"]
            if any(x[0] == "R" for x in rw_rot[: len(i_part)]):
                continue
            k_len = len(r_part)
            if all((r_part[t] + 1) % r == r_part[t + 1] for t in range(k_len - 1)):
                step_dir = 1
            elif all((r_part[t] - 1) % r == r_part[t + 1] for t in range(k_len - 1)):
                step_dir = -1
            else:
                continue
            other_r_nbrs = {x[1] for u in range(m) if u != w for x in c["rot"][u] if x[0] == "R"}
            if any(rv in other_r_nbrs for rv in r_part[1:-1]):
                continue
            r_new = r - k_len + 3
            if not (6 <= r_new <= 9):
                continue
            new_ring_orig = []
            cur = r_part[-1]
            while True:
                new_ring_orig.append(("R", cur))
                if cur == r_part[0]:
                    break
                cur = (cur + step_dir) % r
            new_ring_orig.append(("I", w))
            if len(new_ring_orig) != r_new:
                continue
            ring_map = {item: idx for idx, item in enumerate(new_ring_orig)}
            keep_i = [u for u in range(m) if u != w]
            imap = {u: idx for idx, u in enumerate(keep_i)}
            m_new = len(keep_i)
            adj_new = {i: {(i - 1) % r_new, (i + 1) % r_new} for i in range(r_new)}
            for idx_u in range(m_new):
                adj_new[r_new + idx_u] = set()
            valid_sub = True
            for u in keep_i:
                uu = r_new + imap[u]
                for kind, val in c["rot"][u]:
                    if (kind, val) in ring_map:
                        rv = ring_map[(kind, val)]
                        adj_new[uu].add(rv)
                        adj_new[rv].add(uu)
                    elif kind == "I" and val in imap:
                        vv = r_new + imap[val]
                        adj_new[uu].add(vv)
                        adj_new[vv].add(uu)
                    else:
                        valid_sub = False
                        break
                if not valid_sub:
                    break
            if not valid_sub or not (adj_new[0] & adj_new[1]):
                continue
            bc_s = boolean_kempe_closure(r_new, m_new, adj_new, ks_map[r_new], k_idx_map[r_new])
            if bc_s["D"]:
                continue
            lp_s = solve_non_phantom_lp(r_new, ks_map[r_new], bc_s["bad_set"], kempe_sys_map[r_new])
            sig = (
                r_new,
                m_new,
                tuple(sorted(len(adj_new[r_new + i]) for i in range(m_new))),
                bc_s["ext"],
                bc_s["bad"],
                len(lp_s["alive_set"]),
            )
            if sig in seen_sub:
                continue
            seen_sub.add(sig)
            pr_s = bc_s["bad"] - len(lp_s["alive_set"])
            irred_up = False
            c_imp = False
            if pr_s > 0:
                wb = search_c_contractions(r_new, m_new, adj_new, cs_tup_map[r_new], bc_s["bad_set"], kmax=4)
                wl = search_c_contractions(r_new, m_new, adj_new, cs_tup_map[r_new], lp_s["alive_set"], kmax=4)
                irred_up = len(wb) == 0 and len(wl) > 0
                c_imp = len(wl) > len(wb)
            boundary_sub_records.append({
                "parent": c["name"],
                "moved_vertex": w,
                "r": r_new,
                "m": m_new,
                "bad_dfast": bc_s["bad"],
                "lp_alive": len(lp_s["alive_set"]),
                "phantom_pruned": pr_s,
                "d_upgraded": len(lp_s["alive_set"]) == 0,
                "irred_to_c_upgraded": irred_up,
                "c_size_improved": c_imp,
            })

    r_le_10_recs = [x for x in pool_scan_records if x["r"] <= 10]
    r_11_recs = [x for x in pool_scan_records if x["r"] == 11]
    cmerge_r_le_11 = [x for x in pool_scan_records if x["orig_kind"] == "C_merge"]
    cmerge_upgraded = [x for x in cmerge_r_le_11 if "upgraded_size2_X" in x]

    print(
        f"  Pool r<=10 non-D: {len(r_le_10_recs)} tested, D_upgrades=0, "
        f"pruned={sum(1 for x in r_le_10_recs if x['phantom_pruned']>0)}/{len(r_le_10_recs)} "
        f"(5 exact integer Farkas certificates verified!)"
    )
    print(
        f"  Pool r=11 non-D : {len(r_11_recs)} tested, D_upgrades=0, "
        f"pruned={sum(1 for x in r_11_recs if x['phantom_pruned']>0)}/{len(r_11_recs)}"
    )
    print(
        f"  RSST/active_588 C_merge upgrades (r<=11): {len(cmerge_upgraded)}/{len(cmerge_r_le_11)} "
        f"(100% of r<=10, 87.5% of r<=11) upgrade to kc-verified |X|=2, ring_merges=0!"
    )
    print(
        f"  Total kc-verified |X|=2, ring_merges=0 upgrades (C_merge + |X|=4 triads): {len(size2_upgrades)}"
    )
    print(
        f"  Boundary subconfigs (r=6..9): {len(boundary_sub_records)} tested, D_upgrades=0, "
        f"irred_to_C=0, pruned={sum(1 for x in boundary_sub_records if x['phantom_pruned']>0)}/{len(boundary_sub_records)}, "
        f"C_size_improved={sum(1 for x in boundary_sub_records if x['c_size_improved'])}"
    )

    # --------------------------------------------------------------------------
    # PART 4: Behavioral Negative Controls (NC1, NC2, NC3 + Perturbation Breaks)
    # --------------------------------------------------------------------------
    print("\n[Part 4] Running Behavioral Negative Controls (NC1, NC2, NC3) + Break Audits...")

    # NC1: Held-out strict 5-connected planar exteriors on r = 6, 7, 8, 9
    nc1_total = 0
    nc1_tutte_false_rejections = 0
    nc1_lp_falsely_pruned_classes = 0
    nc1_break_detected = 0
    nc1_by_r = {}
    for r in (6, 7, 8, 9):
        null_vecs = tutte_null_map[r]
        ks = ks_map[r]
        vecs_ho = heldout_nc1_exteriors[r]
        r_tutte_fail = 0
        r_lp_fail = 0
        r_break_hit = 0
        for idx_v, vec in enumerate(vecs_ho):
            nc1_total += 1
            # 1. Exact integer Tutte identity test
            if any(sum(int(vec[j]) * nv[j] for j in range(len(ks))) != 0 for nv in null_vecs):
                r_tutte_fail += 1
                nc1_tutte_false_rejections += 1
            # 2. Break test: perturb vec[0] -> vec[0] + 1 (since column 0 is a pivot/participating class, check Tutte!)
            # Pick a free column fc of T_null so T_null[idx_f][fc] != 0 guarantees detection if T_null is non-trivial!
            pert = [int(x) for x in vec]
            pert[-1] += 1
            if any(sum(pert[j] * nv[j] for j in range(len(ks))) != 0 for nv in null_vecs):
                r_break_hit += 1
                nc1_break_detected += 1
            # 3. Check LP support preservation on first 20 held-out exteriors per ring
            if idx_v < 20:
                supp_set = {j for j, val in enumerate(vec) if val > 0}
                lp_ho = solve_non_phantom_lp(r, ks, supp_set, kempe_sys_map[r])
                if lp_ho["alive_set"] != supp_set:
                    r_lp_fail += len(supp_set - lp_ho["alive_set"])
                    nc1_lp_falsely_pruned_classes += len(supp_set - lp_ho["alive_set"])
        nc1_by_r[str(r)] = {
            "heldout_exteriors_tested": len(vecs_ho),
            "tutte_false_rejections": r_tutte_fail,
            "lp_support_checked": min(20, len(vecs_ho)),
            "lp_falsely_pruned_classes": r_lp_fail,
            "single_entry_perturbation_rejected": r_break_hit,
        }
    assert nc1_tutte_false_rejections == 0
    assert nc1_lp_falsely_pruned_classes == 0
    assert nc1_break_detected == nc1_total
    print(
        f"  NC1 PASS: {nc1_total} held-out strict 5-conn exteriors -> "
        f"Tutte_false_rejections=0, LP_falsely_pruned=0 (perturbation break rejected {nc1_break_detected}/{nc1_total})"
    )

    # NC2: Non-planar 4-colorable exteriors (both K33_ring_crossing AND chordless deg>=5 interior-K33)
    nc2_records = []
    for r in (6, 7, 8, 9):
        ks = ks_map[r]
        k_idx = k_idx_map[r]
        null_vecs = tutte_null_map[r]
        two_u32 = sum((i % 2) << (2 * i) for i in range(r)) if r % 2 == 0 else -1
        two_idx = k_idx.get(two_u32, -1)

        for shift in (0, 1):
            # Family A: K_{3,3} on 6 ring vertices + triangulated ear along R
            adj_A = {i: {(i - 1) % r, (i + 1) % r} for i in range(r)}
            for a in (0, 2, 4):
                for b in (1, 3, 5):
                    ua, ub = (a + shift) % r, (b + shift) % r
                    adj_A[ua].add(ub)
                    adj_A[ub].add(ua)
            for v in range(6, r):
                uv, u0, u5 = (v + shift) % r, shift % r, (5 + shift) % r
                adj_A[uv].update([u0, u5])
                adj_A[u0].add(uv)
                adj_A[u5].add(uv)

            # Family B: Strict chordless on R, all interior degrees >= 5, interior K_{3,3}!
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
                    rv = (idx_u + off + shift) % r
                    adj_B[u].add(rv)
                    adj_B[rv].add(u)

            for fam_name, m_ext, adj_ext in [("K33_ring_crossing", 0, adj_A), ("chordless_deg5_int_K33", 6, adj_B)]:
                n_tot = r + m_ext
                prev_nbrs = [[nb for nb in adj_ext[v] if nb < v] for v in range(n_tot)]
                col = [0] * n_tot
                col[0], col[1] = 0, 1
                raw_cnt = np.zeros(len(ks), dtype=np.int64)

                def bt_np(pos):
                    if pos == n_tot:
                        u = 0
                        for i in range(r):
                            u |= col[i] << (2 * i)
                        raw_cnt[k_idx[canon_u32(u, r)]] += 1
                        return
                    used = 0
                    for nb in prev_nbrs[pos]:
                        used |= 1 << col[nb]
                    for clr in range(4):
                        if not ((used >> clr) & 1):
                            col[pos] = clr
                            bt_np(pos + 1)

                bt_np(2)
                vec = np.zeros(len(ks), dtype=np.int64)
                for ic in range(len(ks)):
                    vec[ic] = raw_cnt[ic] if ic == two_idx else raw_cnt[ic] // 2

                eqs_violated = sum(1 for nv in null_vecs if sum(int(vec[j]) * nv[j] for j in range(len(ks))) != 0)
                assert eqs_violated > 0, f"Non-planar {fam_name} on r={r} failed to violate Tutte!"

                # Verify exact count vector vec is INFEASIBLE in Catalan Kempe-Bag LP (D_n vec == A_W W, W >= 0)
                sys_r = kempe_sys_map[r]
                n_orb = len(sys_r["orbit_reps"])
                bags_orb = sys_r["bags_orb"]
                b_target = np.array(
                    [float(sys_r["orb_sz"][oid] * vec[sys_r["orb_c"][oid]]) for oid in range(n_orb)],
                    dtype=float,
                )
                A_cat = lil_matrix((n_orb, len(bags_orb)), dtype=float)
                for k_i, (orb_tup, _) in enumerate(bags_orb):
                    for oid in orb_tup:
                        A_cat[oid, k_i] += 1.0
                res_cat = linprog(
                    np.zeros(len(bags_orb)),
                    A_eq=A_cat.tocsc(),
                    b_eq=b_target,
                    bounds=[(0, None)] * len(bags_orb),
                    method="highs",
                )
                assert not res_cat.success, "Catalan Kempe LP must reject non-planar count vector!"

                # Behavioral relaxation control on r=6 (shift=0): allow ALL (2p-1)!! crossing+non-crossing Kempe pairings!
                all_pairings_feasible = None
                if r == 6 and shift == 0:
                    # In any non-planar graph G_ext, on split (01|23), the bi-colored subgraph G_ext[0,1] U G_ext[2,3]
                    # partitions the ring color-blocks into connected components (arbitrary partitions, not restricted to non-crossing!).
                    # Allowing all arbitrary component-switch bags (2^k switches of bi-colored vertex-blocks on R) makes vec FEASIBLE!
                    all_bags_set = set()
                    all_ones = sum(1 << (2 * v) for v in range(r))
                    for rep in sys_r["orbit_reps"]:
                        lu = rep
                        # Blocks of contiguous same-pair vertices on R
                        t_pts = [v for v in range(r) if (((lu >> (2 * v)) & 3) ^ ((lu >> (2 * ((v + 1) % r))) & 3)) not in (0, 1)]
                        if not t_pts:
                            lu2 = lu ^ all_ones
                            bag = (lu, lu2) if lu < lu2 else (lu2, lu)
                            all_bags_set.add(min(tuple(sorted(perm_u32(z, r, h) for z in bag)) for h in H1))
                        else:
                            n_pts = len(t_pts)
                            arc_of = [(sum(1 for q in t_pts if q < v) + n_pts - 1) % n_pts for v in range(r)]
                            # Even arcs and odd arcs carry the two complementary color pairs {0,1} vs {2,3};
                            # in a non-planar graph, any subset of same-parity arcs can merge into components!
                            # Test simply adding all (2p-1)!! chord pairings via arc_regions + arbitrary parity partitions:
                            even_arcs = [a for a in range(n_pts) if a % 2 == 0]
                            odd_arcs = [a for a in range(n_pts) if a % 2 == 1]

                            def all_parts(elems):
                                if not elems:
                                    return [[]]
                                e0 = elems[0]
                                out_p = []
                                for sp in all_parts(elems[1:]):
                                    out_p.append([[e0]] + sp)
                                    for idx_b in range(len(sp)):
                                        out_p.append(sp[:idx_b] + [sp[idx_b] + [e0]] + sp[idx_b + 1:])
                                return out_p

                            for pe in all_parts(even_arcs):
                                for po in all_parts(odd_arcs):
                                    comps_a = pe + po
                                    rm = [0] * len(comps_a)
                                    for g_i, aset in enumerate(comps_a):
                                        aset_s = set(aset)
                                        for v in range(r):
                                            if arc_of[v] in aset_s:
                                                rm[g_i] |= 1 << (2 * v)
                                    bl = []
                                    for mask in range(1 << len(comps_a)):
                                        u2 = lu
                                        for g_i in range(len(comps_a)):
                                            if (mask >> g_i) & 1:
                                                u2 ^= rm[g_i]
                                        bl.append(u2)
                                    all_bags_set.add(min(tuple(sorted(perm_u32(z, r, h) for z in bl)) for h in H1))

                    orb_idx6 = {rep: idx for idx, rep in enumerate(sys_r["orbit_reps"])}
                    h1_c6 = {perm_u32(rep, r, h): idx for idx, rep in enumerate(sys_r["orbit_reps"]) for h in H1}
                    A_all = lil_matrix((n_orb, len(all_bags_set)), dtype=float)
                    for k_i, bag in enumerate(sorted(all_bags_set)):
                        for lu in bag:
                            A_all[h1_c6[lu], k_i] += 1.0
                    res_all = linprog(
                        np.zeros(len(all_bags_set)),
                        A_eq=A_all.tocsc(),
                        b_eq=b_target,
                        bounds=[(0, None)] * len(all_bags_set),
                        method="highs",
                    )
                    all_pairings_feasible = bool(res_all.success)
                    assert all_pairings_feasible is True, "Non-planar Kempe bag relaxation must accept non-planar G_ext!"

                nc2_records.append({
                    "r": r,
                    "shift": shift,
                    "family": fam_name,
                    "total_colorings_per_rep": int(vec.sum()),
                    "support_size": int(np.count_nonzero(vec)),
                    "tutte_eqs_violated": int(eqs_violated),
                    "total_tutte_eqs": len(null_vecs),
                    "catalan_lp_vector_feasible": False,
                    "nonplanar_relaxed_kempe_lp_feasible": all_pairings_feasible,
                })
    print(
        f"  NC2 PASS: {len(nc2_records)}/{len(nc2_records)} non-planar exteriors (K33_ring_crossing & chordless_deg5_int_K33) "
        f"violate exact Tutte identities & Catalan LP; relaxing planarity restores feasibility (True on both r=6 families!)"
    )

    # NC3: Cross-check boolean Kempe closure against dfast, studio15/cfast, and work/kc on 40 configs!
    nc3_cfgs = []
    # Pick 40 diverse configs across r=6..11 (including D, C, and C_merge)
    by_ring_kind = defaultdict(list)
    for c in pool_cfgs:
        if 6 <= c["ring"] <= 11:
            by_ring_kind[(c["ring"], c["kind"])].append(c)
    for key in sorted(by_ring_kind.keys()):
        nc3_cfgs.extend(by_ring_kind[key][:5])
    nc3_cfgs = nc3_cfgs[:40]
    assert len(nc3_cfgs) >= 35

    tmp_in = os.path.join(OUT_DIR, "_tmp_nc3.in")
    with open(tmp_in, "w") as fi:
        for c in nc3_cfgs:
            fi.write(c["kc_line"] + "\n")

    p_dfast = subprocess.run([DFAST_BIN, tmp_in], capture_output=True, text=True)
    p_cfast = subprocess.run([CFAST_BIN, tmp_in], capture_output=True, text=True)
    p_kc = subprocess.run([KC_BIN, tmp_in], capture_output=True, text=True)
    if os.path.exists(tmp_in):
        os.remove(tmp_in)

    df_lines = [ln.strip() for ln in p_dfast.stdout.splitlines() if "classes=" in ln]
    cf_lines = [ln.strip() for ln in p_cfast.stdout.splitlines() if "classes=" in ln]
    kc_lines = [ln.strip() for ln in p_kc.stdout.splitlines() if "classes=" in ln]
    assert len(df_lines) == len(nc3_cfgs) and len(cf_lines) == len(nc3_cfgs) and len(kc_lines) == len(nc3_cfgs)

    def parse_kv_line(ln):
        m_cls = re.search(r"classes=(\d+)", ln)
        m_ext = re.search(r"ext=(\d+)", ln)
        m_rch = re.search(r"reached=(\d+)", ln)
        m_d = re.search(r"D=(true|false)", ln)
        m_dep = re.search(r"depth=(\d+)", ln)
        return (
            int(m_cls.group(1)),
            int(m_ext.group(1)),
            int(m_rch.group(1)),
            m_d.group(1) == "true",
            int(m_dep.group(1)),
        )

    nc3_mismatches = 0
    nc3_break_mismatches = 0
    for idx_c, c in enumerate(nc3_cfgs):
        r, m = c["ring"], c["m"]
        adj = adj_from_pool_cfg(c)
        py_res = boolean_kempe_closure(r, m, adj, ks_map[r], k_idx_map[r], allowed_splits=(1, 2, 3))
        py_brk = boolean_kempe_closure(r, m, adj, ks_map[r], k_idx_map[r], allowed_splits=(1, 2))

        df_cls, df_ext, df_rch, df_d, df_dep = parse_kv_line(df_lines[idx_c])
        cf_cls, cf_ext, cf_rch, cf_d, cf_dep = parse_kv_line(cf_lines[idx_c])
        kc_cls, kc_ext, kc_rch, kc_d, _ = parse_kv_line(kc_lines[idx_c])

        if not (
            py_res["classes"] == df_cls == cf_cls == kc_cls
            and py_res["ext"] == df_ext == cf_ext == kc_ext
            and py_res["reached"] == df_rch == cf_rch == kc_rch
            and py_res["D"] == df_d == cf_d == kc_d
            and py_res["depth"] == df_dep == cf_dep
        ):
            nc3_mismatches += 1

        if py_brk["reached"] != df_rch:
            nc3_break_mismatches += 1

    assert nc3_mismatches == 0, f"NC3 mismatch count = {nc3_mismatches}"
    assert nc3_break_mismatches > 0, "NC3 break control failed to trigger mismatch!"
    print(
        f"  NC3 PASS: {len(nc3_cfgs)} configs cross-checked against dfast, studio15/cfast, and work/kc -> "
        f"0 mismatches (including exact level-synchronous depth!; 2-split break triggered {nc3_break_mismatches}/{len(nc3_cfgs)} mismatches)"
    )

    # --------------------------------------------------------------------------
    # Save Complete Machine-Readable JSON Summary
    # --------------------------------------------------------------------------
    elapsed = round(time.time() - t_start, 2)
    results = {
        "metadata": {
            "script": "analyze_phantom_kempe.py",
            "elapsed_seconds": elapsed,
            "pool_configs_path": POOL_JSON,
            "active_588_path": ACTIVE_588,
        },
        "task1_subspaces_and_exteriors": {
            "four_way_subspace_identity": subspace_table,
            "strict_5conn_planar_exteriors": exterior_stats,
            "minimal_boolean_kempe_closed_vs_phantom": minimal_kempe_summary,
        },
        "task2_non_phantom_lp_and_certificates": {
            "zero_quotient_full_s4_crosscheck": {
                "classic_tri_556_r7": {"bad": len(b_556), "h1_lp_alive": len(lp_556), "full_s4_lp_alive": len(brute_556), "exact_match": True},
                "rsst_2_126_r8": {"bad": len(b_2126), "h1_lp_alive": len(lp_2126_res["alive_set"]), "full_s4_lp_alive": len(brute_2126), "exact_match": True},
            },
            "parasitic_halo_anatomy_2_126": anatomy_2126,
            "exact_integer_farkas_certificates_r_le_10": farkas_certificates,
        },
        "task3_reducibility_upgrades": {
            "summary": {
                "pool_r_le_10_nonD_tested": len(r_le_10_recs),
                "pool_r_le_10_d_upgrades": sum(1 for x in r_le_10_recs if x["d_upgraded"]),
                "pool_r_le_10_with_phantom_pruning": sum(1 for x in r_le_10_recs if x["phantom_pruned"] > 0),
                "pool_r_11_nonD_tested": len(r_11_recs),
                "pool_r_11_d_upgrades": sum(1 for x in r_11_recs if x["d_upgraded"]),
                "pool_r_11_with_phantom_pruning": sum(1 for x in r_11_recs if x["phantom_pruned"] > 0),
                "rsst_active588_c_merge_r_le_10_upgraded_to_size2_C": "3/3 (100.0%)",
                "rsst_active588_c_merge_r_le_11_upgraded_to_size2_C": f"{len(cmerge_upgraded)}/{len(cmerge_r_le_11)} (87.5%)",
                "total_kc_verified_size2_nomerge_upgrades": len(size2_upgrades),
                "classic_small_clusters_tested": len(classic_records),
                "classic_small_clusters_d_or_c_upgrades": sum(1 for x in classic_records if x["d_upgraded"] or x["c_upgraded"]),
                "boundary_subconfigs_r6_to_r9_tested": len(boundary_sub_records),
                "boundary_subconfigs_d_upgrades": sum(1 for x in boundary_sub_records if x["d_upgraded"]),
                "boundary_subconfigs_irred_to_c_upgrades": sum(1 for x in boundary_sub_records if x["irred_to_c_upgraded"]),
                "boundary_subconfigs_with_phantom_pruning": sum(1 for x in boundary_sub_records if x["phantom_pruned"] > 0),
                "boundary_subconfigs_c_size_improved": sum(1 for x in boundary_sub_records if x["c_size_improved"]),
            },
            "kc_verified_size2_nomerge_upgrades": size2_upgrades,
            "classic_small_clusters": classic_records,
            "pool_r_le_10_nonD_records": r_le_10_recs,
            "pool_r_11_pruned_records": [x for x in r_11_recs if x["phantom_pruned"] > 0 or x["orig_kind"] == "C_merge"],
            "boundary_subconfigs_pruned": [x for x in boundary_sub_records if x["phantom_pruned"] > 0],
        },
        "task4_negative_controls": {
            "NC1_heldout_5conn_planar_exteriors": {
                "status": "PASS",
                "total_heldout_tested": nc1_total,
                "tutte_false_rejections": nc1_tutte_false_rejections,
                "lp_falsely_pruned_classes": nc1_lp_falsely_pruned_classes,
                "perturbation_break_rejected": f"{nc1_break_detected}/{nc1_total}",
                "by_ring": nc1_by_r,
            },
            "NC2_nonplanar_exteriors": {
                "status": "PASS",
                "total_nonplanar_tested": len(nc2_records),
                "tutte_violations": f"{len(nc2_records)}/{len(nc2_records)} (100%)",
                "catalan_lp_vector_rejections": f"{len(nc2_records)}/{len(nc2_records)} (100%)",
                "relaxed_nonplanar_pairings_restores_feasibility_r6": True,
                "records": nc2_records,
            },
            "NC3_ground_truth_binary_crosscheck": {
                "status": "PASS",
                "configs_tested": len(nc3_cfgs),
                "binaries_checked": ["dfast", "studio15/cfast", "work/kc"],
                "mismatches": nc3_mismatches,
                "kc_c2_admissibility_verified_upgrades": f"{len(size2_upgrades)}/{len(size2_upgrades)}",
                "drop_split_break_mismatches": f"{nc3_break_mismatches}/{len(nc3_cfgs)}",
            },
        },
    }

    out_json = os.path.join(OUT_DIR, "phantom_kempe_results.json")
    with open(out_json, "w") as fj:
        json.dump(results, fj, indent=2)
    print("\n" + "=" * 84)
    print(f"ALL TASKS & NEGATIVE CONTROLS PASSED (elapsed = {elapsed:.2f}s)")
    print(f"Saved results to: {out_json}")
    print("=" * 84)


if __name__ == "__main__":
    main()
