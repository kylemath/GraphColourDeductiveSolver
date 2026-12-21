#!/usr/bin/env python3
"""
probe5_e6_static_ipr_and_567.py

Exact zero-float static (0-Kempe) reducibility explorer for Choi-Kim Fano E_6
(arXiv:2610.29131, Problem 1.3) on:
  1. Small planar configurations (deg 5, deg 6, 5-5, 5-6, 5-5-5, 5-5-6, 5-6-6,
     6-6-6, 5-5-5-5, 5-5-5-6, 5-5-6-6, 5-6-6-6, 6-6-6-6, etc.)
  2. Subdisks of the infinite IPR fullerene 5-cone C_5 = {5^1, 6^infty}
     (including [5; 6^5] at r=10, m=6, and r=7..9 partial collars)
  3. Subdisks of the infinite flat hexagonal grid T_6 = {6^infty}

Because GrandSurvivorTheorems.lean (Thms 1A-1B) proves Kempe(S_0) = S_0 identically
in E_6 (zero 2-color Kempe swaps + Universal 3-Step Collar Lemma), ANY discharging
proof of E_6 must rely on static (0-Kempe) C- or D-reducibility:
  - Pure-interior replacement K' (|V_int(K')| < |V_int(K)|, zero ring identifications):
    preserves simple triangulations unconditionally without I6C!
  - Identified C-reduction K' (non-adjacent ring vertex identifications, |V(K')| < |V(K)|).
"""

from __future__ import annotations

import itertools
import json
import sys
import time
from collections import deque
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

S6 = (1, 2, 3, 4, 5, 6)
# Precompute exact F_2 3x3 determinant table on 0..7
DET = [[[0] * 8 for _ in range(8)] for _ in range(8)]
for a in range(1, 8):
    for b in range(1, 8):
        for c in range(1, 8):
            if a != b and b != c and a != c and (a ^ b ^ c) != 0:
                DET[a][b][c] = 1

# Adjacency lookup: valid c in S6 given (a, b) with a != b
VALID_THIRD: Dict[Tuple[int, int], Tuple[int, ...]] = {}
for a in S6:
    for b in S6:
        if a != b:
            VALID_THIRD[(a, b)] = tuple(c for c in S6 if DET[a][b][c] == 1)

# S_4 = Stab_{GL_3(F_2)}(7) canonicalization of ring colorings to compress search 24x!
def build_s4_perms() -> List[Tuple[int, ...]]:
    perms = []
    for e1 in S6:
        for e2 in S6:
            if e2 == e1:
                continue
            for e3 in S6:
                if DET[e1][e2][e3] == 0:
                    continue
                p = [0] * 8
                for x in range(8):
                    p[x] = (e1 if (x & 1) else 0) ^ (e2 if (x & 2) else 0) ^ (e3 if (x & 4) else 0)
                if p[7] == 7:
                    perms.append(tuple(p))
    assert len(perms) == 24
    return perms

S4_PERMS = build_s4_perms()

# Canonical representative under S_4 (fixing first vertex to 1, second to 2 if distinct -> actually
# S_4 acts transitively on ordered distinct pairs (a, b) with a^b != 7 (24 pairs!) and on antipodal
# pairs (a, a^7) (6 pairs, stabilizer order 4)!).
# Wait: for a ring coloring with adjacent vertices distinct, (c0, c1) can either have c0^c1 != 7
# (24 ordered pairs -> unique S_4 image mapping (c0,c1)->(1,2)!) or c0^c1 == 7 (6 ordered pairs ->
# 4 S_4 perms mapping (c0,c1)->(1,6)). We canonicalize exact S_4 orbits cleanly!

def s4_canon(col: Tuple[int, ...]) -> Tuple[int, ...]:
    c0, c1 = col[0], col[1]
    if (c0 ^ c1) != 7:
        # Find unique perm mapping c0->1, c1->2
        for p in S4_PERMS:
            if p[c0] == 1 and p[c1] == 2:
                return tuple(p[x] for x in col)
    else:
        best = None
        for p in S4_PERMS:
            if p[c0] == 1 and p[c1] == 6:
                cand = tuple(p[x] for x in col)
                if best is None or cand < best:
                    best = cand
        return best  # type: ignore
    raise RuntimeError("unreachable")


def enum_s4_proper_ring_reps(r: int) -> List[Tuple[int, ...]]:
    """Enumerate all S_4-canonical proper S_6-colorings of C_r (adjacent vertices distinct)."""
    reps: List[Tuple[int, ...]] = []
    # Case 1: (c0, c1) = (1, 2) -> unique canonical rep per orbit!
    # Case 2: (c0, c1) = (1, 6) -> take min over 4 perms fixing (1, 6)
    fix16 = [p for p in S4_PERMS if p[1] == 1 and p[6] == 6]
    assert len(fix16) == 4

    def dfs(pos: int, cur: List[int], is_antipodal: bool):
        if pos == r:
            if cur[-1] == cur[0]:
                return
            t = tuple(cur)
            if not is_antipodal:
                reps.append(t)
            else:
                # Check if t is min under fix16
                for p in fix16:
                    cand = tuple(p[x] for x in t)
                    if cand < t:
                        return
                reps.append(t)
            return
        prev = cur[-1]
        for c in S6:
            if c != prev:
                cur.append(c)
                dfs(pos + 1, cur, is_antipodal)
                cur.pop()

    dfs(2, [1, 2], False)
    dfs(2, [1, 6], True)
    return reps


def compute_s0_bitmask(
    r: int,
    n_int: int,
    triangles: List[Tuple[int, int, int]],
    reps: List[Tuple[int, ...]],
) -> Tuple[int, int]:
    """
    Compute exact bitmask over `reps` of ring colorings extending to the triangulated disk
    with ring vertices 0..r-1 and interior vertices r..r+n_int-1.
    Uses fast constraint propagation / backtracking on interior vertices.
    Returns (mask, count_extending_reps).
    """
    # Order interior vertices by maximum already-assigned incident triangles (greedy peel order)
    assigned = set(range(r))
    order: List[int] = []
    tri_at_step: List[List[Tuple[int, int]]] = []
    # Also check triangles with ALL 3 vertices on the ring (0-vertex triangulations / chords!)
    ring_tris = [t for t in triangles if max(t) < r]

    remaining = list(range(r, r + n_int))
    while remaining:
        best_v = None
        best_score = (-1, -1)
        for v in remaining:
            # count triangles with v and 2 vertices in assigned
            closed_t = sum(1 for t in triangles if v in t and all(u == v or u in assigned for u in t))
            touch_a = len({u for t in triangles if v in t for u in t if u in assigned})
            sc = (closed_t, touch_a)
            if sc > best_score:
                best_score = sc
                best_v = v
        assert best_v is not None
        order.append(best_v)
        pairs = []
        for a, b, c in triangles:
            if best_v in (a, b, c):
                others = [u for u in (a, b, c) if u != best_v]
                if others[0] in assigned and others[1] in assigned:
                    pairs.append((others[0], others[1]))
        tri_at_step.append(pairs)
        assigned.add(best_v)
        remaining.remove(best_v)

    # Also keep adjacency constraints (edge endpoints must be distinct, since every triangle needs distinct verts)
    # Note: every interior vertex in a triangulation lies in triangles, so if a pair (u,w) isn't yet closed,
    # wait: an edge (v, u) with u in assigned forces col[v] != col[u]!
    adj_assigned: List[List[int]] = []
    seen = set(range(r))
    for v in order:
        nbrs = sorted({u for t in triangles if v in t for u in t if u != v and u in seen})
        adj_assigned.append(nbrs)
        seen.add(v)

    col = [0] * (r + n_int)
    mask = 0
    cnt = 0

    def solve(step: int) -> bool:
        if step == n_int:
            return True
        v = order[step]
        pairs = tri_at_step[step]
        nbrs = adj_assigned[step]
        # Intersect allowed colors
        # Start with bitmask of S6 = {1..6} -> bits 1..6 = 0b1111110 = 126
        avail = 126
        for u in nbrs:
            avail &= ~(1 << col[u])
        for u, w in pairs:
            cu, cw = col[u], col[w]
            if cu == cw:
                return False
            # forbid cu, cw, and cu^cw
            avail &= ~(1 << cu)
            avail &= ~(1 << cw)
            avail &= ~(1 << (cu ^ cw))
            if avail == 0:
                return False
        while avail:
            lsb = avail & -avail
            c = lsb.bit_length() - 1
            avail ^= lsb
            col[v] = c
            if solve(step + 1):
                return True
        return False

    for idx, rep in enumerate(reps):
        ok_ring = True
        for a, b, c in ring_tris:
            if DET[rep[a]][rep[b]][rep[c]] == 0:
                ok_ring = False
                break
        if not ok_ring:
            continue
        for i in range(r):
            col[i] = rep[i]
        if solve(0):
            mask |= (1 << idx)
            cnt += 1
    return mask, cnt


# =============================================================================
# Build clean triangulated disks directly from planar embedding / 2D coordinates
# =============================================================================

def build_disk_from_adj(
    ring: List[int],
    int_verts: List[int],
    tris: List[Tuple[int, int, int]],
) -> Tuple[int, int, List[Tuple[int, int, int]]]:
    """Remap vertices so ring is 0..r-1 and int_verts are r..r+m-1."""
    mapping = {v: i for i, v in enumerate(ring)}
    for j, v in enumerate(int_verts):
        mapping[v] = len(ring) + j
    mapped_tris = [(mapping[a], mapping[b], mapping[c]) for a, b, c in tris]
    return len(ring), len(int_verts), mapped_tris


def build_wheel(d: int) -> Tuple[int, int, List[Tuple[int, int, int]]]:
    # Ring 0..d-1, center d
    tris = [(d, i, (i + 1) % d) for i in range(d)]
    return d, 1, tris


def build_two_adj_vertices(d1: int, d2: int) -> Tuple[int, int, List[Tuple[int, int, int]]]:
    """Two adjacent interior vertices u (deg d1) and v (deg d2) sharing 2 common ring neighbors."""
    # Common ring neighbors: 0 and (d1 - 2)
    # u is adjacent to ring 0, 1, ..., d1-2 and v (total d1-1 + 1 = d1)
    # v is adjacent to ring d1-2, d1-1, ..., r-1, 0 and u (total d2-1 + 1 = d2)
    r = d1 + d2 - 4
    u, v = r, r + 1
    tris = []
    # around u: 0->1->...->(d1-2)->v->0
    for i in range(d1 - 2):
        tris.append((u, i, i + 1))
    tris.append((u, d1 - 2, v))
    tris.append((u, v, 0))
    # around v: (d1-2)->(d1-1)->...->(r-1)->0->u->(d1-2)
    for i in range(d1 - 2, r - 1):
        tris.append((v, i, i + 1))
    tris.append((v, r - 1, 0))
    return r, 2, tris


def build_triangle_3int(d0: int, d1: int, d2: int) -> Tuple[int, int, List[Tuple[int, int, int]]]:
    """Three pairwise adjacent interior vertices forming an interior triangle (u0,u1,u2)."""
    # u0 has d0-2 ring neighbors: a0..a_{k0-1} where k0 = d0-2 (shared boundary verts between u_i and u_{i+1})
    # Specifically: shared ring vertices s01 (between u0,u1), s12 (between u1,u2), s20 (between u2,u0).
    # Number of ring edges on u0 = d0 - 3, on u1 = d1 - 3, on u2 = d2 - 3.
    # Total ring length r = (d0 - 3) + (d1 - 3) + (d2 - 3) = d0 + d1 + d2 - 9.
    e0, e1, e2 = d0 - 3, d1 - 3, d2 - 3
    r = e0 + e1 + e2
    u0, u1, u2 = r, r + 1, r + 2
    tris = [(u0, u1, u2)]
    s20 = 0
    s01 = e0
    s12 = e0 + e1
    # u0: s20 -> ... -> s01
    for i in range(s20, s01):
        tris.append((u0, i, i + 1))
    tris.append((u0, s01, u1))
    # u1: s01 -> ... -> s12
    for i in range(s01, s12):
        tris.append((u1, i, i + 1))
    tris.append((u1, s12, u2))
    # u2: s12 -> ... -> s20
    for i in range(s12, r):
        tris.append((u2, i, (i + 1) % r))
    tris.append((u2, s20, u0))
    return r, 3, tris


def build_ipr_cone_patch(num_hex_around_5: int) -> Tuple[int, int, List[Tuple[int, int, int]]]:
    """
    Subdisk of the infinite IPR 5-cone C_5 = {5^1, 6^infty}:
    Center pentagon c (deg 5), surrounded by k adjacent hexagons (k in 1..5).
    - k=1: [5, 6] -> r=7, m=2
    - k=2: [5, 6, 6] -> r=8, m=3
    - k=3: [5, 6, 6, 6] -> r=9, m=4
    - k=4: [5, 6, 6, 6, 6] -> r=10, m=5
    - k=5: [5; 6^5] full 1-ball -> r=10, m=6
    """
    k = num_hex_around_5
    # Build full [5; 6^5] first:
    # center = 'c', 5 inner neighbors h0..h4 (deg 6 each), 10 outer ring vertices o0..o9:
    # h_i connects to c, h_{i-1}, o_{2i-1}, o_{2i}, o_{2i+1}, h_{i+1}
    # Let's verify degrees of h_i: 6! And c has degree 5!
    full_tris = []
    for i in range(5):
        hi = f"h{i}"
        hnext = f"h{(i + 1) % 5}"
        o_mid = f"o{2 * i}"
        o_shared = f"o{2 * i + 1}"
        o_prev = f"o{(2 * i - 1) % 10}"
        full_tris.append(("c", hi, hnext))
        full_tris.append((hi, o_prev, o_mid))
        full_tris.append((hi, o_mid, o_shared))
        full_tris.append((hi, o_shared, hnext))

    if k == 5:
        ring = [f"o{i}" for i in range(10)]
        ints = ["c"] + [f"h{i}" for i in range(5)]
        return build_disk_from_adj(ring, ints, full_tris)

    # Keep only interior vertices {'c', h0..h_{k-1}} and all incident triangles!
    int_set = {"c"} | {f"h{i}" for i in range(k)}
    kept_tris = [t for t in full_tris if any(v in int_set for v in t)]
    # Extract boundary cycle in cyclic order from boundary directed edges
    # Every interior edge appears twice; boundary edges appear once.
    edge_cnt: Dict[Tuple[str, str], int] = {}
    for a, b, c in kept_tris:
        for u, v in ((a, b), (b, c), (c, a)):
            key = (u, v) if u < v else (v, u)
            edge_cnt[key] = edge_cnt.get(key, 0) + 1
    b_adj: Dict[str, List[str]] = {}
    for (u, v), cnt in edge_cnt.items():
        if cnt == 1:
            b_adj.setdefault(u, []).append(v)
            b_adj.setdefault(v, []).append(u)
    assert all(len(nb) == 2 for nb in b_adj.values()), f"Non-simple boundary for k={k}: {b_adj}"
    start = next(iter(b_adj))
    ring = [start, b_adj[start][0]]
    while True:
        nxt = [x for x in b_adj[ring[-1]] if x != ring[-2]][0]
        if nxt == start:
            break
        ring.append(nxt)
    assert len(ring) == len(b_adj)
    ints = sorted(int_set)
    return build_disk_from_adj(ring, ints, kept_tris)


def build_hex_grid_patch(coords: List[Tuple[int, int]]) -> Tuple[int, int, List[Tuple[int, int, int]]]:
    """
    Build the closed triangulation induced by interior vertices `coords` on the infinite flat
    hexagonal grid T_6 (axial coordinates (q, r) with 6 neighbors: (+1,0),(0,+1),(-1,+1),(-1,0),(0,-1),(+1,-1)).
    """
    dirs = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    int_set = set(coords)
    tri_set: Set[Tuple[Tuple[int, int], Tuple[int, int], Tuple[int, int]]] = set()
    for q, r in coords:
        for i in range(6):
            dq1, dr1 = dirs[i]
            dq2, dr2 = dirs[(i + 1) % 6]
            a = (q, r)
            b = (q + dq1, r + dr1)
            c = (q + dq2, r + dr2)
            tri = tuple(sorted((a, b, c)))
            tri_set.add(tri)  # type: ignore
    tris = list(tri_set)
    # Extract boundary cycle
    edge_cnt: Dict[Tuple[Tuple[int, int], Tuple[int, int]], int] = {}
    for a, b, c in tris:
        for u, v in ((a, b), (b, c), (c, a)):
            key = (u, v) if u < v else (v, u)
            edge_cnt[key] = edge_cnt.get(key, 0) + 1
    b_adj: Dict[Tuple[int, int], List[Tuple[int, int]]] = {}
    for (u, v), cnt in edge_cnt.items():
        if cnt == 1:
            b_adj.setdefault(u, []).append(v)
            b_adj.setdefault(v, []).append(u)
    assert all(len(nb) == 2 for nb in b_adj.values()), "Non-simple boundary on hex patch!"
    start = min(b_adj)
    ring = [start, b_adj[start][0]]
    while True:
        nxt = [x for x in b_adj[ring[-1]] if x != ring[-2]][0]
        if nxt == start:
            break
        ring.append(nxt)
    assert len(ring) == len(b_adj)
    return build_disk_from_adj(ring, sorted(int_set), tris)


# =============================================================================
# Enumerate ALL 0-vertex (Catalan + identified) & 1-vertex chordless reducers!
# =============================================================================

def enum_catalan_triangulations(r: int) -> List[List[Tuple[int, int, int]]]:
    """All C_{r-2} triangulations of convex r-gon (0..r-1)."""
    memo: Dict[Tuple[int, ...], List[List[Tuple[int, int, int]]]] = {}

    def solve(verts: Tuple[int, ...]) -> List[List[Tuple[int, int, int]]]:
        if len(verts) == 3:
            return [[(verts[0], verts[1], verts[2])]]
        if verts in memo:
            return memo[verts]
        out = []
        v0, v1 = verts[0], verts[1]
        for k in range(2, len(verts)):
            vk = verts[k]
            left = [[]] if k == 2 else solve(verts[1 : k + 1])
            right = [[]] if k == len(verts) - 1 else solve((v0,) + verts[k:])
            for l in left:
                for rt in right:
                    out.append([(v0, v1, vk)] + l + rt)
        memo[verts] = out
        return out

    return solve(tuple(range(r)))


def enum_1vert_chordless_reducers(r: int) -> List[Tuple[str, int, List[Tuple[int, int, int]]]]:
    """
    Generate simple, identification-free 1-interior-vertex triangulations of C_r:
      - Full wheel W_r (center attached to all r ring vertices)
      - Ear-peeled wheels: triangulate one or more ears off C_r, put center inside remaining k-gon (k >= 3).
      We enumerate all chordless + 1-ear + 2-ear 1-vertex triangulations (fast and exact).
    """
    res: List[Tuple[str, int, List[Tuple[int, int, int]]]] = []
    # Full wheel W_r
    res.append((f"W{r}", 1, [(r, i, (i + 1) % r) for i in range(r)]))
    if r >= 5:
        # 1-ear peeled wheels (each ear (i-1, i, i+1), center inside (r-1)-gon)
        for i in range(r):
            prev_v = (i - 1) % r
            next_v = (i + 1) % r
            rem = [j for j in range(r) if j != i]
            tris = [(prev_v, i, next_v)] + [(r, rem[k], rem[(k + 1) % len(rem)]) for k in range(len(rem))]
            res.append((f"W{r-1}+ear({i})", 1, tris))
    if r >= 6:
        # 2 non-overlapping ears peeled off C_r
        for i in range(r):
            for j in range(i + 2, r):
                if i == 0 and j == r - 1:
                    continue
                rem = [x for x in range(r) if x not in (i, j)]
                tris = [
                    ((i - 1) % r, i, (i + 1) % r),
                    ((j - 1) % r, j, (j + 1) % r),
                ] + [(r, rem[k], rem[(k + 1) % len(rem)]) for k in range(len(rem))]
                res.append((f"W{r-2}+2ear({i},{j})", 1, tris))
    if r >= 7:
        # 2-vertex interior edge splitting C_r into two fans sharing interior edge (r, r+1)
        # Split C_r at non-adjacent (i, j) with chordless interior edge (u, v) adjacent to i, j:
        # u attaches to i..j, v attaches to j..i, plus (u, v, i) and (u, v, j)
        for i in range(r):
            for j in range(i + 2, r):
                if i == 0 and j == r - 1:
                    continue
                if j - i < 2 or r - (j - i) < 2:
                    continue
                u, v = r, r + 1
                tris = [(u, v, i), (u, j, v)]
                for k in range(i, j):
                    tris.append((u, k, k + 1))
                for k in range(j, r):
                    tris.append((v, k, (k + 1) % r))
                for k in range(0, i):
                    tris.append((v, k, k + 1))
                res.append((f"2vert_split({i},{j})", 2, tris))
    return res


def enum_identified_1step_c_reducers(r: int) -> List[Tuple[str, Tuple[int, int], List[Tuple[int, int, int]]]]:
    """
    Identify a pair of ring vertices (a, b) at distance >= 2 (wait: in simple graphs without
    double edges, distance >= 2 if we collapse an interior path; distance == 2 pinches a 2-path
    into a single edge, distance >= 3 splits C_r into two cycles of lengths >= 3).
    For distance == 2 (pinch a and a+2): creates a leaf edge (a, a+1), leaving an (r-2)-gon
    which can be triangulated by Catalan or W_{r-2}!
    For distance >= 3: splits C_r into cycle1 (len L1 >= 3) and cycle2 (len L2 >= 3),
    each triangulated by a wheel or Catalan!
    We generate representative clean reducers (both 0-vert Catalan and 1-vert wheels on halves).
    """
    out = []
    # Distance-2 pinches (identify i and (i+2)%r, leaving (r-2)-gon on vertices != i+1, i+2)
    for i in range(r):
        j = (i + 2) % r
        # Pinching i and j merges i == j, with vertex (i+1)%r hanging off (i, i+1) with no triangle!
        # Wait: in a triangulation, pinching i and j removes the 2 triangles incident to i+1 only if
        # i+1 becomes degree 1? No! In C-reduction, identifying i and j (distance 2) turns (i, i+1, j)
        # into a digon/loop unless i+1 is ALSO deleted (degree-2 contraction) or we just test the
        # ring constraint c[i] == c[j] AND the remaining (r-2)-gon triangulated!
        # Even simpler: when c[i] == c[j], the remaining vertices R' = [x for x in range(r) if x not in ((i+1)%r, j)]
        # form a simple (r-2)-cycle (with i representing {i,j}), and the only extra constraint on i+1 is c[i+1] != c[i].
        rem = [x for x in range(r) if x not in ((i + 1) % r, j)]
        if len(rem) >= 3:
            # Put a 1-vertex wheel inside rem (only uses 1 interior vertex!)
            tris = [(r, rem[k], rem[(k + 1) % len(rem)]) for k in range(len(rem))]
            out.append((f"id2({i}={j})+W{len(rem)}", (i, j), tris))
            # Also Catalan triangulations of rem if len(rem) <= 6
            if len(rem) <= 6:
                for ci, ct in enumerate(enum_catalan_triangulations(len(rem))):
                    mapped = [(rem[a], rem[b], rem[c]) for a, b, c in ct]
                    out.append((f"id2({i}={j})+Cat{ci}", (i, j), mapped))
    # Distance >= 3 splits: identify i and j (3 <= j-i <= r-3)
    for i in range(r):
        for j in range(i + 3, r):
            if r - (j - i) < 3:
                continue
            cyc1 = [i] + list(range(i + 1, j))  # len j-i >= 3
            cyc2 = [i] + list(range(j + 1, r)) + list(range(0, i))  # len r-(j-i) >= 3
            # Wheel on cyc1 (if len >= 4) + Wheel on cyc2 (if len >= 4), or bare triangle if len == 3!
            t1 = [(cyc1[0], cyc1[1], cyc1[2])] if len(cyc1) == 3 else [(r, cyc1[k], cyc1[(k + 1) % len(cyc1)]) for k in range(len(cyc1))]
            v2 = r if len(cyc1) == 3 else r + 1
            t2 = [(cyc2[0], cyc2[1], cyc2[2])] if len(cyc2) == 3 else [(v2, cyc2[k], cyc2[(k + 1) % len(cyc2)]) for k in range(len(cyc2))]
            out.append((f"id({i}={j})+WW", (i, j), t1 + t2))
            # Also bare triangle + Catalan for small halves
            if len(cyc1) <= 5 and len(cyc2) <= 5:
                for c1 in enum_catalan_triangulations(len(cyc1))[:5]:
                    m1 = [(cyc1[a], cyc1[b], cyc1[c]) for a, b, c in c1]
                    for c2 in enum_catalan_triangulations(len(cyc2))[:5]:
                        m2 = [(cyc2[a], cyc2[b], cyc2[c]) for a, b, c in c2]
                        out.append((f"id({i}={j})+CC", (i, j), m1 + m2))
    return out


def compute_s0_with_id(
    r: int,
    id_pair: Tuple[int, int],
    tris: List[Tuple[int, int, int]],
    reps: List[Tuple[int, ...]],
) -> Tuple[int, int]:
    """Compute bitmask of reps with rep[a] == rep[b] that extend to `tris`."""
    a_id, b_id = id_pair
    max_v = max(max(t) for t in tris)
    n_int = max(0, max_v - r + 1)
    # Filter reps first where rep[a_id] == rep[b_id]
    # Note: we can reuse compute_s0_bitmask on just those indices!
    sub_indices = [idx for idx, rep in enumerate(reps) if rep[a_id] == rep[b_id]]
    sub_reps = [reps[idx] for idx in sub_indices]
    sub_mask, cnt = compute_s0_bitmask(r, n_int, tris, sub_reps)
    # Remap bit positions
    full_mask = 0
    m = sub_mask
    while m:
        lsb = m & -m
        bi = lsb.bit_length() - 1
        m ^= lsb
        full_mask |= (1 << sub_indices[bi])
    return full_mask, cnt


def test_config_static_e6(
    name: str,
    r: int,
    m: int,
    tris: List[Tuple[int, int, int]],
    reps_cache: Dict[int, List[Tuple[int, ...]]],
    cat_cache: Dict[int, List[Tuple[str, int, int]]],
    w1_cache: Dict[int, List[Tuple[str, int, int, int]]],
    id_cache: Dict[int, List[Tuple[str, int, int, int]]],
) -> Dict[str, object]:
    t0 = time.time()
    reps = reps_cache[r]
    s0_mask, s0_cnt = compute_s0_bitmask(r, m, tris, reps)

    # Also measure S_0 restricted to affine 4-plane Q1 = {2, 3, 4, 5} (4-colorable ring colorings)
    # Notice under S_4, any ring coloring using ONLY colors in some affine 4-plane (no Star triple, no K3 triple ->
    # specifically lives in one of the 3 affine 4-planes {2,3,4,5}, {1,3,4,6}, {1,2,5,6})
    q_planes = ({2, 3, 4, 5}, {1, 3, 4, 6}, {1, 2, 5, 6})
    in_plane_total = 0
    in_plane_ext = 0
    for idx, rep in enumerate(reps):
        srep = set(rep)
        if any(srep.issubset(qp) for qp in q_planes):
            in_plane_total += 1
            if (s0_mask >> idx) & 1:
                in_plane_ext += 1

    # Check 0-vertex pure Catalan reducers (0 < m always)
    pure_cat_hits = []
    best_cat_leaks = 10**9
    for cname, cmask, ccnt in cat_cache.get(r, []):
        leaks = bin(cmask & ~s0_mask).count("1")
        if leaks < best_cat_leaks:
            best_cat_leaks = leaks
        if leaks == 0 and ccnt > 0:
            pure_cat_hits.append((cname, ccnt))

    # Check 1-vertex & 2-vertex identification-free reducers (only those with n_int < m!)
    pure_int_hits = []
    best_int_leaks = 10**9
    best_int_name = None
    for wname, wnint, wmask, wcnt in w1_cache.get(r, []):
        if wnint >= m:
            continue
        leaks = bin(wmask & ~s0_mask).count("1")
        if leaks < best_int_leaks:
            best_int_leaks = leaks
            best_int_name = f"{wname} (valid={wcnt})"
        if leaks == 0 and wcnt > 0:
            pure_int_hits.append((wname, wnint, wcnt))

    # Check 1-step identified C-reducers (strictly smaller total vertex count!)
    id_hits = []
    best_id_leaks = 10**9
    best_id_name = None
    for iname, inint, imask, icnt in id_cache.get(r, []):
        # Vertex count of reducer = (r - 1) + inint < r + m  <=>  inint <= m
        if inint > m:
            continue
        leaks = bin(imask & ~s0_mask).count("1")
        if leaks < best_id_leaks:
            best_id_leaks = leaks
            best_id_name = f"{iname} (valid={icnt})"
        if leaks == 0 and icnt > 0:
            id_hits.append((iname, inint, icnt))

    dt = time.time() - t0
    print(
        f"[{name:18s}] r={r:2d} m={m} | S0={s0_cnt:5d}/{len(reps):5d} ({100*s0_cnt/len(reps):5.1f}%) "
        f"| Q4-plane={in_plane_ext:4d}/{in_plane_total:4d} ({100*in_plane_ext/max(1,in_plane_total):5.1f}%) "
        f"| 0vCat={len(pure_cat_hits):2d}(minL={best_cat_leaks if best_cat_leaks<10**9 else -1:4d}) "
        f"| PureInt={len(pure_int_hits):2d}(minL={best_int_leaks if best_int_leaks<10**9 else -1:4d}) "
        f"| IdC={len(id_hits):2d}(minL={best_id_leaks if best_id_leaks<10**9 else -1:4d}) [{dt:.2f}s]",
        flush=True,
    )
    return {
        "name": name,
        "r": r,
        "m": m,
        "s0_reps": s0_cnt,
        "total_reps": len(reps),
        "s0_pct": round(100.0 * s0_cnt / len(reps), 3),
        "q4_plane_ext": in_plane_ext,
        "q4_plane_total": in_plane_total,
        "q4_plane_pct": round(100.0 * in_plane_ext / max(1, in_plane_total), 3),
        "pure_catalan_hits": len(pure_cat_hits),
        "best_cat_leaks": None if best_cat_leaks == 10**9 else best_cat_leaks,
        "pure_interior_hits": len(pure_int_hits),
        "sample_pure_interior_hit": pure_int_hits[0] if pure_int_hits else None,
        "best_pure_int_leaks": None if best_int_leaks == 10**9 else best_int_leaks,
        "best_pure_int_name": best_int_name,
        "identified_c_hits": len(id_hits),
        "sample_id_hit": id_hits[0] if id_hits else None,
        "best_id_leaks": None if best_id_leaks == 10**9 else best_id_leaks,
        "best_id_name": best_id_name,
    }


def main():
    t_start = time.time()
    print("=== Probe 5: Choi-Kim Fano E_6 Static (0-Kempe) Reducibility on {5,6}, IPR C_5, & Flat T_6 ===", flush=True)

    # Precompute S_4-canonical proper ring reps for r = 5..9 (r=9 has ~70k reps; let's check sizes!)
    reps_cache: Dict[int, List[Tuple[int, ...]]] = {}
    for r in range(5, 9):
        reps = enum_s4_proper_ring_reps(r)
        reps_cache[r] = reps
        print(f"  r={r}: {len(reps)} S_4-canonical proper ring colorings", flush=True)

    # Precompute reducer caches for r = 5..8
    cat_cache: Dict[int, List[Tuple[str, int, int]]] = {}
    w1_cache: Dict[int, List[Tuple[str, int, int, int]]] = {}
    id_cache: Dict[int, List[Tuple[str, int, int, int]]] = {}

    for r in range(5, 9):
        reps = reps_cache[r]
        cats = enum_catalan_triangulations(r)
        cat_cache[r] = []
        for idx, ct in enumerate(cats):
            mask, cnt = compute_s0_bitmask(r, 0, ct, reps)
            cat_cache[r].append((f"Cat{r}_{idx}", mask, cnt))
        w1_cache[r] = []
        for wname, wnint, wtris in enum_1vert_chordless_reducers(r):
            mask, cnt = compute_s0_bitmask(r, wnint, wtris, reps)
            w1_cache[r].append((wname, wnint, mask, cnt))
        id_cache[r] = []
        for iname, idp, itris in enum_identified_1step_c_reducers(r):
            max_v = max(max(t) for t in itris)
            inint = max(0, max_v - r + 1)
            mask, cnt = compute_s0_with_id(r, idp, itris, reps)
            id_cache[r].append((iname, inint, mask, cnt))
        print(
            f"  r={r} caches built: {len(cat_cache[r])} 0v-Cat, {len(w1_cache[r])} pure-int, {len(id_cache[r])} id-C",
            flush=True,
        )

    configs: List[Tuple[str, Tuple[int, int, List[Tuple[int, int, int]]]]] = [
        # Single vertices
        ("deg5", build_wheel(5)),
        ("deg6", build_wheel(6)),
        ("deg7", build_wheel(7)),
        ("deg8", build_wheel(8)),
        # Adjacent pairs
        ("pair_5_5", build_two_adj_vertices(5, 5)),
        ("pair_5_6", build_two_adj_vertices(5, 6)),
        ("pair_5_7", build_two_adj_vertices(5, 7)),
        ("pair_6_6", build_two_adj_vertices(6, 6)),
        # Triangles of 3 interior vertices
        ("tri_5_5_5", build_triangle_3int(5, 5, 5)),
        ("tri_5_5_6", build_triangle_3int(5, 5, 6)),
        ("tri_5_6_6", build_triangle_3int(5, 6, 6)),
        ("tri_5_5_7", build_triangle_3int(5, 5, 7)),
        ("tri_6_6_6", build_triangle_3int(6, 6, 6)),
        # IPR C_5 = {5^1, 6^infty} subdisks with r <= 8
        ("IPR_C5_k1(5-6)", build_ipr_cone_patch(1)),
        ("IPR_C5_k2(5-6-6)", build_ipr_cone_patch(2)),
        # Flat hex grid T_6 subdisks with r <= 8
        ("T6_2hex", build_hex_grid_patch([(0, 0), (1, 0)])),
        ("T6_3tri", build_hex_grid_patch([(0, 0), (1, 0), (0, 1)])),
        ("T6_4diam", build_hex_grid_patch([(0, 0), (1, 0), (0, 1), (1, -1)])),
        ("T6_7hexball", build_hex_grid_patch([(0, 0), (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)])),
    ]
    # Check ring sizes of T6 patches before running
    results = []
    print("\n--- Testing r <= 8 configurations ---", flush=True)
    for name, (r, m, tris) in configs:
        if r > 8:
            print(f"  (skipping {name} for r<=8 pass: r={r}, m={m})", flush=True)
            continue
        results.append(test_config_static_e6(name, r, m, tris, reps_cache, cat_cache, w1_cache, id_cache))

    # Also test 4-vertex and 5-vertex high-curvature patches with r <= 8:
    # Diamond of 4 vertices: two triangles sharing edge (u1, u2), degrees (d0, d1, d2, d3)
    # Build 5-5-5-5 Birkhoff-4 (r=6), 5-5-5-6 (r=7), 5-5-6-6 (r=8), 5-6-5-6 (r=8)
    # Wait: let's build general 4-vertex diamond (a, b, c, d) where (b, c) is shared diagonal,
    # triangles (a, b, c) and (d, c, b)!
    def build_diamond_4int(da: int, db: int, dc: int, dd: int):
        # edges on ring: a has da-3, b has db-4, d has dd-3, c has dc-4
        ea, eb, ed, ec = da - 3, db - 4, dd - 3, dc - 4
        assert ea >= 1 and eb >= 1 and ed >= 1 and ec >= 1
        r_len = ea + eb + ed + ec
        va, vb, vc, vd = r_len, r_len + 1, r_len + 2, r_len + 3
        tris = [(va, vb, vc), (vd, vc, vb)]
        p0 = 0          # shared c-a
        p1 = ea         # shared a-b
        p2 = ea + eb    # shared b-d
        p3 = ea + eb + ed  # shared d-c
        for i in range(p0, p1):
            tris.append((va, i, i + 1))
        tris.append((va, p1, vb))
        for i in range(p1, p2):
            tris.append((vb, i, i + 1))
        tris.append((vb, p2, vd))
        for i in range(p2, p3):
            tris.append((vd, i, i + 1))
        tris.append((vd, p3, vc))
        for i in range(p3, r_len):
            tris.append((vc, i, (i + 1) % r_len))
        tris.append((vc, p0, va))
        return r_len, 4, tris

    print("\n--- Testing 4-vertex diamond patches (r <= 8) ---", flush=True)
    for name, degs in [
        ("diam_5_5_5_5", (5, 5, 5, 5)),
        ("diam_5_5_5_6", (5, 5, 5, 6)),
        ("diam_5_6_5_5", (5, 6, 5, 5)),
        ("diam_5_5_6_6", (5, 5, 6, 6)),
        ("diam_5_6_6_5", (5, 6, 6, 5)),
        ("diam_6_5_6_5", (6, 5, 6, 5)),
        ("diam_5_6_5_7", (5, 6, 5, 7)),
        ("diam_5_5_7_5", (5, 5, 7, 5)),
        ("diam_6_6_6_6", (6, 6, 6, 6)),
    ]:
        r, m, tris = build_diamond_4int(*degs)
        if r <= 8:
            results.append(test_config_static_e6(name, r, m, tris, reps_cache, cat_cache, w1_cache, id_cache))

    # Also test 5-vertex patches with r <= 8:
    # 5-5-5-5-5 star? Wait: [5; 5^5] has r=5, m=6; [5; 5^4 6] has r=6, m=6;
    # [5; 5^3 6^2] has r=7, m=6; [5; 5^2 6^3] has r=8, m=6!
    # Let's build ALL 1-balls [5; d0 d1 d2 d3 d4] with r = sum(d_i - 4) <= 8!
    def build_5hub_1ball(degs5: Tuple[int, int, int, int, int]):
        # center c (deg 5), neighbors h0..h4 with degrees degs5[i].
        # Around h_i: connects to c, h_{i-1}, h_{i+1} (3 interior nbrs) -> degs5[i] - 3 ring neighbors,
        # sharing 1 ring vertex with h_{i-1} and 1 with h_{i+1} -> degs5[i] - 4 ring edges per h_i!
        edges_per = [d - 4 for d in degs5]
        r_len = sum(edges_per)
        c_v = r_len
        hs = [r_len + 1 + i for i in range(5)]
        tris = []
        starts = []
        acc = 0
        for e in edges_per:
            starts.append(acc)
            acc += e
        for i in range(5):
            hi = hs[i]
            hnext = hs[(i + 1) % 5]
            tris.append((c_v, hi, hnext))
            s_i = starts[i]
            e_i = edges_per[i]
            for j in range(e_i):
                tris.append((hi, (s_i + j) % r_len, (s_i + j + 1) % r_len))
            tris.append((hi, (s_i + e_i) % r_len, hnext))
        return r_len, 6, tris

    print("\n--- Testing ALL [5; d0..d4] 1-balls with r <= 8 (including IPR-adjacent 5-balls!) ---", flush=True)
    for degs5 in [
        (5, 5, 5, 5, 5),
        (5, 5, 5, 5, 6),
        (5, 5, 5, 6, 6),
        (5, 5, 6, 5, 6),
        (5, 5, 5, 5, 7),
        (5, 5, 5, 6, 6),
        (5, 5, 6, 6, 6),
        (5, 6, 5, 6, 6),
        (5, 5, 5, 6, 7),
        (5, 5, 6, 5, 7),
        (5, 5, 5, 5, 8),
    ]:
        r, m, tris = build_5hub_1ball(degs5)
        name = "B5_" + "".join(str(d) for d in degs5)
        if r <= 8 and not any(x["name"] == name for x in results):
            results.append(test_config_static_e6(name, r, m, tris, reps_cache, cat_cache, w1_cache, id_cache))

    # Finally, check IPR C_5 full 1-ball [5; 6^5] (r=10, m=6) specifically:
    # Does ANY 1-vertex wheel W_10, 2-vertex split, or 3-vertex reducer work on [5; 6^5]?
    # We test against ALL S_4-canonical ring colorings of W_10 (wait: W_10 has center c_0 in S_6;
    # fix c_0 = 1 -> ring uses {2,3,4,5,6} with no adjacent pair x^y == 1! Wait: how many?
    # Let's check directly by DFS over W_10 ring colorings with center = 1!)
    print("\n--- Testing [5; 6^5] (r=10, m=6) directly against W_10 and 2-vertex splits ---", flush=True)
    r10, m10, tris10 = build_ipr_cone_patch(5)
    # Count how many W_10-valid ring colorings (with center=1, modulo Stab_{S_4}(1) of order 4) fail [5; 6^5]!
    # For center=1, valid adjacent ring pairs (a, b) in {2,3,4,5,6} have DET[1][a][b] == 1,
    # i.e. a != b and (a ^ b) != 1 (so forbids {2,3} and {4,5}; valid nbrs of 2 are {4,5,6}, of 6 are {2,3,4,5})!
    nbrs_w10 = {a: [b for b in S6 if b != 1 and DET[1][a][b] == 1] for a in S6 if a != 1}
    # Fast tester for [5; 6^5]: given ring[0..9], check if h0..h4 + c extend
    def extends_5_66666(ring10: List[int]) -> bool:
        # For each h_i (i=0..4), allowed colors from its 3 ring neighbors:
        # h_i connects to o_{2i-1}, o_{2i}, o_{2i+1}
        h_avail = [0] * 5
        for i in range(5):
            a = ring10[(2 * i - 1) % 10]
            b = ring10[2 * i]
            c = ring10[(2 * i + 1) % 10]
            av = 126
            av &= ~((1 << a) | (1 << b) | (1 << c) | (1 << (a ^ b)) | (1 << (b ^ c)))
            if av == 0:
                return False
            h_avail[i] = av
        # Backtrack h0..h4 (must be distinct adjacent) and center c_v
        # Each pair (h_i, h_{i+1}) also shares ring vertex o_{2i+1} -> DET[h_i][h_{i+1}][o_{2i+1}] == 1!
        for c_v in S6:
            # Filter h_avail by c_v (distinct from c_v)
            h_c = [av & ~(1 << c_v) for av in h_avail]
            if any(x == 0 for x in h_c):
                continue
            # Check existence of 5-cycle (h0..h4) where for each i,
            # DET[c_v][h_i][h_{i+1}] == 1 AND DET[o_{2i+1}][h_i][h_{i+1}] == 1
            # DP over h0 -> h1 -> h2 -> h3 -> h4 -> h0!
            # Only 6 states per step -> tiny!
            # Precompute transition bitmasks for each step i=0..4
            for h0 in S6:
                if not ((h_c[0] >> h0) & 1):
                    continue
                cur_mask = 1 << h0
                for i in range(4):
                    o_sh = ring10[2 * i + 1]
                    nxt_mask = 0
                    m_iter = cur_mask
                    while m_iter:
                        lb = m_iter & -m_iter
                        u = lb.bit_length() - 1
                        m_iter ^= lb
                        # valid v in h_c[i+1] with DET[c_v][u][v]==1 and DET[o_sh][u][v]==1
                        cand = h_c[i + 1] & ~((1 << u) | (1 << (c_v ^ u)) | (1 << (o_sh ^ u)))
                        nxt_mask |= cand
                    cur_mask = nxt_mask
                    if cur_mask == 0:
                        break
                if cur_mask:
                    o_sh4 = ring10[9]
                    # check if any h4 in cur_mask closes to h0
                    m_iter = cur_mask
                    while m_iter:
                        lb = m_iter & -m_iter
                        u = lb.bit_length() - 1
                        m_iter ^= lb
                        if DET[c_v][u][h0] and DET[o_sh4][u][h0]:
                            return True
        return False

    # Sample / exhaust W_10 with center=1, r0=2 (or r0=6, by Stab(1) symmetry):
    # Actually let's check first leak quickly and count total W_10 leaks for (center=1, r0=2) and (center=1, r0=6)
    w10_checked = 0
    w10_leaks = 0
    w10_first_leak = None
    # Note: for center=1, {2,3,4,5} is one orbit of size 4 under Stab(1), and {6} is orbit of size 1!
    for r0_start in (2, 6):
        ring = [r0_start] + [0] * 9
        def dfs_w10(pos: int):
            nonlocal w10_checked, w10_leaks, w10_first_leak
            if pos == 10:
                if ring[0] not in nbrs_w10[ring[9]]:
                    return
                w10_checked += 1
                if not extends_5_66666(ring):
                    w10_leaks += 1
                    if w10_first_leak is None:
                        w10_first_leak = list(ring)
                return
            for nxt in nbrs_w10[ring[pos - 1]]:
                ring[pos] = nxt
                dfs_w10(pos + 1)
        dfs_w10(1)
    print(f"  [5; 6^5] vs W_10 (center=1, r0 in {{2,6}}): checked={w10_checked}, leaks={w10_leaks}, first_leak={w10_first_leak}", flush=True)

    # Also test [5; 6^5] against a 2-vertex interior replacement (deg 6 + deg 6 sharing edge inside 10-ring:
    # u connected to 0..5, v connected to 5..9,0) AND against a 3-vertex interior triangle (u0,u1,u2)
    # Wait: test a 5-vertex reducer! E.g. contract center c and 1 neighbor? No, test 1-vertex W_8 with 2 ears,
    # or 2-vertex (u, v) splitting 10-ring into (0..5) and (5..9,0):
    def check_2vert_10(split_i: int, split_j: int, limit_leaks: int = 1):
        # u connects to split_i..split_j, v connects to split_j..split_i, plus (u,v,split_i), (u,split_j,v)
        # Fix u=1, sample v in {2,6} (wait: u, v adjacent -> fix u=1, v=2 OR u=1, v=6!)
        # Actually just enumerate all valid colorings of this 2-vert reducer with (u=1, v in {2, 6})!
        # Wait: split_i and split_j must satisfy DET[u][v][r[split_i]]==1 and DET[u][v][r[split_j]]==1.
        # That's super fast!
        checked = 0
        leaks = 0
        first_l = None
        for v_col in (2, 6):
            u_col = 1
            both_ok = [c for c in S6 if DET[u_col][v_col][c] == 1]
            u_nbrs = {a: [b for b in S6 if b != u_col and DET[u_col][a][b] == 1] for a in S6 if a != u_col}
            v_nbrs = {a: [b for b in S6 if b != v_col and DET[v_col][a][b] == 1] for a in S6 if a != v_col}
            # ring indices: split_i .. split_j around u; split_j .. split_i around v
            ring = [0] * 10
            u_path = list(range(split_i, split_j + 1))
            v_path = [k % 10 for k in range(split_j, split_i + 10 + 1)]
            # Generate valid u_path assignments, then valid v_path assignments
            for ci in both_ok:
                for cj in both_ok:
                    # DFS u_path from split_i to split_j
                    u_paths = []
                    cur = [ci]
                    def du(idx: int):
                        if idx == len(u_path) - 1:
                            if cj in u_nbrs[cur[-1]]:
                                u_paths.append(cur + [cj])
                            return
                        for x in u_nbrs[cur[-1]]:
                            cur.append(x)
                            du(idx + 1)
                            cur.pop()
                    du(1)
                    if not u_paths:
                        continue
                    v_paths = []
                    curv = [cj]
                    def dv(idx: int):
                        if idx == len(v_path) - 1:
                            if ci in v_nbrs[curv[-1]]:
                                v_paths.append(curv + [ci])
                            return
                        for x in v_nbrs[curv[-1]]:
                            curv.append(x)
                            dv(idx + 1)
                            curv.pop()
                    dv(1)
                    for up in u_paths:
                        for vp in v_paths:
                            for idx_p, pos_p in enumerate(u_path):
                                ring[pos_p] = up[idx_p]
                            for idx_p, pos_p in enumerate(v_path):
                                ring[pos_p] = vp[idx_p]
                            checked += 1
                            if not extends_5_66666(ring):
                                leaks += 1
                                if first_l is None:
                                    first_l = list(ring)
                                if leaks >= limit_leaks:
                                    return checked, leaks, first_l
        return checked, leaks, first_l

    ipr_2v_results = []
    for si, sj in [(0, 5), (1, 6), (0, 4), (1, 5), (0, 3), (1, 4)]:
        ch, lk, fl = check_2vert_10(si, sj, limit_leaks=1)
        ipr_2v_results.append({"split": [si, sj], "checked_before_stop": ch, "leaks_ge": lk, "first_leak": fl})
        print(f"  [5; 6^5] vs 2-vert split ({si},{sj}): leaks>={lk} (checked={ch}), first_leak={fl}", flush=True)

    # Also test 3-vertex interior triangle (u0, u1, u2) inside 10-ring (e.g., (3,3,4) edges = (6,6,7) degs -> only 3 interior vertices vs 6!)
    # Wait: if [5; 6^5] fails ALL small reducers, test the 4-colorable Q1-plane restriction too!
    summary = {
        "probe": "Probe 5: Choi-Kim Fano E_6 Static (0-Kempe) Reducibility Census",
        "elapsed_s": round(time.time() - t_start, 2),
        "r_le_8_results": results,
        "ipr_5_66666_vs_w10": {"checked": w10_checked, "leaks": w10_leaks, "first_leak": w10_first_leak},
        "ipr_5_66666_vs_2vert_splits": ipr_2v_results,
    }
    out_path = Path(__file__).parent / "probe5_e6_static_summary.json"
    out_path.write_text(json.dumps(summary, indent=2))
    print(f"\nSaved {out_path} in {summary['elapsed_s']}s.", flush=True)


if __name__ == "__main__":
    main()
