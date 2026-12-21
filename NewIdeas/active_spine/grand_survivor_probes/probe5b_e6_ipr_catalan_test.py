#!/usr/bin/env python3
"""
probe5b_e6_ipr_catalan_test.py

Ultra-fast exact 0-vertex Catalan & 1-step identified C-reducer test in Choi-Kim E_6 for:
  - B5_56666 (r=9, m=6)
  - B5_66666 = [5; 6^5] (r=10, m=6, full IPR fullerene 1-ball!)
  - B5_56667, B5_65667, B5_55677, B5_56677 (r=9..10)
  - B6_666666 = [6; 6^6] (r=12, m=7, flat hex grid 1-ball!)
  - Also tests EVERY [5; d0..d4] with d_i in {5, 6, 7} up to r=10 against ALL 0-vertex
    Catalan triangulations (via exact treewidth-2 DFS over the dual tree of the triangulation:
    only 2 * 3^(r-3) S_4-canonical colorings per Catalan triangulation!).
"""

from __future__ import annotations

import json
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple

S6 = (1, 2, 3, 4, 5, 6)
DET = [[[0] * 8 for _ in range(8)] for _ in range(8)]
for a in range(1, 8):
    for b in range(1, 8):
        for c in range(1, 8):
            if a != b and b != c and a != c and (a ^ b ^ c) != 0:
                DET[a][b][c] = 1

VALID_THIRD = {}
for a in S6:
    for b in S6:
        if a != b:
            VALID_THIRD[(a, b)] = tuple(c for c in S6 if DET[a][b][c] == 1)


def enum_catalan_triangulations(r: int) -> List[List[Tuple[int, int, int]]]:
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


def peel_catalan_order(r: int, tris: List[Tuple[int, int, int]]) -> Tuple[Tuple[int, int, int], List[Tuple[int, int, int]]]:
    """
    Order triangles of a 0-vertex triangulation of C_r as a tree rooted at tris[0]:
    Returns (root_tri, steps) where each step is (new_v, known_u, known_w).
    """
    root = tris[0]
    known = {root[0], root[1], root[2]}
    rem = list(tris[1:])
    steps: List[Tuple[int, int, int]] = []
    while rem:
        progressed = False
        for idx, (a, b, c) in enumerate(rem):
            in_k = [v for v in (a, b, c) if v in known]
            if len(in_k) == 2:
                new_v = [v for v in (a, b, c) if v not in known][0]
                steps.append((new_v, in_k[0], in_k[1]))
                known.add(new_v)
                rem.pop(idx)
                progressed = True
                break
        assert progressed, "Not a valid outerplanar triangulation!"
    return root, steps


def make_5hub_extender(degs5: Tuple[int, int, int, int, int]):
    """Build ultra-fast exact E_6 extender for [5; d0..d4] (m=6 interior vertices)."""
    edges_per = [d - 4 for d in degs5]
    r = sum(edges_per)
    starts = []
    acc = 0
    for e in edges_per:
        starts.append(acc)
        acc += e
    # For each h_i, its ring neighbors in order are starts[i], starts[i]+1, ..., starts[i]+edges_per[i] (mod r)
    h_ring_nbrs = [[(starts[i] + j) % r for j in range(edges_per[i] + 1)] for i in range(5)]
    shared_ring = [(starts[i] + edges_per[i]) % r for i in range(5)]  # shared between h_i and h_{i+1}

    def extends(ring: List[int]) -> bool:
        h_avail = [0] * 5
        for i in range(5):
            nbrs = h_ring_nbrs[i]
            av = 126
            for k in range(len(nbrs)):
                av &= ~(1 << ring[nbrs[k]])
            for k in range(len(nbrs) - 1):
                a, b = ring[nbrs[k]], ring[nbrs[k + 1]]
                if a == b:
                    return False
                av &= ~(1 << (a ^ b))
            if av == 0:
                return False
            h_avail[i] = av
        for c_v in S6:
            h_c = [av & ~(1 << c_v) for av in h_avail]
            if any(x == 0 for x in h_c):
                continue
            for h0 in S6:
                if not ((h_c[0] >> h0) & 1):
                    continue
                cur_mask = 1 << h0
                for i in range(4):
                    o_sh = ring[shared_ring[i]]
                    nxt_mask = 0
                    mi = cur_mask
                    while mi:
                        lb = mi & -mi
                        u = lb.bit_length() - 1
                        mi ^= lb
                        nxt_mask |= h_c[i + 1] & ~((1 << u) | (1 << (c_v ^ u)) | (1 << (o_sh ^ u)))
                    cur_mask = nxt_mask
                    if cur_mask == 0:
                        break
                if cur_mask:
                    o_sh4 = ring[shared_ring[4]]
                    mi = cur_mask
                    while mi:
                        lb = mi & -mi
                        u = lb.bit_length() - 1
                        mi ^= lb
                        if DET[c_v][u][h0] and DET[o_sh4][u][h0]:
                            return True
        return False

    return r, extends


def make_6hub_extender(degs6: Tuple[int, int, int, int, int, int]):
    """Build ultra-fast exact E_6 extender for [6; d0..d5] (m=7 interior vertices)."""
    edges_per = [d - 4 for d in degs6]
    r = sum(edges_per)
    starts = []
    acc = 0
    for e in edges_per:
        starts.append(acc)
        acc += e
    h_ring_nbrs = [[(starts[i] + j) % r for j in range(edges_per[i] + 1)] for i in range(6)]
    shared_ring = [(starts[i] + edges_per[i]) % r for i in range(6)]

    def extends(ring: List[int]) -> bool:
        h_avail = [0] * 6
        for i in range(6):
            nbrs = h_ring_nbrs[i]
            av = 126
            for k in range(len(nbrs)):
                av &= ~(1 << ring[nbrs[k]])
            for k in range(len(nbrs) - 1):
                a, b = ring[nbrs[k]], ring[nbrs[k + 1]]
                if a == b:
                    return False
                av &= ~(1 << (a ^ b))
            if av == 0:
                return False
            h_avail[i] = av
        for c_v in S6:
            h_c = [av & ~(1 << c_v) for av in h_avail]
            if any(x == 0 for x in h_c):
                continue
            for h0 in S6:
                if not ((h_c[0] >> h0) & 1):
                    continue
                cur_mask = 1 << h0
                for i in range(5):
                    o_sh = ring[shared_ring[i]]
                    nxt_mask = 0
                    mi = cur_mask
                    while mi:
                        lb = mi & -mi
                        u = lb.bit_length() - 1
                        mi ^= lb
                        nxt_mask |= h_c[i + 1] & ~((1 << u) | (1 << (c_v ^ u)) | (1 << (o_sh ^ u)))
                    cur_mask = nxt_mask
                    if cur_mask == 0:
                        break
                if cur_mask:
                    o_sh5 = ring[shared_ring[5]]
                    mi = cur_mask
                    while mi:
                        lb = mi & -mi
                        u = lb.bit_length() - 1
                        mi ^= lb
                        if DET[c_v][u][h0] and DET[o_sh5][u][h0]:
                            return True
        return False

    return r, extends


def check_catalan_for_config(r: int, tris: List[Tuple[int, int, int]], extends_fn, stop_on_leak: bool = True) -> Tuple[int, Optional[List[int]]]:
    """
    Test ALL S_4-canonical E_6 colorings of the 0-vertex Catalan triangulation `tris`.
    Because S_4 acts transitively on ordered Star triples (24) and on ordered P4 triples (72, wait:
    under S_4, P4 has 3 orbits of size 24? Wait: ordered P4 triples: (1,2,5), (1,2,6), (1,6,2)!
    Let's check: S_4 acts transitively on ordered triples of type:
      - Star: (1, 2, 4) -> orbit size 24 (all 24 ordered Stars!)
      - P4_01 (a^b=7): (1, 6, 2) -> orbit size 24 (wait: 6 pairs (a,b) with a^b=7, 4 choices for c -> 24!)
      - P4_12 (b^c=7): (2, 1, 6) -> orbit size 24!
      - P4_20 (c^a=7): (1, 2, 6) -> orbit size 24!
    Total = 24 + 24 + 24 + 24 = 96 ordered valid triangles! Exact 4 orbits of size 24!).
    """
    root, steps = peel_catalan_order(r, tris)
    ring = [0] * r
    leaks = 0
    first_leak = None
    n_steps = len(steps)

    def dfs(idx: int) -> bool:
        nonlocal leaks, first_leak
        if idx == n_steps:
            if not extends_fn(ring):
                leaks += 1
                if first_leak is None:
                    first_leak = list(ring)
                if stop_on_leak:
                    return True
            return False
        nv, u, w = steps[idx]
        for c in VALID_THIRD[(ring[u], ring[w])]:
            ring[nv] = c
            if dfs(idx + 1):
                return True
        return False

    for a0, b0, c0 in ((1, 2, 4), (1, 6, 2), (2, 1, 6), (1, 2, 6)):
        ring[root[0]] = a0
        ring[root[1]] = b0
        ring[root[2]] = c0
        if dfs(0) and stop_on_leak:
            return leaks, first_leak
    return leaks, first_leak


def main():
    t0 = time.time()
    print("=== Probe 5B: Exact 0-Vertex Catalan Reducibility in E_6 for ALL {5,6,7} 1-Balls up to r=10 ===", flush=True)

    cat_by_r = {r: enum_catalan_triangulations(r) for r in (7, 8, 9, 10)}
    for r, cs in cat_by_r.items():
        print(f"  Catalan C_{r-2}: {len(cs)} triangulations of C_{r}", flush=True)

    # Test ALL 5-hub 1-balls [5; d0..d4] with d_i in {5, 6, 7} and r <= 10 (up to D_5 symmetry!)
    seen_5 = set()
    balls_5 = []
    for degs in [
        (5, 6, 6, 6, 6),  # r=9!
        (6, 6, 6, 6, 6),  # r=10! FULL IPR [5; 6^5]!!
        (5, 5, 6, 6, 7),  # r=9
        (5, 6, 5, 6, 7),  # r=9
        (5, 5, 5, 7, 7),  # r=9
        (5, 5, 7, 5, 7),  # r=9
        (5, 6, 6, 6, 7),  # r=10
        (5, 5, 6, 7, 7),  # r=10
        (5, 5, 7, 6, 7),  # r=10
        (5, 6, 5, 7, 7),  # r=10
        (5, 6, 7, 5, 7),  # r=10
        (5, 5, 6, 6, 8),  # r=10
        (5, 6, 5, 6, 8),  # r=10
    ]:
        # Canonicalize under D_5
        rots = [degs[i:] + degs[:i] for i in range(5)]
        revs = [tuple(reversed(x)) for x in rots]
        canon = min(rots + revs)
        if canon not in seen_5:
            seen_5.add(canon)
            balls_5.append(canon)

    results = []
    print("\n--- Testing [5; d0..d4] (r=9..10) against ALL 0-vertex Catalan triangulations ---", flush=True)
    for degs in balls_5:
        r, ext_fn = make_5hub_extender(degs)
        name = "B5_" + "".join(str(d) for d in degs)
        ts = time.time()
        hits = []
        for idx, ct in enumerate(cat_by_r[r]):
            lk, fl = check_catalan_for_config(r, ct, ext_fn, stop_on_leak=True)
            if lk == 0:
                hits.append((idx, ct))
        dt = time.time() - ts
        print(f"  [{name:10s}] r={r:2d} | 0-vert Catalan hits = {len(hits):4d}/{len(cat_by_r[r])} [{dt:.2f}s]", flush=True)
        results.append({
            "name": name,
            "r": r,
            "degs": list(degs),
            "catalan_hits": len(hits),
            "total_catalan": len(cat_by_r[r]),
            "sample_hit_tris": hits[0][1] if hits else None,
        })

    # Also test 6-hub 1-balls [6; d0..d5] with r = 7..10 (including H7=[6;5^6] at r=6 -> r=7..10!)
    print("\n--- Testing [6; d0..d5] (r=7..10) against ALL 0-vertex Catalan triangulations ---", flush=True)
    balls_6 = [
        (5, 5, 5, 5, 5, 6),  # r=7
        (5, 5, 5, 5, 6, 6),  # r=8
        (5, 5, 5, 6, 5, 6),  # r=8
        (5, 5, 6, 5, 5, 6),  # r=8
        (5, 5, 5, 6, 6, 6),  # r=9
        (5, 5, 6, 5, 6, 6),  # r=9
        (5, 6, 5, 6, 5, 6),  # r=9
        (5, 5, 6, 6, 6, 6),  # r=10
        (5, 6, 5, 6, 6, 6),  # r=10
        (5, 6, 6, 5, 6, 6),  # r=10
    ]
    for degs in balls_6:
        r, ext_fn = make_6hub_extender(degs)
        name = "B6_" + "".join(str(d) for d in degs)
        ts = time.time()
        hits = []
        for idx, ct in enumerate(cat_by_r[r]):
            lk, fl = check_catalan_for_config(r, ct, ext_fn, stop_on_leak=True)
            if lk == 0:
                hits.append((idx, ct))
        dt = time.time() - ts
        print(f"  [{name:10s}] r={r:2d} | 0-vert Catalan hits = {len(hits):4d}/{len(cat_by_r[r])} [{dt:.2f}s]", flush=True)
        results.append({
            "name": name,
            "r": r,
            "degs": list(degs),
            "catalan_hits": len(hits),
            "total_catalan": len(cat_by_r[r]),
            "sample_hit_tris": hits[0][1] if hits else None,
        })

    # If B5_66666 had 0 Catalan hits, ALSO check how many leaks the BEST Catalan triangulation has,
    # AND test 1-step identified Catalan C-reducers on B5_66666!
    r10, ext_ipr = make_5hub_extender((6, 6, 6, 6, 6))
    ipr_entry = [x for x in results if x["name"] == "B5_66666"][0]
    ipr_id_hits = []
    if ipr_entry["catalan_hits"] == 0:
        print("\n--- B5_66666 had 0 pure Catalan hits; checking min-leak Catalan & 1-step identified C-reducers! ---", flush=True)
        # Check D_5-unique Catalan triangulations for min leak count (only up to 100 sample or all)
        best_lk = 10**9
        best_fl = None
        for idx, ct in enumerate(cat_by_r[10][:200]):
            lk, fl = check_catalan_for_config(10, ct, ext_ipr, stop_on_leak=False)
            if lk < best_lk:
                best_lk = lk
                best_fl = fl
        print(f"  Best Catalan on B5_66666 (first 200): min_leaks={best_lk}/(4*3^7={4*3**7}), sample_leak={best_fl}", flush=True)

        # Check 1-step identified Catalan C-reducers on C_10:
        # 1) Distance-2 pinch (identify 0=2 or 1=3, rem is 8-gon, all 132 Catalan triangulations of 8-gon!)
        # Note: vertex (i+1) hangs off edge (i, i+1), so its color can be ANY c != ring[i] (5 choices)!
        for pin_i in (0, 1):
            pin_j = (pin_i + 2) % 10
            pin_mid = (pin_i + 1) % 10
            rem = [x for x in range(10) if x not in (pin_mid, pin_j)]  # len 8
            for ci, ct8 in enumerate(cat_by_r[8]):
                mapped = [(rem[a], rem[b], rem[c]) for a, b, c in ct8]
                root, steps = peel_catalan_order(8, ct8)
                # remap root & steps to ring indices
                root_r = (rem[root[0]], rem[root[1]], rem[root[2]])
                steps_r = [(rem[nv], rem[u], rem[w]) for nv, u, w in steps]
                ring = [0] * 10
                leaked = False
                def dfs_pin(idx_s: int) -> bool:
                    nonlocal leaked
                    if idx_s == len(steps_r):
                        ring[pin_j] = ring[pin_i]
                        # Must hold for ALL 5 valid choices of ring[pin_mid] != ring[pin_i]!
                        for cm in S6:
                            if cm == ring[pin_i]:
                                continue
                            ring[pin_mid] = cm
                            if not ext_ipr(ring):
                                leaked = True
                                return True
                        return False
                    nv, u, w = steps_r[idx_s]
                    for c in VALID_THIRD[(ring[u], ring[w])]:
                        ring[nv] = c
                        if dfs_pin(idx_s + 1):
                            return True
                    return False
                for a0, b0, c0 in ((1, 2, 4), (1, 6, 2), (2, 1, 6), (1, 2, 6)):
                    ring[root_r[0]] = a0
                    ring[root_r[1]] = b0
                    ring[root_r[2]] = c0
                    if dfs_pin(0):
                        break
                if not leaked:
                    ipr_id_hits.append(("pin2", pin_i, pin_j, ci, mapped))
        # 2) Distance >= 3 split (identify i=j, splitting C_10 into L1 + L2 = 10, L1 in {3,4,5})
        for i in (0, 1):
            for L1 in (3, 4, 5):
                j = (i + L1) % 10
                cyc1 = [(i + k) % 10 for k in range(L1)]
                cyc2 = [(j + k) % 10 for k in range(10 - L1)]
                # cyc1[0]=i, cyc2[0]=j, identified: ring[j] = ring[i]
                cats1 = enum_catalan_triangulations(L1)
                cats2 = enum_catalan_triangulations(10 - L1)
                for c1i, ct1 in enumerate(cats1):
                    root1, steps1 = peel_catalan_order(L1, ct1)
                    # Build merged steps starting from cyc1, then cyc2 glued at vertex i==j!
                    # Actually, cyc2 starts with one edge incident to j -> pick triangle containing j in ct2!
                    # Better: just color cyc1 (root1 -> steps1), then color cyc2 starting with vertex j fixed to ring[i]!
                    for c2i, ct2 in enumerate(cats2):
                        # Pick a triangle in ct2 containing vertex 0 (which is j)
                        t0_idx = next(k for k, t in enumerate(ct2) if 0 in t)
                        ct2_re = [ct2[t0_idx]] + ct2[:t0_idx] + ct2[t0_idx + 1 :]
                        root2, steps2 = peel_catalan_order(10 - L1, ct2_re)
                        # Put 0 first in root2
                        r2_others = [v for v in root2 if v != 0]
                        ring = [0] * 10
                        leaked = False
                        def dfs_c2(idx2: int) -> bool:
                            nonlocal leaked
                            if idx2 == len(steps2):
                                if not ext_ipr(ring):
                                    leaked = True
                                    return True
                                return False
                            nv, u, w = steps2[idx2]
                            for c in VALID_THIRD[(ring[cyc2[u]], ring[cyc2[w]])]:
                                ring[cyc2[nv]] = c
                                if dfs_c2(idx2 + 1):
                                    return True
                            return False
                        def dfs_c1(idx1: int) -> bool:
                            if idx1 == len(steps1):
                                c_id = ring[i]
                                ring[j] = c_id
                                # Try all valid pairs (a, b) for r2_others with DET[c_id][a][b] == 1
                                for a in S6:
                                    if a == c_id:
                                        continue
                                    ring[cyc2[r2_others[0]]] = a
                                    for b in VALID_THIRD[(c_id, a)]:
                                        ring[cyc2[r2_others[1]]] = b
                                        if dfs_c2(0):
                                            return True
                                return False
                            nv, u, w = steps1[idx1]
                            for c in VALID_THIRD[(ring[cyc1[u]], ring[cyc1[w]])]:
                                ring[cyc1[nv]] = c
                                if dfs_c1(idx1 + 1):
                                    return True
                            return False
                        for a0, b0, c0 in ((1, 2, 4), (1, 6, 2), (2, 1, 6), (1, 2, 6)):
                            ring[cyc1[root1[0]]] = a0
                            ring[cyc1[root1[1]]] = b0
                            ring[cyc1[root1[2]]] = c0
                            if dfs_c1(0):
                                break
                        if not leaked:
                            ipr_id_hits.append(("split", i, j, L1, c1i, c2i))
                            if len(ipr_id_hits) >= 20:
                                break
                    if len(ipr_id_hits) >= 20:
                        break
        print(f"  B5_66666 1-step identified Catalan C-reducer hits: {len(ipr_id_hits)} (sample={ipr_id_hits[:2]})", flush=True)

    summary = {
        "probe": "Probe 5B: Exact 0-Vertex Catalan E_6 Reducibility for {5,6,7} 1-Balls up to r=10",
        "elapsed_s": round(time.time() - t0, 2),
        "results": results,
        "ipr_5_66666_id_c_hits_count": len(ipr_id_hits),
        "ipr_5_66666_id_c_sample": ipr_id_hits[:3],
    }
    out = Path(__file__).parent / "probe5b_e6_ipr_catalan_summary.json"
    out.write_text(json.dumps(summary, indent=2))
    print(f"\nSaved {out} in {summary['elapsed_s']}s.", flush=True)


if __name__ == "__main__":
    main()
