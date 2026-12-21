#!/usr/bin/env python3
"""
Probe 2B (Dynamic Follow-Up to Probe 2 — Choi-Kim Fano E_6):
  1. Inspect the minimal V=7 no-K3 disk and test face-nesting compositions (e.g., nesting K_4
     inside V=7, and exhaustively enumerating ALL V=10 simple spherical triangulations -> ~3,700
     planar 3-disks!) to test whether ANY simple planar 3-disk realizes signature
     ['P4_01', 'P4_12', 'P4_20'] (forbidding BOTH K3 and Star!).
  2. Test FULL 9-involution V_4-Kempe-chain reducibility in E_6 on:
       - deg 5 (W_5, r=5)
       - Birkhoff diamond 5-5 (r=6)
       - Triangle 5-5-5 (r=6)
     using exact planar Kempe fixed-point closure over ALL 9 valid S_6 Kempe involutions
     (the 3 Klein-four involutions on each of the 3 affine 4-planes {2,3,4,5}, {1,2,5,6}, {1,3,4,6})!
     Wait: how does Kempe closure work for a 4-color moved set M (complement F = S_6 \ M of size 2)?
     On a ring coloring phi: R -> S_6, the exterior planar graph G_ext partitions the ring vertices
     that have colors in M into a non-crossing planar partition P_M (compatible with the 2-color F-vertices
     blocking paths between M-vertices!). Any non-crossing partition of the M-ring-vertices (separated by
     the F-ring-vertices via Jordan curves!) is realizable by some planar exterior, and swapping one
     block of P_M by tau in V_4(M) transforms phi -> phi' (as long as the swapped block is NOT linked
     across an F-chord)!
     Actually, even simpler and 100% EXACT:
     Fix an affine 4-plane M (say {2,3,4,5}, with fixed antipodal barrier F = {1,6}).
     Around the ring R, any non-crossing partition of the F-ring-vertices induces a dual non-crossing
     partition of the M-ring-vertices (actually, in a planar triangulation, the M-vertices and F-vertices
     form complementary Kempe regions! Because there are NO edges between two distinct M-components,
     every separator between two M-components consists of F-vertices — so the M-components form a
     NON-CROSSING partition of the M-ring-vertices!).
     Wait: if you flip a block B of the M-component partition by ANY of the 3 V_4 involutions tau_1, tau_2, tau_3
     of M, you get a new valid ring coloring phi' (provided no two adjacent ring vertices belong to
     DIFFERENT M-components — which is automatic since adjacent M-ring-vertices are in the SAME M-component!).
     Let's run the EXACT Kempe closure (both D-reducibility and C-reducibility!) for E_6 on r=5 and r=6!
"""
from __future__ import annotations

import itertools
import json
import time
from collections import Counter
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

import probe2_choi_kim_e6_disks as p2

S6 = p2.S6
Z0 = p2.Z0

# The 3 affine 4-planes and their 3 Klein-four involutions each (9 total!)
AFFINE_PLANES: List[Tuple[Tuple[int, ...], List[Dict[int, int]]]] = [
    (
        (2, 3, 4, 5),
        [
            {2: 3, 3: 2, 4: 5, 5: 4, 1: 1, 6: 6},
            {2: 4, 4: 2, 3: 5, 5: 3, 1: 1, 6: 6},
            {2: 5, 5: 2, 3: 4, 4: 3, 1: 1, 6: 6},
        ],
    ),
    (
        (1, 2, 5, 6),
        [
            {1: 2, 2: 1, 5: 6, 6: 5, 3: 3, 4: 4},
            {1: 5, 5: 1, 2: 6, 6: 2, 3: 3, 4: 4},
            {1: 6, 6: 1, 2: 5, 5: 2, 3: 3, 4: 4},
        ],
    ),
    (
        (1, 3, 4, 6),
        [
            {1: 3, 3: 1, 4: 6, 6: 4, 2: 2, 5: 5},
            {1: 4, 4: 1, 3: 6, 6: 3, 2: 2, 5: 5},
            {1: 6, 6: 1, 3: 4, 4: 3, 2: 2, 5: 5},
        ],
    ),
]


def noncrossing_partitions_of_positions(pos: List[int], ring_len: int) -> List[List[List[int]]]:
    """
    Generate ALL non-crossing partitions of a cyclic subset `pos` of positions on C_{ring_len}
    subject to the constraint that consecutive ring positions (mod ring_len) in `pos` MUST lie
    in the SAME block (since ring edges connect consecutive positions!).
    """
    if not pos:
        return [[]]
    # First merge runs of consecutive ring positions into mandatory clusters
    pos_set = set(pos)
    visited = set()
    clusters: List[List[int]] = []
    # Find cyclic runs
    for i in pos:
        if i in visited:
            continue
        # Walk backwards to start of run (unless all positions are in pos)
        if len(pos) == ring_len:
            clusters = [list(range(ring_len))]
            break
        cur = i
        while (cur - 1) % ring_len in pos_set:
            cur = (cur - 1) % ring_len
        run = []
        while cur in pos_set and cur not in visited:
            visited.add(cur)
            run.append(cur)
            cur = (cur + 1) % ring_len
        clusters.append(run)
    # Sort clusters by their first element (cyclic order!)
    clusters.sort(key=lambda c: c[0])
    k = len(clusters)
    if k == 1:
        return [[clusters[0]]]

    # Generate all non-crossing partitions of {0, ..., k-1}
    def gen_nc(elems: List[int]) -> List[List[List[int]]]:
        if not elems:
            return [[]]
        first = elems[0]
        m = len(elems)
        res: List[List[List[int]]] = []
        # Choose subset of elems containing `first` as its block
        # Indices in elems that join `first`: any subset S of {1..m-1}, splitting remaining into gaps!
        for r_sz in range(m):
            for idxs in itertools.combinations(range(1, m), r_sz):
                block_pos = (0,) + idxs
                block = [elems[p] for p in block_pos]
                # Gaps between consecutive elements of block_pos
                gap_lists: List[List[List[List[int]]]] = []
                for g_i in range(len(block_pos)):
                    lo = block_pos[g_i] + 1
                    hi = block_pos[g_i + 1] if g_i + 1 < len(block_pos) else m
                    if lo < hi:
                        gap_lists.append(gen_nc(elems[lo:hi]))
                if not gap_lists:
                    res.append([block])
                else:
                    for prod in itertools.product(*gap_lists):
                        part = [block]
                        for sub in prod:
                            part.extend(sub)
                        res.append(part)
        return res

    nc_idx_parts = gen_nc(list(range(k)))
    out = []
    for part in nc_idx_parts:
        out.append([[p for ci in blk for p in clusters[ci]] for blk in part])
    return out


def e6_kempe_closure_test(
    name: str,
    r: int,
    int_n: int,
    faces: List[Tuple[int, int, int]],
    c_identifications: List[Tuple[str, List[Tuple[int, int]], List[Tuple[int, int, int]]]] | None = None,
) -> Dict[str, object]:
    """
    Exact E_6 Kempe-closure D-reducibility (and optional C-reducibility) test on ring size r (r <= 6).
    Vertices 0..r-1 are the boundary ring C_r in cyclic order; vertices r..r+int_n-1 are interior.
    """
    # 1. Enumerate all valid proper ring colorings phi: C_r -> S_6 (modulo S_4? No, full or canonical!)
    # For r=5: 6 * 5^4 ~ 3120; for r=6: 15,630 (tiny! Modulo S_4 = 130 / 652 orbits, super fast!)
    # Even full 15,630 takes < 1 second if we use canonical S_4 representatives or full set!
    # Let's use FULL ring colorings for r=5 (3,120) and r=6 (15,630) so zero symmetry bugs are possible!
    ring_cols: List[Tuple[int, ...]] = []
    for col in itertools.product(S6, repeat=r):
        if all(col[i] != col[(i + 1) % r] for i in range(r)):
            ring_cols.append(col)
    col_to_id = {c: i for i, c in enumerate(ring_cols)}
    N_ring = len(ring_cols)

    # 2. Compute S_0 (directly extendable ring colorings into the interior config)
    adj_mask = [0] * (r + int_n)
    tc: List[List[Tuple[int, int]]] = [[] for _ in range(r + int_n)]
    for a, b, c in faces:
        adj_mask[a] |= (1 << b) | (1 << c)
        adj_mask[b] |= (1 << a) | (1 << c)
        adj_mask[c] |= (1 << a) | (1 << b)
        mx = max(a, b, c)
        o = [x for x in (a, b, c) if x != mx]
        tc[mx].append((o[0], o[1]))

    # Check if any face lies entirely inside ring (none for standard config)
    good = [False] * N_ring
    vals = [0] * (r + int_n)
    for cid, rc in enumerate(ring_cols):
        for i in range(r):
            vals[i] = rc[i]
        # Verify any face within 0..r-1
        ok_r = True
        for m in range(r):
            for x, y in tc[m]:
                if (vals[m] ^ vals[x] ^ vals[y]) == 0:
                    ok_r = False
                    break
            if not ok_r:
                break
        if not ok_r:
            continue
        found = [False]

        def dfs(idx: int) -> None:
            if found[0]:
                return
            if idx == r + int_n:
                found[0] = True
                return
            am = adj_mask[idx]
            for col in S6:
                ok = True
                for x, y in tc[idx]:
                    vx, vy = vals[x], vals[y]
                    if col == vx or col == vy or (col ^ vx ^ vy) == 0:
                        ok = False
                        break
                if not ok:
                    continue
                m_bits = am & ((1 << idx) - 1)
                while m_bits:
                    lsb = m_bits & -m_bits
                    u = lsb.bit_length() - 1
                    if vals[u] == col:
                        ok = False
                        break
                    m_bits ^= lsb
                if not ok:
                    continue
                vals[idx] = col
                dfs(idx + 1)
                if found[0]:
                    return

        dfs(r)
        good[cid] = found[0]

    s0_count = sum(good)

    # 3. Precompute Kempe partition choices for each ring coloring under each of the 3 affine 4-planes!
    # A bad coloring `c` becomes GOOD in a Kempe step iff there exists an affine 4-plane M in AFFINE_PLANES
    # such that for EVERY valid non-crossing partition P of the M-positions of `c` (respecting ring edges),
    # THERE EXISTS a non-empty choice of V_4 involutions (one tau_b in {id, tau1, tau2, tau3} per block b in P)
    # landing on a GOOD coloring!
    # (Wait: in fact, since we can apply a single block flip or independent V_4 flips on each M-component
    #  of the planar exterior, each M-component can independently take ANY of the 4 elements of V_4(M)!)
    # Check: is every M-component guaranteed not to share a triangle boundary issue with another M-component?
    # YES! Because distinct M-components have NO edge between them; any triangle touches at most ONE M-component
    # (if it touched two M-components, those two vertices are adjacent in the triangle -> SAME M-component!).
    # Therefore EVERY M-component can independently apply ANY element of V_4(M) = {id, tau1, tau2, tau3}!
    # Cache noncrossing partitions by bitmask of M-positions (at most 2^r <= 64 bitmasks!)
    nc_cache: Dict[int, List[List[List[int]]]] = {}
    for mask in range(1 << r):
        pos = [i for i in range(r) if (mask >> i) & 1]
        nc_cache[mask] = noncrossing_partitions_of_positions(pos, r)

    # Precompute for each coloring cid and each plane p_idx: list of partitions, each partition = list of target cids!
    # Actually do it lazily on currently-bad colorings for speed!
    good_set = set(i for i, g in enumerate(good) if g)
    bad_set = set(range(N_ring)) - good_set
    rounds = 0
    while bad_set:
        newly_good = set()
        for cid in bad_set:
            rc = ring_cols[cid]
            resolved = False
            for plane_vals, invols in AFFINE_PLANES:
                pset = set(plane_vals)
                mask = 0
                for i in range(r):
                    if rc[i] in pset:
                        mask |= (1 << i)
                parts = nc_cache[mask]
                if not parts or parts == [[]]:
                    continue
                # Check if for EVERY partition P in parts, SOME independent V_4 assignment hits good_set!
                all_parts_ok = True
                for part in parts:
                    # Each block can get {id, tau1, tau2, tau3}
                    # Note: if len(part) == 1, global V_4 action is an automorphism of S_6 -> preserves good_set!
                    # Wait: global V_4 fixes S_0 AND Kempe-closed sets, so only len(part) >= 2 can resolve!
                    if len(part) <= 1:
                        all_parts_ok = False
                        break
                    part_ok = False
                    # Fix block 0 to identity (by global V_4 symmetry!) and vary blocks 1..k-1 over 4 choices
                    # Wait: check global V_4 symmetry: applying same tau to all blocks permutes good_set!
                    # Actually check ALL 4^(k-1) choices with block 0 = id (and verify full if needed; k<=3 so 4^2=16!)
                    k = len(part)
                    ops = [None] + invols  # None = identity
                    for choice in itertools.product(range(4), repeat=k - 1):
                        if all(ch == 0 for ch in choice):
                            continue
                        nc_list = list(rc)
                        for b_i, ch in enumerate(choice, start=1):
                            if ch == 0:
                                continue
                            mp = ops[ch]
                            for p_idx in part[b_i]:
                                nc_list[p_idx] = mp[nc_list[p_idx]]
                        tid = col_to_id[tuple(nc_list)]
                        if tid in good_set:
                            part_ok = True
                            break
                    if not part_ok:
                        all_parts_ok = False
                        break
                if all_parts_ok:
                    resolved = True
                    break
            if resolved:
                newly_good.add(cid)
        if not newly_good:
            break
        good_set |= newly_good
        bad_set -= newly_good
        rounds += 1

    # Also test C-reducibility if c_identifications supplied (list of (label, eq_pairs, reduced_faces))
    c_results = {}
    if c_identifications:
        for clabel, eq_pairs, red_faces in c_identifications:
            # Check how many bad_set colorings survive after imposing eq_pairs AND red_faces validity!
            # (Colorings of the reduced graph correspond to ring colorings satisfying eq_pairs and red_faces!)
            # If ZERO bad_set colorings satisfy eq_pairs + red_faces -> C-REDUCIBLE!
            rem_bad = 0
            tot_red = 0
            for cid in range(N_ring):
                rc = ring_cols[cid]
                if any(rc[a] != rc[b] for a, b in eq_pairs):
                    continue
                if any(det_f2(rc[a], rc[b], rc[c]) == 0 for a, b, c in red_faces):
                    continue
                tot_red += 1
                if cid in bad_set:
                    rem_bad += 1
            c_results[clabel] = {"total_reduced_valid": tot_red, "remaining_bad_after_kempe": rem_bad, "C_reducible": (rem_bad == 0)}

    res = {
        "name": name,
        "r": r,
        "total_ring_colorings": N_ring,
        "S0_direct": s0_count,
        "after_V4_kempe_good": len(good_set),
        "remaining_tangle": len(bad_set),
        "kempe_rounds": rounds,
        "D_reducible": (len(bad_set) == 0),
        "C_results": c_results,
    }
    print(
        f"  [E_6 Kempe] {name:16s} (r={r}): S0={s0_count}/{N_ring} -> Kempe good={len(good_set)}/{N_ring} "
        f"(rem={len(bad_set)}, rounds={rounds}, D_red={res['D_reducible']}) C={c_results}",
        flush=True,
    )
    return res


def det_f2(a: int, b: int, c: int) -> int:
    return p2.det_f2(a, b, c)


def main() -> None:
    t0 = time.perf_counter()
    print("=== Probe 2B: E_6 Full V_4-Kempe Reducibility + V=10 Complete 3-Disk Census ===", flush=True)

    # Part 1: Full 9-involution V_4-Kempe reducibility on deg 5, Birkhoff 5-5, Triangle 5-5-5!
    print("\n--- Part 1: Full 9-Involution V_4-Kempe Reducibility in E_6 ---", flush=True)
    # 1a. deg 5 (W_5: ring 0..4, hub 5)
    w5_faces = [(5, i, (i + 1) % 5) for i in range(5)]
    w5_c = [
        ("id_0_2_tri_034", [(0, 2)], [(0, 3, 4)]),  # identify 0=2 -> leaves triangle (0,3,4)!
    ]
    k_w5 = e6_kempe_closure_test("deg5_W5", 5, 1, w5_faces, w5_c)

    # 1b. Birkhoff 5-5 (ring 0..5, interior 6, 7: 6 adj 0,1,2,3,7; 7 adj 3,4,5,0,6)
    b55_faces = [
        (6, 0, 1), (6, 1, 2), (6, 2, 3), (6, 3, 7), (6, 7, 0),
        (7, 3, 4), (7, 4, 5), (7, 5, 0),
    ]
    b55_c = [
        ("id_0_2_and_3_5", [(0, 2), (3, 5)], []),  # Wait: contracting 6-0, 6-2 and 7-3, 7-5 -> edges 0-3? Wait:
        ("id_1_3_and_4_0", [(1, 3), (4, 0)], []),
        ("choi_kim_0_3", [(0, 3)], [(0, 1, 2), (0, 4, 5)]),  # identify 0=3 -> two triangles (0,1,2) and (0,4,5)
        ("diag_1_4", [(1, 4)], [(1, 2, 3), (1, 5, 0)]),
        ("id_0_2_only", [(0, 2)], [(0, 3, 4), (0, 4, 5)]),
    ]
    k_b55 = e6_kempe_closure_test("Birkhoff_55", 6, 2, b55_faces, b55_c)

    # 1c. Triangle 5-5-5 (ring 0..5, interior 6,7,8 forming a triangle: 6 adj 0,1,2,7,8; 7 adj 2,3,4,8,6; 8 adj 4,5,0,6,7)
    t555_faces = [
        (6, 7, 8),
        (6, 0, 1), (6, 1, 2), (6, 2, 7), (6, 8, 0),
        (7, 2, 3), (7, 3, 4), (7, 4, 8),
        (8, 4, 5), (8, 5, 0),
    ]
    t555_c = [
        ("id_0_2_4", [(0, 2), (2, 4)], []),
        ("id_0_2_only", [(0, 2)], [(0, 3, 4), (0, 4, 5)]),
        ("id_0_3", [(0, 3)], [(0, 1, 2), (0, 4, 5)]),
    ]
    k_t555 = e6_kempe_closure_test("Triangle_555", 6, 3, t555_faces, t555_c)

    # Part 2: Complete V=10 simple planar 3-disk census (all 233 spherical triangulations -> 3,728 disks!)
    print("\n--- Part 2: Complete V=10 Simple Planar 3-Disk E_6 Signature Census ---", flush=True)
    by_v = p2.enumerate_spherical_triangulations(10)
    v10_sigs: Counter[Tuple[str, ...]] = Counter()
    v10_examples: Dict[Tuple[str, ...], dict] = {}
    for _, faces in by_v[10]:
        degs = [0] * 10
        for a, b, c in faces:
            degs[a] += 1
            degs[b] += 1
            degs[c] += 1
        for f_idx, bdry in enumerate(faces):
            disk_faces = [f for j, f in enumerate(faces) if j != f_idx]
            sig = p2.disk_e6_signature(10, disk_faces, bdry)
            v10_sigs[sig] += 1
            if sig not in v10_examples:
                v10_examples[sig] = {
                    "V": 10,
                    "bdry_degs": [degs[x] for x in bdry],
                    "interior_degs": sorted(degs[x] for x in range(10) if x not in bdry),
                }
    print(f"  [V=10] total 3-disks={sum(v10_sigs.values())}, distinct signatures ({len(v10_sigs)}):", flush=True)
    for sig, cnt in sorted(v10_sigs.items()):
        print(f"    {list(sig)} : count={cnt}, ex={v10_examples[sig]}", flush=True)

    # Also test nesting K_4 inside each face of the V=7 no-K3 disk!
    p2_data = json.loads((Path(__file__).resolve().parent / "probe2_choi_kim_e6_summary.json").read_text())
    no_k3_ex = [x["minimal_example"] for x in p2_data["distinct_signatures"] if x["signature"] == ["Star", "P4_01", "P4_12", "P4_20"]][0]
    base_fs = [tuple(f) for f in no_k3_ex["faces"]]
    base_bdry = tuple(no_k3_ex["bdry"])
    nest_sigs: Counter[Tuple[str, ...]] = Counter()
    # Nest K_4 into subsets of 1, 2, or ALL faces of the V=7 no-K3 disk!
    for idx in range(len(base_fs)):
        a, b, c = base_fs[idx]
        nfs = base_fs[:idx] + base_fs[idx + 1:] + [(a, b, 7), (b, c, 7), (c, a, 7)]
        nest_sigs[p2.disk_e6_signature(8, nfs, base_bdry)] += 1
    # Nest K_4 into ALL interior faces of V=7 no-K3 disk simultaneously!
    all_nest_fs = []
    nxt_v = 7
    for a, b, c in base_fs:
        all_nest_fs.extend([(a, b, nxt_v), (b, c, nxt_v), (c, a, nxt_v)])
        nxt_v += 1
    sig_all_nest = p2.disk_e6_signature(nxt_v, all_nest_fs, base_bdry)
    print(f"  [Nesting K_4 into 1 face of V=7 no-K3 disk] sigs = {dict(nest_sigs)}", flush=True)
    print(f"  [Nesting K_4 into ALL {len(base_fs)} faces of V=7 no-K3 disk (V={nxt_v})] sig = {sig_all_nest}", flush=True)

    elapsed = time.perf_counter() - t0
    out = {
        "probe": "Probe 2B: E_6 Full V_4-Kempe Reducibility + V=10 Complete 3-Disk Census + Nesting",
        "elapsed_sec": round(elapsed, 3),
        "kempe_tests": [k_w5, k_b55, k_t555],
        "V10_triangulations": len(by_v[10]),
        "V10_disks_checked": sum(v10_sigs.values()),
        "V10_signatures": {str(list(k)): v for k, v in v10_sigs.items()},
        "nesting_K4_into_V7_noK3_single": {str(list(k)): v for k, v in nest_sigs.items()},
        "nesting_K4_into_V7_noK3_all_faces": {"V": nxt_v, "signature": list(sig_all_nest)},
    }
    out_path = Path(__file__).resolve().parent / "probe2b_choi_kim_e6_summary.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nProbe 2B finished in {elapsed:.2f}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
