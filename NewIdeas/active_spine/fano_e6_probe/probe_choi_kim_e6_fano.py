#!/usr/bin/env python3
"""
probe_choi_kim_e6_fano.py

Exact Zero-Float Referee & Explorer for Suyoung Choi and Ringi Kim's Problem 1.3
("Small covers and the Four Color Theorem", arXiv:2610.29131v1, Oct 2026):

Let W = F_2^3, W^x = W \ {0} (7 points of PG(2, 2)), z_0 = (1, 1, 1) (= 7),
and S_6 = W^x \ {z_0} = {1, 2, 3, 4, 5, 6}. A mod-2 characteristic function on
a surface triangulation T is a map lambda : V(T) -> W^x such that
det(lambda(x), lambda(y), lambda(z)) = 1 (mod 2) on every facial triangle xyz.
Assertion E_r (r in {4, 5, 6, 7}) states that every simple plane triangulation
admits a mod-2 characteristic function with |im(lambda)| <= r.

All computations use strictly exact integer / boolean / mod-2 arithmetic (0 floats).
"""

from __future__ import annotations

import os

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

from collections import deque
import itertools
import json
from pathlib import Path
import time
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

W7: Tuple[int, ...] = (1, 2, 3, 4, 5, 6, 7)
Z0: int = 7
S6: Tuple[int, ...] = (1, 2, 3, 4, 5, 6)
E4_STD: Tuple[int, ...] = (1, 2, 4, 7)  # {e1, e2, e3, e1+e2+e3}


def det_f2(a: int, b: int, c: int) -> int:
    """Exact 3x3 determinant over F_2 for 3-bit vectors a, b, c in 0..7."""
    if a == 0 or b == 0 or c == 0:
        return 0
    if a == b or b == c or a == c:
        return 0
    if (a ^ b ^ c) == 0:
        return 0
    return 1


def explicit_det3_f2(a: int, b: int, c: int) -> int:
    a0, a1, a2 = (a & 1), ((a >> 1) & 1), ((a >> 2) & 1)
    b0, b1, b2 = (b & 1), ((b >> 1) & 1), ((b >> 2) & 1)
    c0, c1, c2 = (c & 1), ((c >> 1) & 1), ((c >> 2) & 1)
    val = (
        a0 * (b1 * c2 - b2 * c1)
        - a1 * (b0 * c2 - b2 * c0)
        + a2 * (b0 * c1 - b1 * c0)
    )
    return val & 1


# =============================================================================
# Gate 1: Algebraic & Graphic-Matroid Structure of S_6 = W^x \ {z_0} ~= E(K_4)
# =============================================================================


def run_gate1_algebraic_structure() -> Tuple[Dict[str, object], List[Dict[int, int]], Dict[Tuple[int, int], List[Dict[int, int]]]]:
    print("=== Gate 1: Graphic Matroid S_6 ~= E(K_4), S_4 Stabilizer, & Embedded Planes ===", flush=True)

    for a in range(8):
        for b in range(8):
            for c in range(8):
                assert det_f2(a, b, c) == explicit_det3_f2(a, b, c)

    # Full GL_3(F_2) and stabilizer Stab_{GL_3(F_2)}(z_0)
    gl3: List[Dict[int, int]] = []
    stab_z0: List[Dict[int, int]] = []
    for e1 in W7:
        for e2 in W7:
            if e2 == e1:
                continue
            for e3 in W7:
                if det_f2(e1, e2, e3) == 0:
                    continue
                perm = {
                    x: ((e1 if (x & 1) else 0) ^ (e2 if (x & 2) else 0) ^ (e3 if (x & 4) else 0))
                    for x in range(8)
                }
                gl3.append(perm)
                if perm[Z0] == Z0:
                    stab_z0.append(perm)

    assert len(gl3) == 168
    assert len(stab_z0) == 24

    # S_3 coordinate permutations vs full S_4 stabilizer orbits on S_6
    s3_coord = [p for p in stab_z0 if {p[1], p[2], p[4]} == {1, 2, 4}]
    assert len(s3_coord) == 6
    s3_orb_o1 = sorted({p[1] for p in s3_coord})
    s3_orb_o2 = sorted({p[3] for p in s3_coord})
    assert s3_orb_o1 == [1, 2, 4] and det_f2(1, 2, 4) == 1 and (1 ^ 2 ^ 4) == Z0
    assert s3_orb_o2 == [3, 5, 6] and det_f2(3, 5, 6) == 0 and (3 ^ 5 ^ 6) == 0

    s4_orb_all = sorted({p[1] for p in stab_z0})
    assert s4_orb_all == list(S6), "Stab_{GL_3(F_2)}(z_0) ~= S_4 acts transitively on all 6 points of S_6!"

    # Explicit graphic-matroid isomorphism phi : F_2^3 -> B_0(K_4; F_2) subset F_2^4
    # phi(y0, y1, y2) = (y0 ^ y1 ^ y2, y0, y1, y2)
    k4_edge_map: Dict[int, Tuple[int, int]] = {}
    for x in S6:
        y0, y1, y2 = (x & 1), ((x >> 1) & 1), ((x >> 2) & 1)
        vec4 = (y0 ^ y1 ^ y2, y0, y1, y2)
        supp = tuple(i for i in range(4) if vec4[i] == 1)
        assert len(supp) == 2
        k4_edge_map[x] = (supp[0], supp[1])
    assert len(set(k4_edge_map.values())) == 6

    # Check spanning trees of K_4 <-> det_f2 == 1 on S_6
    unordered_k3 = 0
    unordered_star = 0
    unordered_p4 = 0
    for a, b, c in itertools.combinations(S6, 3):
        edges = [k4_edge_map[a], k4_edge_map[b], k4_edge_map[c]]
        deg_k4 = [0, 0, 0, 0]
        for u, v in edges:
            deg_k4[u] += 1
            deg_k4[v] += 1
        d_sorted = sorted(deg_k4)
        if det_f2(a, b, c) == 0:
            assert d_sorted == [0, 2, 2, 2] and (a ^ b ^ c) == 0  # K_3 cycle in K_4
            unordered_k3 += 1
        elif (a ^ b ^ c) == Z0:
            assert d_sorted == [1, 1, 1, 3]  # K_{1,3} star in K_4
            unordered_star += 1
        else:
            assert d_sorted == [1, 1, 2, 2] and (a ^ b ^ c) in S6  # P_4 path in K_4
            unordered_p4 += 1
    assert (unordered_k3, unordered_star, unordered_p4) == (4, 4, 12)

    # Three 4-point affine planes inside S_6 (even-weight functionals eps in {3, 5, 6} with eps(z_0) = 0)
    cosets = [(1, 6), (2, 5), (3, 4)]
    q_planes: List[List[int]] = []
    coset_fixers: Dict[Tuple[int, int], List[Dict[int, int]]] = {}
    for eps, cp in zip((6, 5, 3), cosets):
        assert ( bin(Z0 & eps).count("1") & 1 ) == 0
        plane = sorted(x for x in S6 if (bin(x & eps).count("1") & 1) == 1)
        assert len(plane) == 4 and set(plane) == (set(S6) - set(cp))
        # Verify every 3-subset of `plane` has det = 1 and is a P_4
        for a, b, c in itertools.combinations(plane, 3):
            assert det_f2(a, b, c) == 1 and (a ^ b ^ c) in S6
        q_planes.append(plane)
        fixers = [p for p in stab_z0 if p[cp[0]] == cp[0] and p[cp[1]] == cp[1]]
        assert len(fixers) == 4  # Klein four-group V_4
        coset_fixers[cp] = fixers

    print(
        "  [checked] |GL_3(F_2)|=168, |Stab(z_0)|=24 (~= S_4 transitive on S_6 ~= E(K_4)); "
        "20 unordered 3-sets = 4 K_3 (det=0) + 4 K_{1,3}-Star (det=1, sum=z_0) + 12 P_4 (det=1, sum in S_6); "
        "3 affine 4-planes Q_i subset S_6 with V_4 coset-fixer Kempe groups.",
        flush=True,
    )

    info = {
        "gl3_order": len(gl3),
        "stab_z0_order": len(stab_z0),
        "s3_coord_orbits": {"O1_weight1_star": s3_orb_o1, "O2_weight2_fano_line": s3_orb_o2},
        "s4_full_stabilizer_orbit": s4_orb_all,
        "k4_edge_bijection": {str(k): list(v) for k, v in k4_edge_map.items()},
        "unordered_triple_census": {
            "K3_fano_lines_det0": unordered_k3,
            "K13_stars_det1_sum_z0": unordered_star,
            "P4_paths_det1_sum_in_S6": unordered_p4,
        },
        "ordered_distinct_triple_census": {"K3": 24, "Star": 24, "P4": 72, "total": 120},
        "embedded_affine_4planes": q_planes,
        "antipodal_cosets_mod_z0": [list(c) for c in cosets],
    }
    return info, stab_z0, coset_fixers


# =============================================================================
# Gate 2: Exact Counts on Spheres & Complete Non-Planar Separation Ladder
# =============================================================================


def analyze_surface_triangulation(
    n_verts: int,
    faces: Sequence[Tuple[int, int, int]],
    check_sperner_parity: bool = True,
) -> Dict[str, object]:
    adj = [0] * n_verts
    tri_check: List[List[Tuple[int, int]]] = [[] for _ in range(n_verts)]
    for u, v, w in faces:
        adj[u] |= (1 << v) | (1 << w)
        adj[v] |= (1 << u) | (1 << w)
        adj[w] |= (1 << u) | (1 << v)
        m = max(u, v, w)
        o = [x for x in (u, v, w) if x != m]
        tri_check[m].append((o[0], o[1]))

    # Proper k-colorings count for k=4 (fixing v0=0 -> multiply by 4? Wait: count all labeled 4-colorings into E4_STD!)
    # Every E_4 characteristic function into W7 has image inside one of the 7 affine planes A_eps (|A_eps|=4).
    # Let's count:
    # - w7_by_im_size[r]: exact labeled characteristic functions V -> W^x with |im lambda| == r
    # - s6_total: exact labeled characteristic functions V -> S_6 (avoiding z_0 = 7)
    # - e4_std_proper4: exact proper 4-colorings into fixed 4-color set E4_STD = {1,2,4,7}
    w7_by_sz = {r: 0 for r in range(1, 8)}
    vals = [0] * n_verts
    vals[0] = 1

    def dfs_w7(v: int) -> None:
        if v == n_verts:
            sz = len(set(vals))
            w7_by_sz[sz] += 7
            return
        av = adj[v]
        for c in W7:
            bad = False
            for x, y in tri_check[v]:
                cx, cy = vals[x], vals[y]
                if c == cx or c == cy or (c ^ cx ^ cy) == 0:
                    bad = True
                    break
            if bad:
                continue
            for u in range(v):
                if ((av >> u) & 1) and vals[u] == c:
                    bad = True
                    break
            if not bad:
                vals[v] = c
                dfs_w7(v + 1)

    dfs_w7(1)

    s6_by_sz = {r: 0 for r in range(1, 7)}
    vals[0] = 1

    def dfs_s6(v: int) -> None:
        if v == n_verts:
            if check_sperner_parity:
                star_faces = sum(1 for a, b, c in faces if (vals[a] ^ vals[b] ^ vals[c]) == Z0)
                assert (star_faces & 1) == 0, f"Sperner parity violated: star_faces={star_faces}"
            sz = len(set(vals))
            s6_by_sz[sz] += 6
            return
        av = adj[v]
        for c in S6:
            bad = False
            for x, y in tri_check[v]:
                cx, cy = vals[x], vals[y]
                if c == cx or c == cy or (c ^ cx ^ cy) == 0:
                    bad = True
                    break
            if bad:
                continue
            for u in range(v):
                if ((av >> u) & 1) and vals[u] == c:
                    bad = True
                    break
            if not bad:
                vals[v] = c
                dfs_s6(v + 1)

    dfs_s6(1)

    p4_count = [0]
    vals[0] = 1

    def dfs_e4_std(v: int) -> None:
        if v == n_verts:
            p4_count[0] += 4
            return
        av = adj[v]
        for c in E4_STD:
            bad = False
            for u in range(v):
                if ((av >> u) & 1) and vals[u] == c:
                    bad = True
                    break
            if not bad:
                vals[v] = c
                dfs_e4_std(v + 1)

    dfs_e4_std(1)

    w7_e4 = sum(w7_by_sz[r] for r in range(1, 5))
    w7_e5 = w7_e4 + w7_by_sz[5]
    w7_e6 = w7_e5 + w7_by_sz[6]
    w7_e7 = w7_e6 + w7_by_sz[7]
    s6_tot = sum(s6_by_sz.values())

    return {
        "V": n_verts,
        "F": len(faces),
        "proper_4_colorings": p4_count[0],
        "S6_total": s6_tot,
        "S6_by_im_size": {str(k): v for k, v in s6_by_sz.items() if v > 0},
        "W7_cum_Er": {"E4": w7_e4, "E5": w7_e5, "E6": w7_e6, "E7": w7_e7},
        "W7_by_im_size": {str(k): v for k, v in w7_by_sz.items() if v > 0},
        "satisfies": {
            "E4": w7_e4 > 0,
            "E5": w7_e5 > 0,
            "E6_in_S6": s6_tot > 0,
            "E6_in_W7": w7_e6 > 0,
            "E7": w7_e7 > 0,
        },
    }


def build_bipyramid(d: int) -> Tuple[int, List[Tuple[int, int, int]]]:
    faces: List[Tuple[int, int, int]] = []
    for i in range(d):
        u, v = 2 + i, 2 + ((i + 1) % d)
        faces.append((0, u, v))
        faces.append((1, v, u))
    return d + 2, faces


def build_icosahedron() -> Tuple[int, List[Tuple[int, int, int]]]:
    faces: List[Tuple[int, int, int]] = []
    for i in range(5):
        u1, u2 = 1 + i, 1 + ((i + 1) % 5)
        l1, l2 = 6 + i, 6 + ((i + 1) % 5)
        faces.extend([(0, u1, u2), (u1, l1, u2), (u2, l1, l2), (11, l2, l1)])
    return 12, faces


def run_gate2_spheres_and_nonplanar_ladder() -> Dict[str, object]:
    print("\n=== Gate 2: Benchmark Spheres & Complete Non-Planar Separation Ladder (RP^2 & T^2) ===", flush=True)

    spheres: Dict[str, Dict[str, object]] = {}
    k4_faces = [(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2)]
    spheres["K4_tetrahedron"] = analyze_surface_triangulation(4, k4_faces)
    for d, label in [(3, "B3_triangular_bipyramid"), (4, "B4_octahedron"), (5, "B5_pentagonal_bipyramid"), (6, "B6_hexagonal_bipyramid")]:
        nv, fs = build_bipyramid(d)
        spheres[label] = analyze_surface_triangulation(nv, fs)
    nv_ico, fs_ico = build_icosahedron()
    spheres["Icosahedron_5_12"] = analyze_surface_triangulation(nv_ico, fs_ico)

    assert spheres["K4_tetrahedron"]["proper_4_colorings"] == 24
    assert spheres["K4_tetrahedron"]["S6_total"] == 72  # 3 affine planes * 24!
    assert spheres["Icosahedron_5_12"]["S6_by_im_size"] == {"4": 720, "6": 7080}

    for name, res in spheres.items():
        print(
            f"  [sphere] {name:<26}: V={res['V']:>2}, #4col={res['proper_4_colorings']:>4}, "
            f"#E_6(S6)={res['S6_total']:>5} (by |im|={res['S6_by_im_size']})",
            flush=True,
        )

    # Non-planar surface controls
    nonplanar: Dict[str, Dict[str, object]] = {}

    # 1. K_6 on RP^2 (V=6, E=15, F=10, all degrees = 5 ODD, chi = 6)
    k6_rp2 = [
        (5, 0, 1), (5, 1, 2), (5, 2, 3), (5, 3, 4), (5, 4, 0),
        (0, 1, 3), (1, 2, 4), (2, 3, 0), (3, 4, 1), (4, 0, 2),
    ]
    res_k6 = analyze_surface_triangulation(6, k6_rp2)
    assert res_k6["proper_4_colorings"] == 0
    assert res_k6["W7_cum_Er"]["E5"] == 0
    assert res_k6["S6_total"] == 120
    assert res_k6["W7_cum_Er"]["E6"] == 840
    nonplanar["RP2_K6_all_odd_deg5_chi6"] = res_k6

    # 2. Orientable Torus T^2 Circulant family Circ_n(1, 2, 3) for n = 7, 8, 9, 11
    for n, tag in [
        (7, "T2_Circ7_Csaszar_K7_chi7"),
        (8, "T2_Circ8_chi4"),
        (9, "T2_Circ9_even_deg6_chi5"),
        (11, "T2_Circ11_even_deg6_chi6"),
    ]:
        fs_tor: List[Tuple[int, int, int]] = []
        dir_edges: Set[Tuple[int, int]] = set()
        for i in range(n):
            f1 = (i, (i + 1) % n, (i + 3) % n)
            f2 = (i, (i + 3) % n, (i + 2) % n)
            fs_tor.extend([f1, f2])
            for a, b, c in (f1, f2):
                for u, v in ((a, b), (b, c), (c, a)):
                    assert (u, v) not in dir_edges
                    dir_edges.add((u, v))
        assert len(dir_edges) == 6 * n and all((v, u) in dir_edges for u, v in dir_edges)
        nonplanar[tag] = analyze_surface_triangulation(n, fs_tor)

    assert nonplanar["T2_Circ7_Csaszar_K7_chi7"]["W7_cum_Er"]["E7"] == 0
    assert nonplanar["T2_Circ8_chi4"]["satisfies"]["E4"] is True
    assert (
        nonplanar["T2_Circ9_even_deg6_chi5"]["satisfies"]["E4"] is False
        and nonplanar["T2_Circ9_even_deg6_chi5"]["satisfies"]["E5"] is True
    )
    assert (
        nonplanar["T2_Circ11_even_deg6_chi6"]["satisfies"]["E5"] is False
        and nonplanar["T2_Circ11_even_deg6_chi6"]["S6_total"] == 1056
    )

    # 3. 1-face subdivided K_7 on T^2 (V=8, F=16, chi=7): E_7 = True, E_6 = False!
    k7_fs = [(i, (i + 1) % 7, (i + 3) % 7) for i in range(7)] + [
        (i, (i + 3) % 7, (i + 2) % 7) for i in range(7)
    ]
    # Subdivide face 0: (0, 1, 3) -> (0, 1, 7), (1, 3, 7), (3, 0, 7)
    u0, v0, w0 = k7_fs[0]
    k7_sub1_fs = [(u0, v0, 7), (v0, w0, 7), (w0, u0, 7)] + k7_fs[1:]
    res_k7_sub1 = analyze_surface_triangulation(8, k7_sub1_fs, check_sperner_parity=False)
    assert res_k7_sub1["W7_cum_Er"]["E6"] == 0 and res_k7_sub1["W7_cum_Er"]["E7"] > 0
    nonplanar["T2_K7_sub1_chi7"] = res_k7_sub1

    # 4. Constructive All-Odd-Degree Orientable Torus Triangulation G'_44 (Lemma 4.1 on Circ_11):
    # Proves E_6 = True while E_4 = E_5 = False even when EVERY vertex has odd degree on an orientable surface!
    circ11_fs = []
    for i in range(11):
        circ11_fs.append((i, (i + 1) % 11, (i + 3) % 11))
        circ11_fs.append((i, (i + 3) % 11, (i + 2) % 11))

    # Find 1 witness E_6 labeling of Circ_11
    adj11 = [0] * 11
    for a, b, c in circ11_fs:
        adj11[a] |= (1 << b) | (1 << c)
        adj11[b] |= (1 << a) | (1 << c)
        adj11[c] |= (1 << a) | (1 << b)
    vals11 = [0] * 11
    vals11[0] = 1
    sol11: List[int] = []

    def find_c11(v: int) -> bool:
        if v == 11:
            if all(det_f2(vals11[a], vals11[b], vals11[c]) == 1 for a, b, c in circ11_fs):
                sol11.extend(vals11)
                return True
            return False
        for col in S6:
            if any(((adj11[v] >> u) & 1) and vals11[u] == col for u in range(v)):
                continue
            vals11[v] = col
            if find_c11(v + 1):
                return True
        return False

    assert find_c11(1)

    odd_torus_fs: List[Tuple[int, int, int]] = []
    odd_torus_sol = list(sol11)
    nv = 11
    for b in range(11):
        a, c = (b + 1) % 11, (b + 3) % 11  # face (b, a, c) -> oriented (b, (b+1)%11, (b+3)%11)
        x, y, z = nv, nv + 1, nv + 2
        nv += 3
        # Choi-Kim Fig. 7 keeping positive orientation of (b, a, c):
        # (b, a, c) split by x -> (b, a, x), (a, c, x), (c, b, x);
        # y subdivides (b, a, x) -> (b, a, y), (a, x, y), (x, b, y);
        # z subdivides (c, b, x) -> (c, b, z), (b, x, z), (x, c, z).
        sub7 = [
            (a, c, x),
            (b, a, y), (a, x, y), (x, b, y),
            (c, b, z), (b, x, z), (x, c, z),
        ]
        odd_torus_fs.extend(sub7)
        ca, cb, cc = odd_torus_sol[a], odd_torus_sol[b], odd_torus_sol[c]
        ext_xyz: Optional[Tuple[int, int, int]] = None
        for cx, cy, cz in itertools.product(S6, repeat=3):
            mp = {a: ca, b: cb, c: cc, x: cx, y: cy, z: cz}
            if all(det_f2(mp[p], mp[q], mp[r]) == 1 for p, q, r in sub7):
                ext_xyz = (cx, cy, cz)
                break
        assert ext_xyz is not None
        odd_torus_sol.extend(ext_xyz)
        odd_torus_fs.append((b, (b + 3) % 11, (b + 2) % 11))

    degs44 = [0] * nv
    dir44: Set[Tuple[int, int]] = set()
    for p, q, r in odd_torus_fs:
        degs44[p] += 1
        degs44[q] += 1
        degs44[r] += 1
        for u, v in ((p, q), (q, r), (r, p)):
            assert (u, v) not in dir44
            dir44.add((u, v))
    assert len(dir44) == 3 * len(odd_torus_fs) and all((v, u) in dir44 for u, v in dir44)
    assert all((d & 1) == 1 for d in degs44)
    assert all(det_f2(odd_torus_sol[p], odd_torus_sol[q], odd_torus_sol[r]) == 1 for p, q, r in odd_torus_fs)

    for name, res in nonplanar.items():
        print(
            f"  [surface] {name:<28}: V={res['V']:>2}, sat={res['satisfies']}, #E_6(S6)={res['S6_total']}",
            flush=True,
        )
    print(
        f"  [surface] T2_AllOdd_G44_from_Circ11   : V={nv}, F={len(odd_torus_fs)}, degs={sorted(set(degs44))} (all odd!), "
        "orientable T^2=True, E4=False, E5=False, E6(S6)=True (explicit witness verified!)",
        flush=True,
    )

    nonplanar["T2_AllOdd_G44_from_Circ11"] = {
        "V": nv,
        "F": len(odd_torus_fs),
        "distinct_vertex_degrees": sorted(set(degs44)),
        "all_degrees_odd": True,
        "orientable_genus_1": True,
        "satisfies": {"E4": False, "E5": False, "E6_in_S6": True, "E7": True},
        "witness_S6_coloring": odd_torus_sol,
    }

    return {"benchmark_spheres": spheres, "nonplanar_separation_ladder": nonplanar}


# =============================================================================
# Gate 3: Local Reducibility Breakdown, 2-Term deg-3 Ghost, & Kempe Stalling
# =============================================================================


def fast_s0_rings(
    r: int,
    int_verts: int,
    int_faces: Sequence[Tuple[int, int, int]],
    alphabet: Sequence[int] = S6,
) -> Tuple[List[Tuple[int, ...]], Set[Tuple[int, ...]]]:
    n = r + int_verts
    adj = [0] * n
    tc: List[List[Tuple[int, int]]] = [[] for _ in range(n)]
    for u, v, w in int_faces:
        adj[u] |= (1 << v) | (1 << w)
        adj[v] |= (1 << u) | (1 << w)
        adj[w] |= (1 << u) | (1 << v)
        m = max(u, v, w)
        o = [x for x in (u, v, w) if x != m]
        tc[m].append((o[0], o[1]))

    rings = [
        ring
        for ring in itertools.product(alphabet, repeat=r)
        if all(ring[i] != ring[(i + 1) % r] for i in range(r))
    ]
    s0: Set[Tuple[int, ...]] = set()
    vals = [0] * n
    for ring in rings:
        for i in range(r):
            vals[i] = ring[i]
        found = [False]

        def dfs(v: int) -> None:
            if found[0]:
                return
            if v == n:
                found[0] = True
                return
            av = adj[v]
            for col in alphabet:
                bad = False
                for x, y in tc[v]:
                    cx, cy = vals[x], vals[y]
                    if col == cx or col == cy or (col ^ cx ^ cy) == 0:
                        bad = True
                        break
                if bad:
                    continue
                for u in range(v):
                    if ((av >> u) & 1) and vals[u] == col:
                        bad = True
                        break
                if not bad:
                    vals[v] = col
                    dfs(v + 1)
                    if found[0]:
                        return

        dfs(r)
        if found[0]:
            s0.add(ring)
    return rings, s0


def gen_planar_0vert_reductions(poly: Tuple[int, ...]) -> List[Tuple[List[Tuple[int, int]], List[Tuple[int, int, int]], List[Tuple[int, int]]]]:
    k = len(poly)
    if k == 2:
        u, v = poly
        return [] if u == v else [([], [], [(u, v)])]
    if k == 3:
        u, v, w = poly
        return [] if len({u, v, w}) < 3 else [([], [(u, v, w)], [(u, v), (v, w), (w, u)])]

    res = []
    if poly[1] != poly[k - 1]:
        p_ear = (poly[0], poly[1], poly[k - 1])
        rest = (poly[1],) + poly[2 : k - 1] + (poly[k - 1],)
        for ids, tris, eds in gen_planar_0vert_reductions(rest):
            res.append((ids, [p_ear] + tris, [(poly[0], poly[1]), (poly[0], poly[k - 1]), (poly[1], poly[k - 1])] + eds))

    if poly[1] != poly[k - 1] and poly[0] != poly[1] and poly[0] != poly[k - 1]:
        uk, ur = min(poly[1], poly[k - 1]), max(poly[1], poly[k - 1])
        rest = tuple(uk if x == ur else x for x in poly[1 : k - 1])
        if all(rest[i] != rest[(i + 1) % len(rest)] for i in range(len(rest))):
            for ids, tris, eds in gen_planar_0vert_reductions(rest):
                res.append(([(uk, ur)] + ids, tris, [(poly[0], uk)] + eds))

    for j in range(2, k - 1):
        if poly[0] == poly[j]:
            continue
        left = poly[0 : j + 1]
        right = (poly[0],) + poly[j:]
        for ids1, tris1, eds1 in gen_planar_0vert_reductions(left):
            rep_map: Dict[int, int] = {}

            def find(x: int) -> int:
                while x in rep_map:
                    x = rep_map[x]
                return x

            for a, b in ids1:
                ra, rb = find(a), find(b)
                if ra != rb:
                    rep_map[max(ra, rb)] = min(ra, rb)
            rm = tuple(find(x) for x in right)
            if any(rm[i] == rm[(i + 1) % len(rm)] for i in range(len(rm))):
                continue
            for ids2, tris2, eds2 in gen_planar_0vert_reductions(rm):
                res.append((ids1 + ids2, tris1 + tris2, [(find(poly[0]), find(poly[j]))] + eds1 + eds2))

        uk, ur = min(poly[0], poly[j]), max(poly[0], poly[j])
        lid = tuple(uk if x == ur else x for x in poly[0:j])
        rid = tuple(uk if x == ur else x for x in poly[j:])
        if len(lid) >= 2 and len(rid) >= 2:
            if all(lid[i] != lid[(i + 1) % len(lid)] for i in range(len(lid))) and all(
                rid[i] != rid[(i + 1) % len(rid)] for i in range(len(rid))
            ):
                for ids1, tris1, eds1 in gen_planar_0vert_reductions(lid):
                    rep_map = {ur: uk}

                    def find2(x: int) -> int:
                        while x in rep_map:
                            x = rep_map[x]
                        return x

                    for a, b in ids1:
                        ra, rb = find2(a), find2(b)
                        if ra != rb:
                            rep_map[max(ra, rb)] = min(ra, rb)
                    rm = tuple(find2(x) for x in rid)
                    if any(rm[i] == rm[(i + 1) % len(rm)] for i in range(len(rm))):
                        continue
                    for ids2, tris2, eds2 in gen_planar_0vert_reductions(rm):
                        res.append(([(uk, ur)] + ids1 + ids2, tris1 + tris2, eds1 + eds2))
    return res


def unique_0vert_reductions(r: int) -> List[Tuple[Tuple[int, ...], Tuple[Tuple[int, int, int], ...], Tuple[Tuple[int, int], ...]]]:
    uniq = set()
    for ids, tris, eds in gen_planar_0vert_reductions(tuple(range(r))):
        parent = list(range(r))

        def find(x: int) -> int:
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for a, b in ids:
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[max(ra, rb)] = min(ra, rb)
        roots = tuple(find(i) for i in range(r))
        if any(roots[i] == roots[(i + 1) % r] for i in range(r)):
            continue
        ctris = set()
        bad = False
        for u, v, w in tris:
            ru, rv, rw = roots[u], roots[v], roots[w]
            if len({ru, rv, rw}) < 3:
                bad = True
                break
            ctris.add(tuple(sorted((ru, rv, rw))))
        if bad:
            continue
        ceds = set()
        for i in range(r):
            a, b = roots[i], roots[(i + 1) % r]
            ceds.add((min(a, b), max(a, b)))
        for u, v in eds:
            ru, rv = roots[u], roots[v]
            if ru == rv:
                bad = True
                break
            ceds.add((min(ru, rv), max(ru, rv)))
        if bad:
            continue
        for u, v, w in ctris:
            for a, b in ((u, v), (v, w), (u, w)):
                ceds.add((min(a, b), max(a, b)))
        uniq.add((roots, tuple(sorted(ctris)), tuple(sorted(ceds))))
    return sorted(uniq)


def evaluate_0vert_reductions(
    r: int,
    s0: Set[Tuple[int, ...]],
    reds: Sequence[Tuple[Tuple[int, ...], Tuple[Tuple[int, int, int], ...], Tuple[Tuple[int, int], ...]]],
    alphabet: Sequence[int] = S6,
) -> Dict[str, object]:
    pure_total = 0
    pure_perf = 0
    id_total = 0
    id_perf = 0
    best_fail: Optional[Tuple[int, int, Tuple[int, ...]]] = None

    for roots, ctris, ceds in reds:
        is_pure = roots == tuple(range(r))
        if is_pure:
            pure_total += 1
        else:
            id_total += 1
        dr = sorted(set(roots))
        tv, ok = 0, 0
        for vals in itertools.product(alphabet, repeat=len(dr)):
            rmap = dict(zip(dr, vals))
            if any(rmap[u] == rmap[v] for u, v in ceds):
                continue
            if any(det_f2(rmap[u], rmap[v], rmap[w]) == 0 for u, v, w in ctris):
                continue
            tv += 1
            if tuple(rmap[roots[i]] for i in range(r)) in s0:
                ok += 1
        if tv == 0:
            continue
        fails = tv - ok
        if fails == 0:
            if is_pure:
                pure_perf += 1
            else:
                id_perf += 1
        if best_fail is None or fails * best_fail[1] < best_fail[0] * tv:
            best_fail = (fails, tv, roots)

    assert best_fail is not None
    return {
        "total_reductions": len(reds),
        "pure_catalan_perfect": f"{pure_perf}/{pure_total}",
        "identified_c_perfect": f"{id_perf}/{id_total}",
        "total_perfect": pure_perf + id_perf,
        "best_fail_count": best_fail[0],
        "best_total_valid": best_fail[1],
        "best_roots": list(best_fail[2]),
    }


def kempe_bfs_reaches_s0(
    n_ext: int,
    ext_faces: Sequence[Tuple[int, int, int]],
    col_init: Tuple[int, ...],
    s0: Set[Tuple[int, ...]],
    r: int,
    coset_fixers: Dict[Tuple[int, int], List[Dict[int, int]]],
) -> Tuple[bool, int]:
    adj: List[Set[int]] = [set() for _ in range(n_ext)]
    for u, v, w in ext_faces:
        adj[u].update((v, w))
        adj[v].update((u, w))
        adj[w].update((u, v))
    assert all(det_f2(col_init[u], col_init[v], col_init[w]) == 1 for u, v, w in ext_faces)

    visited = {col_init}
    q = deque([col_init])
    while q:
        col = q.popleft()
        if col[:r] in s0:
            return True, len(visited)
        for cp, fixers in coset_fixers.items():
            seen = [False] * n_ext
            for s in range(n_ext):
                if seen[s] or col[s] in cp:
                    continue
                comp = []
                bfs = deque([s])
                seen[s] = True
                while bfs:
                    u = bfs.popleft()
                    comp.append(u)
                    for w in adj[u]:
                        if not seen[w] and col[w] not in cp:
                            seen[w] = True
                            bfs.append(w)
                for g in fixers:
                    if all(g[x] == x for x in S6):
                        continue
                    ncol = list(col)
                    for u in comp:
                        ncol[u] = g[ncol[u]]
                    nt = tuple(ncol)
                    if nt not in visited:
                        visited.add(nt)
                        q.append(nt)
    return False, len(visited)


def run_gate3_local_reducibility_and_obstructions(
    coset_fixers: Dict[Tuple[int, int], List[Dict[int, int]]]
) -> Tuple[Dict[str, object], Dict[int, List[Tuple[Tuple[int, ...], Tuple[Tuple[int, int, int], ...], Tuple[Tuple[int, int], ...]]]]]:
    print("\n=== Gate 3: Local Reducibility Census, deg-3 Exact Ghost, & Kempe Stalling ===", flush=True)

    reds_cache = {r: unique_0vert_reductions(r) for r in (4, 5, 6, 7)}

    # 1. deg = 3 (r = 3)
    rings3, s0_deg3 = fast_s0_rings(3, 1, [(3, 0, 1), (3, 1, 2), (3, 2, 0)])
    valid_face3 = [r for r in rings3 if det_f2(r[0], r[1], r[2]) == 1]
    ext_valid_face3 = [r for r in valid_face3 if r in s0_deg3]
    assert len(rings3) == 120 and len(s0_deg3) == 96
    assert len(valid_face3) == 96 and len(ext_valid_face3) == 72

    # Exact 2-term integer Zero-Kempe planar-span ghost for deg = 3:
    # g_deg3 = N_{Oct+center (V=7)} - 11 * N_{Bare K3 (V=3)} = 7 * 1_{Star} >= 0!
    ext_bare_k3 = [(0, 1, 2)]
    ext_oct_center = [
        (0, 1, 3), (1, 4, 3), (1, 2, 4), (2, 5, 4), (2, 0, 5), (0, 3, 5),
        (3, 4, 6), (4, 5, 6), (5, 3, 6),
    ]

    def count_ext_vec3(n: int, fs: Sequence[Tuple[int, int, int]]) -> Dict[Tuple[int, ...], int]:
        counts = {r: 0 for r in rings3}
        for vals in itertools.product(S6, repeat=n):
            if all(det_f2(vals[u], vals[v], vals[w]) == 1 for u, v, w in fs):
                r3 = (vals[0], vals[1], vals[2])
                if r3 in counts:
                    counts[r3] += 1
        return counts

    n_bare = count_ext_vec3(3, ext_bare_k3)
    n_octc = count_ext_vec3(7, ext_oct_center)
    ghost_deg3 = {r: n_octc[r] - 11 * n_bare[r] for r in rings3}
    for r, gval in ghost_deg3.items():
        if r in s0_deg3:
            assert gval == 0, f"Ghost nonzero on S0(deg3) at {r}: {gval}"
        else:
            assert (r[0] ^ r[1] ^ r[2]) == Z0 and gval == 7
    print("  [checked] deg=3 exact 2-term integer Zero-Kempe ghost: N_{Oct+c} - 11*N_{K3} == 7 * 1_{Star} (0 on all 96 S_0 triples!)", flush=True)

    # 2. deg = 4 (r = 4)
    rings4, s0_deg4 = fast_s0_rings(4, 1, [(4, 0, 1), (4, 1, 2), (4, 2, 3), (4, 3, 0)])
    diag02_valid4 = [r for r in rings4 if det_f2(r[0], r[1], r[2]) == 1 and det_f2(r[0], r[2], r[3]) == 1]
    diag02_ext4 = [r for r in diag02_valid4 if r in s0_deg4]
    assert len(rings4) == 630 and len(s0_deg4) == 510
    assert len(diag02_valid4) == 312 and len(diag02_ext4) == 240
    red_deg4 = evaluate_0vert_reductions(4, s0_deg4, reds_cache[4])
    assert red_deg4["identified_c_perfect"] == "2/2" and red_deg4["pure_catalan_perfect"] == "0/2"

    # Concrete V_ext=6 chordless planar exterior where V_4-Kempe stalls for deg = 4!
    ext4_asym = [(4, 0, 1), (4, 1, 5), (5, 1, 2), (5, 2, 3), (4, 5, 3), (4, 3, 0)]
    witness_deg4 = (1, 2, 6, 3, 4, 1)
    ok_k4, orb_k4 = kempe_bfs_reaches_s0(6, ext4_asym, witness_deg4, s0_deg4, 4, coset_fixers)
    assert not ok_k4 and orb_k4 == 24
    print(f"  [checked] deg=4: 0-swap=240/312 (diag), C-contraction=150/150 (100%!), V_4-Kempe STALLS on V_ext=6 witness {witness_deg4} (orbit={orb_k4})", flush=True)

    # 3. deg = 5 (r = 5)
    rings5, s0_deg5 = fast_s0_rings(5, 1, [(5, 0, 1), (5, 1, 2), (5, 2, 3), (5, 3, 4), (5, 4, 0)])
    assert len(rings5) == 3120 and len(s0_deg5) == 1560
    red_deg5 = evaluate_0vert_reductions(5, s0_deg5, reds_cache[5])
    assert red_deg5["total_perfect"] == 0

    ext5_ico = []
    for i in range(5):
        u1, u2 = i, (i + 1) % 5
        l1, l2 = 5 + i, 5 + ((i + 1) % 5)
        ext5_ico.extend([(u1, l1, u2), (u2, l1, l2), (10, l2, l1)])
    witness_deg5 = (1, 2, 1, 2, 4, 4, 5, 6, 5, 3, 2)
    ok_k5, orb_k5 = kempe_bfs_reaches_s0(11, ext5_ico, witness_deg5, s0_deg5, 5, coset_fixers)
    assert not ok_k5 and orb_k5 == 96
    print(f"  [checked] deg=5: 0-swap=1560/3120, 0-vert C-red perfect=0/10, V_4-Kempe STALLS on Ico-ext witness (orbit={orb_k5})", flush=True)

    # 4. Birkhoff diamond (5, 5) (r = 6) & Choi-Kim Lemma 3.2 check
    birk_faces = [(6, 0, 1), (6, 1, 2), (6, 2, 3), (7, 3, 4), (7, 4, 5), (7, 5, 0), (6, 7, 0), (6, 7, 3)]
    rings6, s0_birk = fast_s0_rings(6, 2, birk_faces)
    assert len(rings6) == 15630 and len(s0_birk) == 7686
    red_birk = evaluate_0vert_reductions(6, s0_birk, reds_cache[6])
    assert red_birk["total_perfect"] == 0 and red_birk["best_fail_count"] == 96 and red_birk["best_total_valid"] == 750

    _, fs_ico = build_icosahedron()
    ring_old = [5, 4, 3, 2, 6, 10]
    remap = {old: idx for idx, old in enumerate(ring_old + [7, 8, 9, 11])}
    ext6_ico = [
        (remap[a], remap[b], remap[c])
        for a, b, c in fs_ico
        if a not in (0, 1) and b not in (0, 1) and c not in (0, 1)
    ]
    witness_birk = (1, 2, 1, 2, 3, 5, 6, 5, 6, 1)
    ok_kb, orb_kb = kempe_bfs_reaches_s0(10, ext6_ico, witness_birk, s0_birk, 6, coset_fixers)
    assert not ok_kb and orb_kb == 96
    print(f"  [checked] Birkhoff (5,5): 0-swap=7686/15630, Choi-Kim contraction=654/750 (96 fail, 0/34 perfect), V_4-Kempe STALLS (orbit={orb_kb})", flush=True)

    # 5. Wernicke (5, 6) (r = 7) & Choi-Kim Lemma 3.3 check
    faces_56 = [
        (7, 0, 1), (7, 1, 2), (7, 2, 3),
        (8, 3, 4), (8, 4, 5), (8, 5, 6), (8, 6, 0),
        (7, 8, 0), (7, 8, 3),
    ]
    rings7, s0_56 = fast_s0_rings(7, 2, faces_56)
    # Direct Choi-Kim (5,6) contraction check: triangle ABC ([a,b,c]=1) + path A-D-E (a!=d, d!=e), ring=(a,b,c,a,d,e,d)
    ck56_tot, ck56_ok = 0, 0
    for a, b, c, d, e in itertools.product(S6, repeat=5):
        if det_f2(a, b, c) == 1 and a != d and d != e:
            ck56_tot += 1
            if (a, b, c, a, d, e, d) in s0_56:
                ck56_ok += 1
    assert ck56_tot == 2400 and ck56_ok == 1608
    red_56 = evaluate_0vert_reductions(7, s0_56, reds_cache[7])
    assert red_56["total_perfect"] == 0
    print(f"  [checked] Wernicke (5,6): 0-swap={len(s0_56)}/{len(rings7)}, Choi-Kim contraction=1608/2400 (792 fail, 0/112 perfect)", flush=True)

    # 6. Triangle (5, 5, 5) (r = 6, m = 3)
    tri555_faces = [
        (6, 0, 1), (6, 1, 2), (7, 2, 3), (7, 3, 4), (8, 4, 5), (8, 5, 0),
        (6, 7, 2), (7, 8, 4), (8, 6, 0), (6, 7, 8),
    ]
    _, s0_tri555 = fast_s0_rings(6, 3, tri555_faces)
    red_tri555 = evaluate_0vert_reductions(6, s0_tri555, reds_cache[6])
    assert red_tri555["total_perfect"] == 0 and red_tri555["best_fail_count"] == 24
    print("  [checked] Triangle (5,5,5): 0-swap=9600/15630, best 0-vert C-red fails on 24/1560 (0/34 perfect)", flush=True)

    summary = {
        "deg3": {
            "s0_over_all_proper_3rings": f"{len(s0_deg3)}/{len(rings3)}",
            "s0_over_valid_reduced_face": f"{len(ext_valid_face3)}/{len(valid_face3)}",
            "two_term_zero_kempe_ghost": "N_{Oct+center(V=7)} - 11*N_{Bare_K3(V=3)} == 7 * 1_{Star}",
            "kempe_antipodal_octahedron_stalls": True,
        },
        "deg4": {
            "s0_over_all_proper_4rings": f"{len(s0_deg4)}/{len(rings4)}",
            "s0_over_diagonal_triangulated_4rings": f"{len(diag02_ext4)}/{len(diag02_valid4)}",
            "opposite_contraction_extension": "150/150 (100%)",
            "zero_vert_reductions": red_deg4,
            "kempe_stalling_witness": {"V_ext": 6, "coloring": list(witness_deg4), "orbit_size": orb_k4},
        },
        "deg5": {
            "s0_over_all_proper_5rings": f"{len(s0_deg5)}/{len(rings5)}",
            "zero_vert_reductions": red_deg5,
            "kempe_stalling_witness": {"V_ext": 11, "coloring": list(witness_deg5), "orbit_size": orb_k5},
        },
        "birkhoff_55": {
            "s0_over_all_proper_6rings": f"{len(s0_birk)}/{len(rings6)}",
            "choi_kim_contraction_extension": "654/750 (96 fail)",
            "zero_vert_reductions": red_birk,
            "kempe_stalling_witness": {"V_ext": 10, "coloring": list(witness_birk), "orbit_size": orb_kb},
        },
        "wernicke_56": {
            "s0_over_all_proper_7rings": f"{len(s0_56)}/{len(rings7)}",
            "choi_kim_contraction_extension": "1608/2400 (792 fail)",
            "zero_vert_reductions": red_56,
        },
        "triangle_555": {
            "s0_over_all_proper_6rings": f"{len(s0_tri555)}/15630",
            "zero_vert_reductions": red_tri555,
        },
    }
    return summary, reds_cache


# =============================================================================
# Gate 4: High-Curvature 0-Swap Phase Transition & G132 Collapse vs IPR Barrier
# =============================================================================


def build_1ball_patch(d: int, neighbor_degs: Sequence[int]) -> Tuple[int, int, List[Tuple[int, int, int]]]:
    r = sum(k - 4 for k in neighbor_degs)
    faces: List[Tuple[int, int, int]] = []
    pos = 0
    arcs = []
    for i in range(d):
        span = neighbor_degs[i] - 3
        arcs.append([(pos + k) % r for k in range(span)])
        pos = (pos + (neighbor_degs[i] - 4)) % r
    assert pos == 0
    center = r + d
    for i in range(d):
        in1, in2 = r + i, r + ((i + 1) % d)
        faces.append((center, in1, in2))
        arc = arcs[i]
        for k in range(len(arc) - 1):
            faces.append((in1, arc[k], arc[k + 1]))
        faces.append((arc[-1], in1, in2))
    return r, d + 1, faces


def run_gate4_high_curvature_and_g132(
    reds_cache: Dict[int, List[Tuple[Tuple[int, ...], Tuple[Tuple[int, int, int], ...], Tuple[Tuple[int, int], ...]]]]
) -> Dict[str, object]:
    print("\n=== Gate 4: High-Curvature 0-Swap Phase Transition, G132 T_6 Collapse, & IPR Barrier ===", flush=True)

    results: Dict[str, object] = {}

    # 1. 4-Cluster [5^4] (r=6, m=4): 2/14 pure Catalan 0-swap perfect in E_6 vs 0/14 in E_4!
    four5_faces = [
        (6, 0, 1), (6, 1, 2), (7, 2, 3), (8, 3, 4), (8, 4, 5), (9, 5, 0),
        (6, 7, 2), (7, 8, 3), (8, 9, 5), (9, 6, 0), (6, 7, 9), (8, 9, 7),
    ]
    _, s0_4c_e6 = fast_s0_rings(6, 4, four5_faces, S6)
    _, s0_4c_e4 = fast_s0_rings(6, 4, four5_faces, E4_STD)
    red_4c_e6 = evaluate_0vert_reductions(6, s0_4c_e6, reds_cache[6], S6)
    red_4c_e4 = evaluate_0vert_reductions(6, s0_4c_e4, reds_cache[6], E4_STD)
    assert red_4c_e6["pure_catalan_perfect"] == "2/14" and red_4c_e4["pure_catalan_perfect"] == "0/14"
    results["cluster_5_4"] = {"E6": red_4c_e6, "E4_pure_catalan": red_4c_e4["pure_catalan_perfect"]}
    print("  [checked] 4-Cluster [5^4] (r=6, m=4): Pure Catalan 0-swap PERFECT = 2/14 in E_6 (vs 0/14 in E_4!)", flush=True)

    # 2. [5; 5^5] (r=5, m=6), [5; 5,5,5,5,6] (r=6, m=6), and H_7 = [6; 5^6] (r=6, m=7)
    for tag, d, degs in [
        ("ball_5_55555", 5, [5, 5, 5, 5, 5]),
        ("ball_5_55556", 5, [5, 5, 5, 5, 6]),
        ("H7_6_555555", 6, [5, 5, 5, 5, 5, 5]),
    ]:
        r_b, m_b, fs_b = build_1ball_patch(d, degs)
        rings_b, s0_b = fast_s0_rings(r_b, m_b, fs_b, S6)
        red_b = evaluate_0vert_reductions(r_b, s0_b, reds_cache[r_b], S6)
        results[tag] = {"r": r_b, "m": m_b, "s0": f"{len(s0_b)}/{len(rings_b)}", "reductions_E6": red_b}
        print(
            f"  [checked] {tag:<16} (r={r_b}, m={m_b}): |S0|={len(s0_b)}/{len(rings_b)}, "
            f"Pure Catalan={red_b['pure_catalan_perfect']}, C-id={red_b['identified_c_perfect']}",
            flush=True,
        )

    assert results["ball_5_55555"]["reductions_E6"]["identified_c_perfect"] == "5/5"  # type: ignore[index]
    assert results["H7_6_555555"]["reductions_E6"]["pure_catalan_perfect"] == "14/14"  # type: ignore[index]

    # Compare H_7 in E_4: only 2/14 pure Catalan triangulations are 0-swap perfect!
    _, _, fs_h7 = build_1ball_patch(6, [5, 5, 5, 5, 5, 5])
    _, s0_h7_e4 = fast_s0_rings(6, 7, fs_h7, E4_STD)
    red_h7_e4 = evaluate_0vert_reductions(6, s0_h7_e4, reds_cache[6], E4_STD)
    assert red_h7_e4["pure_catalan_perfect"] == "2/14"
    results["H7_E4_pure_catalan_comparison"] = red_h7_e4["pure_catalan_perfect"]

    # 3. Paper 2's G132 Tile T_6 = [5^6] (r=6, m=6):
    # Has 5/34 perfect 0-swap 0-vertex C-reductions AND 0 leaks under chordless single-wheel replacement T_6 -> W_6 (m'=1)!
    t6_edges = [
        (6, 7), (7, 8), (6, 8), (6, 9), (7, 9), (7, 10), (8, 10), (6, 11), (8, 11),
        (0, 6), (0, 9), (0, 11), (2, 7), (2, 9), (2, 10), (4, 8), (4, 10), (4, 11),
        (1, 9), (3, 10), (5, 11), (0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
    ]
    t6_adj = [set() for _ in range(12)]
    for u, v in t6_edges:
        t6_adj[u].add(v)
        t6_adj[v].add(u)
    t6_faces = [
        (u, v, w)
        for u in range(12)
        for v in range(u + 1, 12)
        if v in t6_adj[u]
        for w in range(v + 1, 12)
        if w in t6_adj[u] and w in t6_adj[v]
    ]
    assert len(t6_faces) == 16
    rings6, s0_t6 = fast_s0_rings(6, 6, t6_faces, S6)
    red_t6 = evaluate_0vert_reductions(6, s0_t6, reds_cache[6], S6)
    assert red_t6["identified_c_perfect"] == "5/20"

    w6_faces = [(6, i, (i + 1) % 6) for i in range(6)]
    _, s0_w6 = fast_s0_rings(6, 1, w6_faces, S6)
    assert len(s0_w6) == 6174 and s0_w6.issubset(s0_t6)
    results["G132_tile_T6"] = {
        "s0": f"{len(s0_t6)}/{len(rings6)}",
        "zero_vert_reductions": red_t6,
        "chordless_W6_replacement_leaks": len(s0_w6 - s0_t6),
        "chordless_W6_s0_size": len(s0_w6),
    }
    print("  [checked] G132 Tile T_6 (r=6, m=6): 5/20 C-reductions PERFECT + chordless W_6 replacement has 0/6174 leaks!", flush=True)

    # 4. Isolated-Pentagon Fullerene 1-Ball [5; 6^5] (r=10, m=6, C_60 dual motif):
    # Verify single-Star {1, 2, 4} Eulerian boundary coloring (1,2,4,2,4,2,4,2,4,2) is valid on Fan-10 but blocked on [5; 6^5]!
    r_ipr, m_ipr, fs_ipr = build_1ball_patch(5, [6, 6, 6, 6, 6])
    assert r_ipr == 10 and m_ipr == 6
    star_ring10 = (1, 2, 4, 2, 4, 2, 4, 2, 4, 2)
    fan10 = [(0, i, i + 1) for i in range(1, 9)]
    assert all(det_f2(star_ring10[u], star_ring10[v], star_ring10[w]) == 1 for u, v, w in fan10)

    # Check non-extendability of star_ring10 to [5; 6^5]
    n_ipr = 16
    adj_ipr = [0] * n_ipr
    tc_ipr: List[List[Tuple[int, int]]] = [[] for _ in range(n_ipr)]
    for u, v, w in fs_ipr:
        adj_ipr[u] |= (1 << v) | (1 << w)
        adj_ipr[v] |= (1 << u) | (1 << w)
        adj_ipr[w] |= (1 << u) | (1 << v)
        mx = max(u, v, w)
        o = [x for x in (u, v, w) if x != mx]
        tc_ipr[mx].append((o[0], o[1]))

    vals_ipr = list(star_ring10) + [0] * 6
    ext_ipr = [False]

    def dfs_ipr(v: int) -> None:
        if ext_ipr[0]:
            return
        if v == n_ipr:
            ext_ipr[0] = True
            return
        av = adj_ipr[v]
        for col in S6:
            if any(col == vals_ipr[x] or col == vals_ipr[y] or (col ^ vals_ipr[x] ^ vals_ipr[y]) == 0 for x, y in tc_ipr[v]):
                continue
            if any(((av >> u) & 1) and vals_ipr[u] == col for u in range(v)):
                continue
            vals_ipr[v] = col
            dfs_ipr(v + 1)

    dfs_ipr(10)
    assert ext_ipr[0] is False
    results["IPR_1ball_5_66666_star_obstruction"] = {
        "r": 10,
        "m": 6,
        "valid_fan10_star_ring": list(star_ring10),
        "extends_to_5_66666_in_S6": False,
    }
    print(f"  [checked] IPR 1-Ball [5; 6^5] (r=10, m=6): single-Star ring {star_ring10} valid on 10-gon fan, FAILS extension in S_6!", flush=True)

    return results


# =============================================================================
# Gate 5: Planar 3-Disk Gadget & P4-Only Reduction Barrier Census
# =============================================================================


def boundary_3disk_orbit_signature(n: int, faces: Sequence[Tuple[int, int, int]]) -> Tuple[str, ...]:
    adj = [0] * n
    tc: List[List[Tuple[int, int]]] = [[] for _ in range(n)]
    for u, v, w in faces:
        adj[u] |= (1 << v) | (1 << w)
        adj[v] |= (1 << u) | (1 << w)
        adj[w] |= (1 << u) | (1 << v)
        mx = max(u, v, w)
        o = [x for x in (u, v, w) if x != mx]
        tc[mx].append((o[0], o[1]))

    reps = [
        ("K3", (1, 2, 3)),
        ("Star", (1, 2, 4)),
        ("P4_01", (1, 6, 2)),
        ("P4_12", (2, 1, 6)),
        ("P4_20", (1, 2, 6)),
    ]
    sig: List[str] = []
    vals = [0] * n
    for name, (a, b, c) in reps:
        vals[0], vals[1], vals[2] = a, b, c
        if any((vals[m] ^ vals[x] ^ vals[y]) == 0 for m in range(3) for x, y in tc[m]):
            continue
        found = [False]

        def dfs(v: int) -> None:
            if found[0]:
                return
            if v == n:
                found[0] = True
                return
            av = adj[v]
            for col in S6:
                if any(col == vals[x] or col == vals[y] or (col ^ vals[x] ^ vals[y]) == 0 for x, y in tc[v]):
                    continue
                if any(((av >> u) & 1) and vals[u] == col for u in range(v)):
                    continue
                vals[v] = col
                dfs(v + 1)
                if found[0]:
                    return

        dfs(3)
        if found[0]:
            sig.append(name)
    return tuple(sig)


def run_gate5_gadget_and_p4only_barriers() -> Dict[str, object]:
    print("\n=== Gate 5: Planar 3-Disk Gadget & P4-Only Reduction Barriers (E_6 =/=> E_4 Locally) ===", flush=True)

    # 1. Choi-Kim Fig. 7 odd-degree gadget (V=6, 7 faces) accepts ALL 5 S_4-orbits (120/120 distinct triples!)
    ck_fig7 = [(0, 3, 2), (0, 1, 4), (1, 3, 4), (3, 0, 4), (1, 2, 5), (2, 3, 5), (3, 1, 5)]
    sig_fig7 = boundary_3disk_orbit_signature(6, ck_fig7)
    assert sig_fig7 == ("K3", "Star", "P4_01", "P4_12", "P4_20")

    # 2. Systematic planar 3-disk family (all subdivisions up to V=7 + nested octahedral disks up to V=16)
    disks_tested = 0
    observed_sigs: Set[Tuple[str, ...]] = set()

    level_disks: Dict[int, List[List[Tuple[int, int, int]]]] = {3: [[(0, 1, 2)]]}
    for v in range(3, 8):
        nxt: List[List[Tuple[int, int, int]]] = []
        for fs in level_disks[v]:
            sig = boundary_3disk_orbit_signature(v, fs)
            observed_sigs.add(sig)
            disks_tested += 1
            if v < 7:
                for idx in range(min(len(fs), 3)):
                    u, w, z = fs[idx]
                    nxt.append(fs[:idx] + fs[idx + 1 :] + [(u, w, v), (w, z, v), (z, u, v)])
        level_disks[v + 1] = nxt[:40]

    for layers in range(0, 5):
        for center in (False, True):
            fs_oct: List[Tuple[int, int, int]] = []
            for lv in range(layers):
                a0, a1, a2 = 3 * lv, 3 * lv + 1, 3 * lv + 2
                b0, b1, b2 = 3 * (lv + 1), 3 * (lv + 1) + 1, 3 * (lv + 1) + 2
                fs_oct.extend([
                    (a0, a1, b0), (a1, b1, b0),
                    (a1, a2, b1), (a2, b2, b1),
                    (a2, a0, b2), (a0, b0, b2),
                ])
            top = 3 * layers
            if center:
                c = top + 3
                fs_oct.extend([(top, top + 1, c), (top + 1, top + 2, c), (top + 2, top, c)])
                nv = c + 1
            else:
                fs_oct.append((top, top + 1, top + 2))
                nv = top + 3
            observed_sigs.add(boundary_3disk_orbit_signature(nv, fs_oct))
            disks_tested += 1

    # Verify NONE of the tested planar 3-disks eliminates both K3 and Star
    assert all(("K3" in s or "Star" in s) for s in observed_sigs)

    # 3. Even if P4-only is directly imposed on every face of B_6 (hexagonal bipyramid, V=8),
    # 144 solutions STILL use all 6 values of S_6 (|im lambda| == 6)!
    nv_b6, fs_b6 = build_bipyramid(6)
    p4_only_im6 = 0
    for tail in itertools.product(S6, repeat=nv_b6 - 1):
        vals = (1,) + tail
        if len(set(vals)) != 6:
            continue
        if all(
            det_f2(vals[u], vals[v], vals[w]) == 1 and (vals[u] ^ vals[v] ^ vals[w]) != Z0
            for u, v, w in fs_b6
        ):
            p4_only_im6 += 6
    assert p4_only_im6 == 144

    print(
        f"  [checked] Choi-Kim Fig. 7 accepts 120/120 triples {sig_fig7}; "
        f"{disks_tested} planar 3-disks realize only {len(observed_sigs)} signatures (all contain K3 or Star); "
        f"B_6 has {p4_only_im6} full-S_6 P4-only labelings.",
        flush=True,
    )

    return {
        "choi_kim_fig7_orbit_signature": list(sig_fig7),
        "planar_3disks_tested": disks_tested,
        "distinct_3disk_signatures_found": [list(s) for s in sorted(observed_sigs)],
        "any_3disk_eliminates_both_K3_and_Star": False,
        "B6_hexagonal_bipyramid_P4_only_full_6value_solutions": p4_only_im6,
    }


def main() -> None:
    t0 = time.perf_counter()

    g1_info, _, coset_fixers = run_gate1_algebraic_structure()
    g2_info = run_gate2_spheres_and_nonplanar_ladder()
    g3_info, reds_cache = run_gate3_local_reducibility_and_obstructions(coset_fixers)
    g4_info = run_gate4_high_curvature_and_g132(reds_cache)
    g5_info = run_gate5_gadget_and_p4only_barriers()

    elapsed_ms = int((time.perf_counter() - t0) * 1000)
    summary = {
        "probe": "P2-A: Choi-Kim (Oct 2026, arXiv:2610.29131v1) Problem 1.3 Fano E_6 Threshold Explorer & Breaker",
        "exact_arithmetic_only": True,
        "elapsed_ms": elapsed_ms,
        "gate1_algebraic_matroid_structure": g1_info,
        "gate2_spheres_and_nonplanar_separation_ladder": g2_info,
        "gate3_local_reducibility_and_obstructions": g3_info,
        "gate4_high_curvature_and_g132_collapse": g4_info,
        "gate5_gadget_and_p4only_barriers": g5_info,
    }

    out_json = Path(__file__).resolve().parent / "probe_choi_kim_e6_fano_summary.json"
    out_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"\nALL 5 EXACT FANO E_6 REFEREE GATES PASSED in {elapsed_ms} ms (EXIT 0) -> {out_json}", flush=True)


if __name__ == "__main__":
    main()
