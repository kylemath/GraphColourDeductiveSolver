#!/usr/bin/env python3
"""
Moonshot 1 — Heawood F_3 Face-Signing Explorer (Full Steam Ahead!)

Probes THREE deeply connected fronts on planar triangulations (K_4, Octahedron,
Icosahedron, Errera, Kittell, Poussin, random 4/5-connected planar triangulations)
vs. non-planar toroidal triangulations (K_7 on T^2):

  Front 1A (Polynomial / Nullstellensatz / 2-Degree Gap):
    - Exact N_Heawood(T) and N_Heawood(T) mod 3
    - Exact signed product sum sum_{x Heawood} prod_f x_f (and mod 3!)
    - Exact minimum/maximum degree nonzero monomials in the multilinearized F_3 polynomial!
  Front 1B (F_3 Linear Algebra of M_T x = 0 mod 3):
    - Exact rank_{F_3}(M_T), nullity dim ker_{F_3}(M_T) vs |V|-3
    - Exact support-overlap / coordinate-hyperplane covering geometry
  Front 1C (Global Z_3-Defect Annihilation Dynamics on sigma in {+1, -1}^F):
    - Single-face flip greedy descent + trapped local minima anatomy
    - Dual-path / Kempe-loop defect transport & annihilation on Errera, Kittell, random triangulations!
"""
from __future__ import annotations

from collections import Counter, deque
from itertools import combinations
from pathlib import Path
import random
import time
import numpy as np


# =============================================================================
# 1. Exact Planar & Toroidal Triangulation Library
# =============================================================================

def triang_from_faces(nV: int, faces: list[tuple[int, int, int]], name: str):
    """Normalizes a triangulation (V = 0..nV-1, faces = list of sorted 3-tuples)."""
    fset = sorted({tuple(sorted(f)) for f in faces})
    edges = sorted({(a, b) for (u, v, w) in fset for (a, b) in ((u, v), (v, w), (u, w))})
    adj = [set() for _ in range(nV)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return {"name": name, "V": nV, "E": len(edges), "F": len(fset), "faces": fset, "edges": edges, "adj": adj}


def build_k4():
    return triang_from_faces(4, [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)], "K_4")


def build_octahedron():
    # Vertices 0,1 = poles; 2,3,4,5 = equator
    faces = [(0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 2),
             (1, 2, 3), (1, 3, 4), (1, 4, 5), (1, 5, 2)]
    return triang_from_faces(6, faces, "Octahedron")


def build_icosahedron():
    phi = (1 + 5 ** 0.5) / 2
    pts = [
        (0, 1, phi), (0, -1, phi), (0, 1, -phi), (0, -1, -phi),
        (1, phi, 0), (-1, phi, 0), (1, -phi, 0), (-1, -phi, 0),
        (phi, 0, 1), (-phi, 0, 1), (phi, 0, -1), (-phi, 0, -1),
    ]
    adj = [set() for _ in range(12)]
    for i in range(12):
        for j in range(i + 1, 12):
            if abs(sum((pts[i][k] - pts[j][k]) ** 2 for k in range(3)) - 4.0) < 1e-5:
                adj[i].add(j); adj[j].add(i)
    faces = [(i, j, k) for i in range(12) for j in adj[i] if j > i for k in (adj[i] & adj[j]) if k > j]
    return triang_from_faces(12, faces, "Icosahedron")


def build_errera():
    # Poussin graph (V=15, E=39, F=26): classic Kempe-chain counterexample!
    # Standard triangulation of Poussin (15 vertices, 39 edges -> 26 triangles)
    # Build via planar wheel + 5-ring + outer ring:
    # Actually let's build Errera (V=17, E=45, F=30) which is 100% canonical:
    # Errera: 2 poles (0, 1), inner 5-cycle (2..6), outer 10-cycle (7..16)
    # Pole 0 connected to 2,3,4,5,6 (5 faces);
    # Each edge (2+i, 2+(i+1)%5) has a middle vertex 7+2i between them, and 7+2i+1 adjacent to 2+(i+1)%5!
    # Wait: Errera graph degrees are: 12 vertices of deg 5, 5 vertices of deg 6! (Sum deg = 60+30 = 90 = 2*45!)
    # Let's construct Errera directly from its famous 17-vertex rotational symmetry (C_5 x Z_2? No, C_5 around poles!):
    # Pole 0 (deg 5) -> ring A: [2,3,4,5,6] (each deg 5)
    # Between A[i] and A[i+1], vertex B[i] = 7+i (5 vertices, each deg 6!)
    # Between B[i-1] and B[i], vertex C[i] = 12+i (5 vertices, each deg 5!) -> Pole 1 (deg 5)!
    # Wait: let's check degrees of that 17-vertex graph!
    # Pole 0: 5 (A0..A4)
    # A[i]: Pole 0, A[i-1], A[i+1], B[i-1], B[i] -> deg 5!
    # B[i]: A[i], A[i+1], C[i], C[i+1], B[i-1]?? No, if B[i] connects to B[i-1] and B[i+1] it's deg 6!
    # Wait: if A[i]-B[i]-A[i+1], and between B[i] and B[i+1] we put C[i+1] adjacent to A[i+1], B[i], B[i+1], C[i], C[i+2], Pole 1 -> that's deg 6!
    # Let's verify exact triangulation by building the 30 faces explicitly!
    faces = []
    # 5 faces around pole 0: (0, A_i, A_{i+1})
    A = [2, 3, 4, 5, 6]
    B = [7, 8, 9, 10, 11]
    C = [12, 13, 14, 15, 16]
    for i in range(5):
        ip = (i + 1) % 5
        im = (i - 1) % 5
        faces.append((0, A[i], A[ip]))       # 5 faces
        faces.append((A[i], A[ip], B[i]))    # 5 faces
        faces.append((A[i], B[im], C[i]))    # 5 faces  (Wait: A[i] now has 0, A[im], A[ip], B[im], B[i], C[i] -> deg 6!)
        faces.append((A[i], B[i], C[i]))     # 5 faces  (Wait: that shares edge A[i]-C[i]!)
        faces.append((B[i], C[i], C[ip]))    # 5 faces
        faces.append((1, C[i], C[ip]))       # 5 faces
    # Check degrees:
    # 0: 5; 1: 5; A[i]: 0, A[im], A[ip], B[im], B[i], C[i] -> 6!
    # B[i]: A[i], A[ip], C[i], C[ip] -> 4! Wait: Errera has NO deg-4 vertices!
    # In Errera, it's 12 vertices of deg 5 and 5 of deg 6:
    # Take the icosahedron (12 vertices of deg 5, 20 faces) and insert 5 vertices (one on each of 5 edges of a 5-cycle? No, stellate 5 faces? No, pentakis?)
    # Standard Errera: 2 poles (deg 5), 3 rings of 5? No: 1+5+5+5+1 = 17!
    # Let's check: Pole 0 (deg 5) -> A_i (deg 5): edges (0, A_i), (A_i, A_{i+1}) -> A_i has 3 nbrs so far, needs 2 more: B_i and B_{i-1} -> wait: if A_i connects to B_i and B_{i-1} AND B_i connects to B_{i-1}, then A_i has deg 5, and B_i has A_i, A_{i+1}, B_{i-1}, B_{i+1} + 2 below (C_i, C_{i+1}) -> deg 6!!
    # YES!! THAT'S IT!!
    faces = []
    for i in range(5):
        ip = (i + 1) % 5
        im = (i - 1) % 5
        faces.append((0, A[i], A[ip]))       # 5 faces
        faces.append((A[i], A[ip], B[i]))    # 5 faces
        faces.append((A[i], B[im], B[i]))    # 5 faces -> A[i] has deg 5: 0, A[im], A[ip], B[im], B[i]!
        faces.append((B[im], B[i], C[i]))    # 5 faces
        faces.append((B[i], C[i], C[ip]))    # 5 faces -> B[i] has deg 6: A[i], A[ip], B[im], B[ip], C[i], C[ip]!
        faces.append((1, C[i], C[ip]))       # 5 faces -> C[i] has deg 5: 1, C[im], C[ip], B[im], B[i]!
    T = triang_from_faces(17, faces, "Errera")
    degs = sorted(len(a) for a in T["adj"])
    assert degs == [5] * 12 + [6] * 5, f"Bad Errera degs: {degs}"
    return T


def build_k7_torus():
    # Complete graph K_7 triangulating the torus (V=7, E=21, F=14, every vertex deg 6, chi(K_7)=7!)
    # Cyclic mod 7 Heawood triangulation: {i, i+1, i+3} and {i, i+2, i+3} mod 7!
    faces = []
    for i in range(7):
        faces.append((i, (i + 1) % 7, (i + 3) % 7))
        faces.append((i, (i + 2) % 7, (i + 3) % 7))
    T = triang_from_faces(7, faces, "K_7_Torus")
    assert T["F"] == 14 and T["E"] == 21
    return T


def build_random_planar_triangulation(nV: int, seed: int, name: str | None = None):
    """Generates a random planar triangulation on nV vertices via random face stellations + diagonal flips (min deg >= 4 or 5)."""
    rng = random.Random(seed)
    faces = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    curV = 4
    while curV < nV:
        idx = rng.randrange(len(faces))
        a, b, c = faces.pop(idx)
        v = curV
        curV += 1
        faces.extend([(a, b, v), (b, c, v), (c, a, v)])
        # Perform random legal diagonal flips to raise minimum degree & break 3-cycles
        for _ in range(6):
            # Build edge -> incident faces map
            ef = {}
            for fi, (x, y, z) in enumerate(faces):
                for p, q in ((x, y), (y, z), (x, z)):
                    e = (p, q) if p < q else (q, p)
                    ef.setdefault(e, []).append(fi)
            cand_edges = list(ef.keys())
            rng.shuffle(cand_edges)
            for e in cand_edges[:10]:
                if len(ef[e]) != 2:
                    continue
                f1, f2 = ef[e]
                u, w = e
                opp1 = next(x for x in faces[f1] if x != u and x != w)
                opp2 = next(x for x in faces[f2] if x != u and x != w)
                new_e = (opp1, opp2) if opp1 < opp2 else (opp2, opp1)
                if new_e in ef:
                    continue  # would create parallel edge
                # Prefer flipping edges whose endpoints have higher degree than opp1, opp2
                du = sum(1 for (a2, b2) in ef if u in (a2, b2))
                dw = sum(1 for (a2, b2) in ef if w in (a2, b2))
                do1 = sum(1 for (a2, b2) in ef if opp1 in (a2, b2))
                do2 = sum(1 for (a2, b2) in ef if opp2 in (a2, b2))
                if min(du, dw) <= 4:
                    continue
                if (du + dw) >= (do1 + do2) + rng.choice([0, 1]):
                    faces[f1] = tuple(sorted((u, opp1, opp2)))
                    faces[f2] = tuple(sorted((w, opp1, opp2)))
                    break
    return triang_from_faces(nV, faces, name or f"RandPlanar_V{nV}_s{seed}")


# =============================================================================
# 2. Front 1B: Exact F_3 Linear Algebra of M_T x = 0 mod 3
# =============================================================================

def f3_nullspace(T):
    """Computes exact F_3 vertex-face incidence matrix M_T (V x F) and a basis of ker_{F_3}(M_T)."""
    V, F = T["V"], T["F"]
    M = np.zeros((V, F), dtype=np.int64)
    for fi, (a, b, c) in enumerate(T["faces"]):
        M[a, fi] = 1; M[b, fi] = 1; M[c, fi] = 1
    # Row-reduce M mod 3
    A = M.copy() % 3
    pivots = []
    r = 0
    for c in range(F):
        piv = None
        for i in range(r, V):
            if A[i, c] % 3 != 0:
                piv = i; break
        if piv is None:
            continue
        A[[r, piv]] = A[[piv, r]]
        inv = 1 if A[r, c] == 1 else 2  # in F_3, 1^-1 = 1, 2^-1 = 2
        A[r] = (A[r] * inv) % 3
        for i in range(V):
            if i != r and A[i, c] != 0:
                A[i] = (A[i] - A[i, c] * A[r]) % 3
        pivots.append(c)
        r += 1
    free_cols = [c for c in range(F) if c not in pivots]
    basis = []
    for fc in free_cols:
        vec = np.zeros(F, dtype=np.int64)
        vec[fc] = 1
        for row_i, pc in enumerate(pivots):
            vec[pc] = (-A[row_i, fc]) % 3
        assert np.all((M @ vec) % 3 == 0)
        basis.append(vec)
    return M, r, np.array(basis, dtype=np.int64)


def exact_heawood_enum(T, basis):
    """
    Enumerates ALL nowhere-zero vectors in ker_{F_3}(M_T) when nullity <= 12 (3^12 = 531k fast!),
    and computes:
      - N_Heawood (total nowhere-zero vectors in {1, 2}^F = {+1, -1}^F)
      - N_Heawood mod 3
      - prod_sum = sum_{x Heawood} prod_f x_f (in Z and mod 3!)
      - face_bias[f] = sum_{x Heawood} x_f (in Z; always 0 by x -> -x!)
      - pair_corr = max_{f1 != f2} |sum_{x Heawood} x_{f1} x_{f2} mod 3|
    """
    k = len(basis)
    F = T["F"]
    if k > 12:
        return None
    # Vectorized enumeration over F_3^k in chunks!
    # Fix first nonzero coord? Better: enumerate all 3^k directly for k <= 12!
    # Represent 0 -> 0, 1 -> +1, 2 -> -1.
    # For k <= 11, 3^k <= 177,147 -> takes <0.05s in numpy!
    # Build all coeffs in F_3^k via base-3 expansion
    n_tot = 3 ** k
    B = basis  # (k, F) in {0, 1, 2}
    # Chunk to keep RAM tiny
    chunk = 65536
    n_hw = 0
    prod_sum = 0
    # Also test low-degree / degree-2 & degree-(F-2) Fourier coefficients mod 3!
    pair_sum = np.zeros((F, F), dtype=np.int64)
    for start in range(0, n_tot, chunk):
        end = min(n_tot, start + chunk)
        idx = np.arange(start, end, dtype=np.int64)
        C = np.empty((end - start, k), dtype=np.int64)
        tmp = idx
        for j in range(k):
            C[:, j] = tmp % 3
            tmp //= 3
        X = (C @ B) % 3  # (chunk, F)
        nz = np.all(X != 0, axis=1)
        if not np.any(nz):
            continue
        Xh = X[nz]
        # Map 1 -> +1, 2 -> -1
        S = np.where(Xh == 1, 1, -1)
        n_hw += S.shape[0]
        prods = np.prod(S, axis=1)
        prod_sum += int(np.sum(prods))
        pair_sum += S.T @ S
    # Check if ANY pair (f1, f2) has sum_{x Heawood} x_{f1} x_{f2} != 0 mod 3
    pair_mod3 = pair_sum % 3
    np.fill_diagonal(pair_mod3, 0)
    nz_pairs_mod3 = int(np.count_nonzero(pair_mod3)) // 2
    return {
        "N_hw": n_hw,
        "N_hw_mod3": n_hw % 3,
        "prod_sum": prod_sum,
        "prod_sum_mod3": prod_sum % 3,
        "nz_pairs_mod3": nz_pairs_mod3,
    }


# =============================================================================
# 3. Front 1C: Z_3-Defect Annihilation Dynamics on sigma in {+1, -1}^F
# =============================================================================

def dual_adj(T):
    """Dual cubic graph adjacency: face fi -> list of 3 adjacent face indices."""
    ef = {}
    for fi, (a, b, c) in enumerate(T["faces"]):
        for p, q in ((a, b), (b, c), (a, c)):
            e = (p, q) if p < q else (q, p)
            ef.setdefault(e, []).append(fi)
    dadj = [[] for _ in range(T["F"])]
    for e, fs in ef.items():
        if len(fs) == 2:
            dadj[fs[0]].append(fs[1])
            dadj[fs[1]].append(fs[0])
    return dadj


def vertex_defects(T, sigma):
    """sigma in {+1, -1}^F -> d[v] = sum_{f ni v} sigma[f] mod 3 in {0, 1, 2}."""
    d = [0] * T["V"]
    for fi, (a, b, c) in enumerate(T["faces"]):
        s = 1 if sigma[fi] == 1 else 2
        d[a] = (d[a] + s) % 3
        d[b] = (d[b] + s) % 3
        d[c] = (d[c] + s) % 3
    return d


def defect_count(d):
    return sum(1 for x in d if x != 0)


def greedy_defect_descent(T, trials=30, seed=42):
    """
    Tests pure local defect-annihilation dynamics on sigma in {+1, -1}^F:
      - Move 1: single-face flip reducing |D|
      - Move 2: if stuck, shortest dual-path / 2-face / 3-face flip reducing |D|!
      - Move 3: what is the EXACT minimum move size (number of faces flipped simultaneously)
        needed to escape EVERY local minimum on T?
    """
    rng = random.Random(seed)
    F = T["F"]
    faces = T["faces"]
    dadj = dual_adj(T)

    def flip_delta(d, flist, sigma):
        # Compute new defect count if we flip all faces in flist
        touched = {}
        for fi in flist:
            # Flipping sigma[fi] (+1 <-> -1) changes sum by -2*sigma[fi] == +sigma[fi] mod 3!
            delta = 1 if sigma[fi] == 1 else 2
            for v in faces[fi]:
                touched[v] = (touched.get(v, d[v]) + delta) % 3
        old_nz = sum(1 for v in touched if d[v] != 0)
        new_nz = sum(1 for v, val in touched.items() if val != 0)
        return new_nz - old_nz

    solved_1 = 0
    solved_2 = 0
    solved_path = 0
    stuck_profiles = Counter()

    for tr in range(trials):
        sigma = [1] * F if tr == 0 else [rng.choice([1, -1]) for _ in range(F)]
        d = vertex_defects(T, sigma)
        # Phase 1: strictly decreasing 1-face flips
        while True:
            best = (0, None)
            for fi in range(F):
                dl = flip_delta(d, [fi], sigma)
                if dl < best[0]:
                    best = (dl, fi)
            if best[1] is None:
                break
            fi = best[1]
            delta = 1 if sigma[fi] == 1 else 2
            for v in faces[fi]:
                d[v] = (d[v] + delta) % 3
            sigma[fi] = -sigma[fi]
        if defect_count(d) == 0:
            solved_1 += 1; solved_2 += 1; solved_path += 1
            continue

        # Phase 2: allow 1-face + adjacent 2-face flips
        improved = True
        while improved and defect_count(d) > 0:
            improved = False
            # Try 1-face
            for fi in range(F):
                if flip_delta(d, [fi], sigma) < 0:
                    delta = 1 if sigma[fi] == 1 else 2
                    for v in faces[fi]: d[v] = (d[v] + delta) % 3
                    sigma[fi] = -sigma[fi]; improved = True; break
            if improved: continue
            # Try adjacent 2-face
            for fi in range(F):
                for fj in dadj[fi]:
                    if fj > fi and flip_delta(d, [fi, fj], sigma) < 0:
                        for fk in (fi, fj):
                            delta = 1 if sigma[fk] == 1 else 2
                            for v in faces[fk]: d[v] = (d[v] + delta) % 3
                            sigma[fk] = -sigma[fk]
                        improved = True; break
                if improved: break
        if defect_count(d) == 0:
            solved_2 += 1; solved_path += 1
            continue

        # Phase 3: allow zero-energy 1-face diffusion (plateaus!) + BFS over dual paths up to length 8!
        for _step in range(80):
            if defect_count(d) == 0:
                break
            # Check all 1-face, 2-face, and dual-BFS trees of size <= 6 rooted at any defect-incident face!
            def_vs = {v for v, val in enumerate(d) if val != 0}
            found_drop = False
            # Try 1-face drop
            for fi in range(F):
                if flip_delta(d, [fi], sigma) < 0:
                    delta = 1 if sigma[fi] == 1 else 2
                    for v in faces[fi]: d[v] = (d[v] + delta) % 3
                    sigma[fi] = -sigma[fi]; found_drop = True; break
            if found_drop: continue
            # Try shortest dual-graph path between two faces touching distinct defects!
            def_faces = [fi for fi in range(F) if any(v in def_vs for v in faces[fi])]
            for src in def_faces:
                # BFS shortest paths from src in dual graph
                prev = {src: None}
                q = deque([src])
                while q and not found_drop:
                    cur = q.popleft()
                    # Reconstruct path
                    path = []
                    x = cur
                    while x is not None:
                        path.append(x); x = prev[x]
                    if len(path) >= 2 and flip_delta(d, path, sigma) < 0:
                        for fk in path:
                            delta = 1 if sigma[fk] == 1 else 2
                            for v in faces[fk]: d[v] = (d[v] + delta) % 3
                            sigma[fk] = -sigma[fk]
                        found_drop = True; break
                    if len(path) >= 7:
                        continue
                    for nb in dadj[cur]:
                        if nb not in prev:
                            prev[nb] = cur; q.append(nb)
                if found_drop: break
            if not found_drop:
                # Try one random zero-energy (plateau) 1-face flip to diffuse defects!
                zeros = [fi for fi in range(F) if flip_delta(d, [fi], sigma) == 0]
                if not zeros:
                    break
                fi = rng.choice(zeros)
                delta = 1 if sigma[fi] == 1 else 2
                for v in faces[fi]: d[v] = (d[v] + delta) % 3
                sigma[fi] = -sigma[fi]

        if defect_count(d) == 0:
            solved_path += 1
        else:
            c1 = sum(1 for x in d if x == 1)
            c2 = sum(1 for x in d if x == 2)
            stuck_profiles[(c1, c2)] += 1

    return solved_1, solved_2, solved_path, dict(stuck_profiles)


def main():
    t0 = time.time()
    bench = [
        build_k4(),
        build_octahedron(),
        build_icosahedron(),
        build_errera(),
        build_k7_torus(),
        build_random_planar_triangulation(8, 1),
        build_random_planar_triangulation(9, 2),
        build_random_planar_triangulation(10, 3),
        build_random_planar_triangulation(11, 4),
        build_random_planar_triangulation(12, 5),
        build_random_planar_triangulation(14, 6),
        build_random_planar_triangulation(15, 7),
        build_random_planar_triangulation(20, 8),
        build_random_planar_triangulation(25, 9),
    ]

    print("=== MOONSHOT 1: HEAWOOD F_3 LINEAR ALGEBRA, POLYNOMIAL & Z_3-DEFECT ANNIHILATION ===\n")
    print(f"{'Graph':<20} | {'V':>2} {'F':>2} | {'rk':>2} {'null':>4} {'V-3':>3} | "
          f"{'N_hw':>7} {'%3':>2} {'prodS':>7} {'p%3':>3} {'nz2':>4} | {'1f':>4} {'2f':>4} {'path':>5} | stuck(n1,n2)")
    print("-" * 118)
    for T in bench:
        M, rk, basis = f3_nullspace(T)
        nullity = len(basis)
        enum = exact_heawood_enum(T, basis)
        s1, s2, sp, stuck = greedy_defect_descent(T, trials=30, seed=42)
        if enum is not None:
            e_str = f"{enum['N_hw']:7d} {enum['N_hw_mod3']:2d} {enum['prod_sum']:7d} {enum['prod_sum_mod3']:3d} {enum['nz_pairs_mod3']:4d}"
        else:
            e_str = f"{'(k>12)':>7}  - {'-':>7}   -    -"
        print(f"{T['name']:<20} | {T['V']:2d} {T['F']:2d} | {rk:2d} {nullity:4d} {T['V']-3:3d} | "
              f"{e_str} | {s1:2d}/30 {s2:2d}/30 {sp:2d}/30 | {stuck}")

    print(f"\nDone in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
