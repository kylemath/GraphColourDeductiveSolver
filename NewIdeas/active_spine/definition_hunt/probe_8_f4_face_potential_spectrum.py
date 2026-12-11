#!/usr/bin/env python3
"""
Probe 8 (Needle 1B): Exact F_4 Face-Potential Indicator Polynomial & Hasse-Schmidt Codimension Spectrum!

For any triangulation T = G* (vertices 0..F-1, with facial triangle (v0, v1, v2) pinned to (0, 1, w) in F_4^3),
the characteristic-2 4-coloring indicator polynomial
    F_{T,pin}(x_3, ..., x_{F-1}) = prod_{(i,j) in E(T)} (x_i + x_j)^3  mod (x_i^4 + x_i)
evaluates to 1 on every proper pinned 4-coloring of T and 0 elsewhere (#solutions = #Tait(G) / 6).

Using an O(k * 4^k) Tensorized Fast F_4 Lagrange Transform (k = F - 3 <= 9 -> 4^9 = 262,144, < 0.05s!),
we compute ALL 4^{F-3} exact coefficients in F_4 = {0, 1, w=2, w^2=3} across:
  - Planar triangulations (K4, Prism3*, Cube*=Octahedron, Prism5*, Prism6*, TruncTet*,
    Tri9Dual14*, SqAntiDual16*, Tri10Dual16*, Dodecahedron*=Icosahedron, plus 20 random triangulations F<=11!)
  - Non-planar control K_5 (F=5 -> must be identically ZERO!)
  - Toroidal control K_7 = Heawood_T2* (F=7, g=1, #Tait=48 -> 8 pinned colorings!)

Key mathematical questions tested:
  1. When #Col_pin = #Tait/6 is EVEN (e.g. Cube=4, Dodecahedron=10, Heawood=8), the top-degree
     monomial prod x_i^3 vanishes (codim 0 = 0). What is the EXACT minimum codimension
     `codim*(T) = 3*(F-3) - deg_max(F_{T,pin})` where a nonzero coefficient appears?!
     (By our moment identity, codim 1 tests sum_c c_j != 0 in F_4; codim 2 tests sum_c c_j^2 or sum_c c_j c_k != 0!)
  2. What is the MINIMUM degree `deg_min(F_{T,pin})` (sparsest nonzero monomial) and total support size `nnz`
     (Recall by Alon-Tarsi / Schwartz-Zippel / Weight Lemma: nnz >= ... and min degree bounds)?
  3. Is there a universal bounded-codimension / Hasse-Schmidt differential operator over F_4 that
     NEVER vanishes on ANY planar triangulation?!
"""
from __future__ import annotations

from collections import Counter
import numpy as np
from pathlib import Path
import random
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gauntlet import CubicWeb, build_gauntlet, dual_cubic_from_oriented_triangulation
from probe_2_genus_poly import make_extra_planar_cubics

# F_4 = {0, 1, 2=w, 3=w^2} arithmetic tables (addition = XOR, w^2 = w + 1 -> 3 = 2 ^ 1!)
F4_MUL = np.array([
    [0, 0, 0, 0],
    [0, 1, 2, 3],
    [0, 2, 3, 1],
    [0, 3, 1, 2],
], dtype=np.uint8)


def dual_graph_from_web(w: CubicWeb) -> tuple[int, list[tuple[int, int]], tuple[int, int, int]]:
    """
    Extract the dual graph T = G* of ribbon web w:
      - Vertices of T = faces 0..F-1 of w!
      - Each edge e of w separates face f_L and face f_R -> edge (f_L, f_R) in T!
      - At vertex 0 of w, the 3 meeting faces form a canonical facial triangle (f0, f1, f2) in T!
    """
    nf = len(w.faces)
    # Map directed dart (u, v) -> face index containing (u, v)
    dart_face = {}
    for fi, cyc in enumerate(w.faces):
        L = len(cyc)
        for k in range(L):
            u, v = cyc[k], cyc[(k + 1) % L]
            dart_face[(u, v)] = fi
    t_edges = set()
    for u, v in w.edges:
        f1 = dart_face[(u, v)]
        f2 = dart_face[(v, u)]
        assert f1 != f2, f"{w.name}: self-loop in dual (bridge!)"
        t_edges.add((min(f1, f2), max(f1, f2)))
    # Canonical triangle around vertex 0 of w:
    u0, u1, u2 = w.rot[0]
    tri0 = (dart_face[(0, u0)], dart_face[(0, u1)], dart_face[(0, u2)])
    assert len(set(tri0)) == 3, f"{w.name}: degenerate dual triangle at v=0"
    return nf, sorted(t_edges), tri0


def fast_f4_indicator_spectrum(nf: int, t_edges: list[tuple[int, int]], pin_tri: tuple[int, int, int]):
    """
    Pin pin_tri = (p0, p1, p2) to (0, 1, 2=w) in F_4^3.
    Evaluate indicator table val in {0, 1}^{4^k} (k = nf - 3) and apply exact 1D F_4 Lagrange
    interpolation along all k axes!
    Returns (n_solutions, coeffs_tensor of shape (4,)*k in uint8).
    """
    p0, p1, p2 = pin_tri
    free_vs = [v for v in range(nf) if v not in (p0, p1, p2)]
    k = len(free_vs)
    assert k <= 10, f"k={k} too large for dense 4^k table"
    v_to_ax = {v: ax for ax, v in enumerate(free_vs)}
    pin_val = {p0: 0, p1: 1, p2: 2}

    shape = (4,) * k if k > 0 else (1,)
    # Build coordinate arrays for each free vertex
    coords = {}
    for v, ax in v_to_ax.items():
        sh = [1] * k
        sh[ax] = 4
        coords[v] = np.arange(4, dtype=np.uint8).reshape(sh)
    for pv, val in pin_val.items():
        coords[pv] = np.uint8(val)

    valid = np.ones(shape, dtype=bool)
    for u, v in t_edges:
        valid &= (coords[u] != coords[v])

    n_sols = int(np.sum(valid))
    T = valid.astype(np.uint8)  # values in {0, 1} subset F_4!
    if k == 0:
        return n_sols, T

    # Tensorized 1D F_4 Lagrange transform along each axis ax = 0..k-1:
    # Given f0, f1, f2(at w), f3(at w^2):
    #   c0 = f0
    #   c1 = f1 ^ (w^2 * f2) ^ (w * f3)  = f1 ^ mul[3, f2] ^ mul[2, f3]
    #   c2 = f1 ^ (w * f2)   ^ (w^2 * f3)= f1 ^ mul[2, f2] ^ mul[3, f3]
    #   c3 = f0 ^ f1 ^ f2 ^ f3
    for ax in range(k):
        T = np.moveaxis(T, ax, 0)
        f0, f1, f2, f3 = T[0], T[1], T[2], T[3]
        c0 = f0
        c1 = f1 ^ F4_MUL[3, f2] ^ F4_MUL[2, f3]
        c2 = f1 ^ F4_MUL[2, f2] ^ F4_MUL[3, f3]
        c3 = f0 ^ f1 ^ f2 ^ f3
        T = np.stack([c0, c1, c2, c3], axis=0)
        T = np.moveaxis(T, 0, ax)

    return n_sols, T


def analyze_spectrum(name: str, nf: int, t_edges: list[tuple[int, int]], pin_tri: tuple[int, int, int],
                     expected_tait: int | None = None):
    t0 = time.time()
    k = nf - 3
    n_sols, C = fast_f4_indicator_spectrum(nf, t_edges, pin_tri)
    if expected_tait is not None:
        assert 6 * n_sols == expected_tait, f"{name}: 6*{n_sols} != {expected_tait}"

    nnz = int(np.count_nonzero(C))
    if nnz == 0:
        print(f"  {name:14s} (F={nf:2d}, k={k:2d}, #pin={n_sols:3d}): IDENTICALLY ZERO (nnz=0) [{time.time()-t0:.3f}s]")
        return 0, None, None

    if k == 0:
        print(f"  {name:14s} (F={nf:2d}, k= 0, #pin={n_sols:3d}): C=[1] (codim*=0, deg_min=0, nnz=1)")
        return n_sols, 0, 0

    # Compute total degree array deg[e_0, ..., e_{k-1}] = e_0 + ... + e_{k-1}
    deg_grid = np.zeros((4,) * k, dtype=np.int16)
    all_pos_mask = np.ones((4,) * k, dtype=bool)  # monomials in {1,2,3}^k (every variable present -> interior moments!)
    for ax in range(k):
        sh = [1] * k; sh[ax] = 4
        d_ax = np.arange(4, dtype=np.int16).reshape(sh)
        deg_grid = deg_grid + d_ax
        all_pos_mask &= (d_ax > 0)

    nz_mask = (C != 0)
    nz_degs = deg_grid[nz_mask]
    deg_max = int(np.max(nz_degs))
    deg_min = int(np.min(nz_degs))
    max_possible = 3 * k
    codim_star = max_possible - deg_max

    # Also check codimension among strictly-interior moment monomials e in {1,2,3}^k!
    nz_pos = nz_mask & all_pos_mask
    if np.any(nz_pos):
        codim_moment = max_possible - int(np.max(deg_grid[nz_pos]))
    else:
        codim_moment = -1

    # Count nonzero coeffs at deg_max and deg_min
    n_at_max = int(np.sum(nz_mask & (deg_grid == deg_max)))
    n_at_min = int(np.sum(nz_mask & (deg_grid == deg_min)))
    print(f"  {name:14s} (F={nf:2d}, k={k:2d}, #pin={n_sols:3d}): "
          f"3k={max_possible:2d}, deg_max={deg_max:2d} (codim*={codim_star}, mom_codim={codim_moment}, #top={n_at_max:3d}), "
          f"deg_min={deg_min:2d} (#min={n_at_min:3d}), nnz={nnz:6d}/{4**k:<6d} [{time.time()-t0:.3f}s]")
    return n_sols, codim_star, deg_min


def main() -> None:
    t0 = time.time()
    gauntlet = {w.name: w for w in build_gauntlet()}
    extras = {w.name: w for w in make_extra_planar_cubics()}

    print("=" * 112)
    print("PART 1: EXACT F_4 FACE-POTENTIAL POLYNOMIAL SPECTRUM ON GAUNTLET, DODECAHEDRON, K_5, AND TOROIDAL K_7")
    print("=" * 112)
    # Non-planar K_5 control (F=5, all 10 edges, pin (0,1,2))!
    k5_edges = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    analyze_spectrum("K5_NonPlanar", 5, k5_edges, (0, 1, 2), expected_tait=0)

    test_list = [
        gauntlet["K4"],
        gauntlet["Prism3"],
        gauntlet["Cube"],
        gauntlet["Prism5"],
        extras["TwoCut8"],
        extras["Prism6"],
        extras["TruncTet"],
        extras["Tri9Dual14"],
        extras["SqAntiDual16"],
        extras["Tri10Dual16"],
        gauntlet["Dodecahedron"],  # F=12 -> k=9 -> 262,144 entries!
        gauntlet["Heawood_T2"],    # Toroidal K_7, F=7, g=1, #Tait=48 (#pin=8)!
    ]
    for w in test_list:
        nf, te, tri0 = dual_graph_from_web(w)
        exp_t = w.tait_count if w.genus == 0 else None
        analyze_spectrum(w.name, nf, te, tri0, expected_tait=exp_t)

    print("\n" + "=" * 112)
    print("PART 2: SWEEP ACROSS 30 RANDOM PLANAR TRIANGULATIONS (F = 7..11, CHECKING MAX CODIMENSION codim*!)")
    print("=" * 112)
    rng = random.Random(20261209)
    codim_hist = Counter()
    even_pin_codims = []
    for idx in range(30):
        vt = 7 + (idx % 5)  # F in 7..11 (k in 4..8)
        faces = [(0,1,2), (0,2,3), (0,3,1), (1,3,2)]
        for nv in range(4, vt):
            fi = rng.randrange(len(faces))
            a, b, c = faces.pop(fi)
            faces.extend([(nv, a, b), (nv, b, c), (nv, c, a)])
        for _ in range(100):
            ef = {}; adj = set()
            for f_i, (a,b,c) in enumerate(faces):
                for u,v in ((a,b),(b,c),(c,a)):
                    e = (min(u,v), max(u,v)); adj.add(e); ef.setdefault(e, []).append(f_i)
            e = rng.choice(list(ef.keys()))
            f1, f2 = ef[e]; u, v = e
            x = next(w for w in faces[f1] if w not in (u,v))
            y = next(w for w in faces[f2] if w not in (u,v))
            if x == y or (min(x,y), max(x,y)) in adj: continue
            t1 = faces[f1]
            if (u,v) in ((t1[0],t1[1]), (t1[1],t1[2]), (t1[2],t1[0])):
                faces[f1], faces[f2] = (u, x, y), (v, y, x)
            else:
                faces[f1], faces[f2] = (u, y, x), (v, x, y)
        w = dual_cubic_from_oriented_triangulation(f"RandF{vt}_{idx}", "planar_bridgeless", vt, faces)
        nf, te, tri0 = dual_graph_from_web(w)
        ns, cs, dm = analyze_spectrum(w.name, nf, te, tri0, expected_tait=w.tait_count)
        codim_hist[cs] += 1
        if ns % 2 == 0:
            even_pin_codims.append((w.name, ns, cs, dm))

    print(f"\n  Codimension distribution across 30 random triangulations: {dict(sorted(codim_hist.items()))}")
    print(f"  Even-#pin cases ({len(even_pin_codims)}): {even_pin_codims}")
    print(f"\nTotal Probe 8 runtime: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
