#!/usr/bin/env python3
"""
Probe 6d:
  Part 1: Unpinned multi-start search on 3-dangling-edge gadgets (G - v) including Petersen - v!
          Wait: remember Petersen - v has V=9 internal vertices, E=15 edges -> EXACTLY SQUARE
          (27 eqs in 27 unknowns mod SO(3)!!)!
          Does Petersen - v have ANY point in M_R(Petersen - v) (which MUST have non-orthogonal
          dangling edges since Petersen itself has M_R = empty)?!
          IF Petersen - v HAS A SOLUTION, WE CAN MEASURE ITS EXACT DANGLING ANGLES AND SEE
          WHETHER TWO COPIES OF (Petersen - v) OR (Dod - v) CAN GLUE INTO A QUANTUM SNARK!!

  Part 2: Test Cone C's L3_vball2 Sheaf LP on LARGER snarks (Blanusa2 V=18, Pet_x_Cube V=16,
          Pet_x_Prism5 V=18, Dot26 V=26, Flower_J7 V=28, Pet_x_Dod V=28) AND on V19_Dual (V=34, planar)!
          Does L3_vball2 STILL kill large snarks, or do large snarks fool L3_vball2?!
"""
from __future__ import annotations

import numpy as np
from pathlib import Path
from scipy.optimize import minimize
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gauntlet import build_gauntlet, build_web, count_tait_colorings
from probe_6a_quantum_snarks_and_gadgets import (
    build_minus_vertex_gadget,
    build_blanusa2,
    isaacs_dot_product,
    inflate_vertex_with_gadget,
)
from probe_6c_sheaf_lp import check_sheaf_lp, build_patches


def search_unpinned_gadget(name: str, m_g: int, trips: list[tuple[int, int, int]],
                           dang: list[int], trials: int = 200, seed: int = 123):
    ve = np.array(trips, dtype=int)
    a, b, c = ve[:, 0], ve[:, 1], ve[:, 2]
    d0, d1, d2 = dang
    rng = np.random.default_rng(seed)
    n_sols = 0
    nonorth_sols = []
    best_loss = 1e9
    for _ in range(trials):
        x0 = rng.normal(size=3 * m_g)
        def fg(x):
            U = x.reshape(m_g, 3); nrm = np.linalg.norm(U, axis=1, keepdims=True); V = U / nrm
            dab = np.sum(V[a] * V[b], axis=1); dbc = np.sum(V[b] * V[c], axis=1); dca = np.sum(V[c] * V[a], axis=1)
            loss = float(np.sum(dab * dab + dbc * dbc + dca * dca))
            G = np.zeros_like(V)
            np.add.at(G, a, 2 * dab[:, None] * V[b] + 2 * dca[:, None] * V[c])
            np.add.at(G, b, 2 * dab[:, None] * V[a] + 2 * dbc[:, None] * V[c])
            np.add.at(G, c, 2 * dbc[:, None] * V[b] + 2 * dca[:, None] * V[a])
            return loss, ((G - np.sum(G * V, axis=1, keepdims=True) * V) / nrm).ravel()
        r = minimize(fg, x0, jac=True, method="L-BFGS-B", options={"maxiter": 1000, "ftol": 1e-16, "gtol": 1e-14})
        if r.fun < best_loss:
            best_loss = float(r.fun)
        if r.fun < 1e-12:
            n_sols += 1
            V = r.x.reshape(m_g, 3); V /= np.linalg.norm(V, axis=1, keepdims=True)
            dots = tuple(sorted(round(abs(float(np.dot(V[x], V[y]))), 6) for x, y in ((d0, d1), (d1, d2), (d2, d0))))
            if max(dots) > 1e-4:
                nonorth_sols.append(dots)
    print(f"  {name:16s} ({trials} starts): best_loss={best_loss:.3e}, zero_sols={n_sols}, "
          f"NON-ORTH dangling sols={len(nonorth_sols)} {sorted(set(nonorth_sols))[:5]}")


def main() -> None:
    t0 = time.time()
    webs = {w.name: w for w in build_gauntlet()}

    print("=" * 90)
    print("PART 1: UNPINNED 200-START SEARCH ON 3-DANGLING-EDGE GADGETS (G - v)")
    print("        (Square 0D system mod SO(3)! Checking Petersen - v, Prism5 - v, Dod - v!)")
    print("=" * 90)
    for name in ("Prism5", "Dodecahedron", "Petersen_T2", "Blanusa1"):
        w = webs[name]
        m_g, trips, dang = build_minus_vertex_gadget(w, v_del=0)
        search_unpinned_gadget(f"{name}-v", m_g, trips, dang, trials=150 if w.n <= 12 else 80, seed=777)

    # Also test Petersen minus ONE EDGE (V=10, 2 dangling edges) and Petersen minus TWO NON-ADJ EDGES (4 dangling)!
    # Wait: if Petersen - v has a solution with dangling |dots| = (a, b, c), check if TWO copies of
    # (Petersen - v) glued by their 3 dangling edges (giving a V=18 cubic graph!) is a SNARK or 3-colorable!
    # Wait: gluing two copies of (Petersen - v) along 3 edges is 3-edge-colorable? Let's check!
    # In Petersen - v, EVERY Tait coloring of Petersen - v has 2 dangling edges of SAME color and 1 of DIFFERENT color?
    # NO! By parity lemma on a 3-edge cut, EVERY Tait coloring of ANY (G - v) MUST give 3 DISTINCT colors to the 3 dangling edges!
    # Therefore Petersen - v has ZERO Tait colorings (since if it had one, its 3 dangling edges would have 3 distinct colors -> Petersen would be Tait-colorable!!)!
    # WHOA!! SO ANY SOLUTION OF M_R(Petersen - v) IMMEDIATELY GIVES A QUANTUM-3-EDGE-COLORABLE SNARK BY GLUING TWO COPIES OF (Petersen - v) ALONG THEIR 3 IDENTICAL DANGLING LINES!!
    print("\n  [THEOREM NOTE]: Petersen - v has #Tait = 0! If M_R(Petersen - v) != empty, gluing")
    print("                  TWO identical copies of (Petersen - v) along their 3 dangling edges")
    print("                  IMMEDIATELY produces an 18-vertex SNARK S with M_R(S) != empty!!")

    print("\n" + "=" * 90)
    print("PART 2: CONE C SHEAF LP (L3_vball2) ON LARGER SNARKS & V19_Dual")
    print("=" * 90)
    pet = webs["Petersen_T2"]
    bl1 = webs["Blanusa1"]
    bl2_e = build_blanusa2()
    dot26_e = isaacs_dot_product(10, pet.edges, 18, bl1.edges)
    p_cube_e = inflate_vertex_with_gadget(10, pet.edges, 0, 8, webs["Cube"].edges, 0)
    p_p5_e = inflate_vertex_with_gadget(10, pet.edges, 0, 10, webs["Prism5"].edges, 0)
    p_dod_e = inflate_vertex_with_gadget(10, pet.edges, 0, 20, webs["Dodecahedron"].edges, 0)
    j7_e = []
    for i in range(7):
        a, b, c, d = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        j7_e.extend([(a, b), (a, c), (a, d)])
        ni = (i + 1) % 7
        nb, nc, nd = 4 * ni + 1, 4 * ni + 2, 4 * ni + 3
        j7_e.append((b, nb))
        if i < 6: j7_e.extend([(c, nc), (d, nd)])
        else: j7_e.extend([(c, nd), (d, nc)])
    j7_e = sorted((min(u, v), max(u, v)) for u, v in j7_e)

    extra_webs = [webs["V19_Dual"]]
    for sname, sn, sedges in [
        ("Blanusa2", 18, bl2_e),
        ("Pet_x_Cube", 16, p_cube_e),
        ("Pet_x_Prism5", 18, p_p5_e),
        ("Dot26(P.Bl1)", 26, dot26_e),
        ("Flower_J7", 28, j7_e),
        ("Pet_x_Dod", 28, p_dod_e),
    ]:
        adj = [[] for _ in range(sn)]
        for u, v in sedges: adj[u].append(v); adj[v].append(u)
        extra_webs.append(build_web(sname, "snark", adj, compute_tait=False))

    for w in extra_webs:
        patches = build_patches(w, "L3_vball2")
        ok, msg = check_sheaf_lp(w, patches, "L3_vball2")
        tag = "PASS" if ok else "KILL"
        print(f"  {w.name:14s} ({w.category:18s}, V={w.n:2d}): [{tag}] {msg}")

    print(f"\nDone in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
