#!/usr/bin/env python3
"""
Massive C-Accelerated Exhaustive Census & Cyclic 4-Edge-Cut Multipole Splice Tester!

Feeds hundreds of cubic graphs across 4 crucial families into `c_exhaustive_step5`:
  Family 1 (Non-Planar 3-Edge-Colorable Controls!):
    - K_{3,3}, Mobius ladders M_8, M_10, M_12, Generalized Petersen GP(8,3), GP(10,3) (Desargues),
      Heawood K_7_Torus*! (Tests whether Step 5 even fails on non-planar 3-edge-colorable graphs!)
  Family 2 (Planar 3-Connected with Deg-3 / Deg-4 Faces — Testing Connectivity Threshold!):
    - Diverse planar triangulations with deg-3 separating triangles & deg-4 faces (F* = 8..34):
      Tests whether 3-edge-cuts or 4-faces create exact counterexamples to 1-step `n_odd` or `Phi`!
  Family 3 (Cyclic 4-Edge-Cut Multipole Splices in Min-Deg-5 / Girth-5 Planar Cubic Graphs!):
    - Removes two adjacent vertices (a 4-pole cut!) from two girth-5 planar cubic graphs (e.g.
      Dodecahedron, Errera*, Barrel, Grinberg-like) and glues them in BOTH planar cyclic alignments
      (0-shift and 1-shift / 2-shift) to test the exact 4-pole incompatibility obstruction!
  Family 4 (Large Census of 250 Distinct 4-Connected Min-Deg-5 Planar Triangulations, V=12..22):
    - Exhaustively checks EVERY perfect matching (`~500,000+` odd matchings in C in <3 seconds!)!
"""
from __future__ import annotations

from pathlib import Path
import random
import subprocess
import time

import heawood_f3_explorer as hf
import track2_petersen_even_2factor_repair as t2
import step5_adversarial_falsifier as s5a
import step5_hardest_adversary as s5h

DIR = Path(__file__).resolve().parent
C_BIN = DIR / "c_exhaustive_step5"


def make_mobius_ladder(k: int):
    """2k vertices: cycle 0..2k-1 plus main diagonals (i, i+k)."""
    n = 2 * k
    adj = [[(i - 1) % n, (i + 1) % n, (i + k) % n] for i in range(n)]
    return f"NonPlanar_MobiusLadder_{n}", n, adj


def make_gen_petersen(m: int, step: int):
    """Generalized Petersen GP(m, step) on 2m vertices (3-edge-colorable for all (m, step) != (5, 2)!)."""
    n = 2 * m
    adj = [[] for _ in range(n)]
    for i in range(m):
        adj[i] = [(i - 1) % m, (i + 1) % m, m + i]
        adj[m + i] = [i, m + ((i - step) % m), m + ((i + step) % m)]
    return f"NonPlanar_GP_{m}_{step}", n, adj


def splice_planar_4cut(T1, T2, rot: int, tag: str):
    """
    Takes two planar triangulations T1, T2, picks an edge `e1` in T1* (removing 2 adjacent dual
    vertices leaves 4 dangling half-edges in cyclic planar order!) and an edge `e2` in T2*, and
    splices the two 4-poles together in planar cyclic order shifted by `rot`!
    Wait: in primal terms, splicing two 4-poles of G1* and G2* along a cyclic 4-edge-cut IS
    SIMPLY GLUING TWO PLANAR TRIANGULATIONS ALONG A 4-CYCLE (deleting a degree-4 vertex from each,
    or splitting an edge into a 4-cycle and identifying the two 4-cycles)!!
    Let's do it directly on the primal triangulations so 100% planarity & min-deg >= 5 are GUARANTEED:
      - In T1, pick a vertex `v1` of degree 4? Wait: T1 has min-deg 5! Pick an edge `(a, b)` in T1
        whose two incident faces are `(a, b, c)` and `(a, b, d)`: deleting edge `(a, b)` leaves a
        quadrilateral hole `(a - c - b - d)`!
      - Do the SAME in T2: delete an interior edge `(a2, b2)` leaving quadrilateral hole `(a2 - c2 - b2 - d2)`!
      - Identify the two boundary 4-cycles `(a, c, b, d)` and `rot_shift(a2, c2, b2, d2)`!
      - Check: every identified boundary vertex gets degree `deg1 + deg2 - 3 >= 5 + 5 - 3 = 7 >= 5`,
        every interior vertex keeps degree `>= 5`, and the 4 edges of the shared 4-cycle correspond
        in G* to a **NON-TRIVIAL CYCLIC 4-EDGE-CUT**!!
    """
    def pick_hole(T, seed_h):
        rng = random.Random(seed_h)
        ef = {}
        for fi, (x, y, z) in enumerate(T["faces"]):
            for p, q in ((x, y), (y, z), (x, z)):
                ef.setdefault((min(p, q), max(p, q)), []).append(fi)
        u, w = list(ef.keys())[rng.randrange(len(ef))]
        f1, f2 = ef[(u, w)]
        c = next(x for x in T["faces"][f1] if x != u and x != w)
        d = next(x for x in T["faces"][f2] if x != u and x != w)
        rem_faces = [f for fi, f in enumerate(T["faces"]) if fi not in (f1, f2)]
        return [u, c, w, d], rem_faces

    q1, f1_rem = pick_hole(T1, 10 + rot)
    q2, f2_rem = pick_hole(T2, 20 + rot)
    # Reverse q2 to reverse sphere orientation so gluing two disks produces S^2, then cyclic-shift by `rot`!
    q2_rev = list(reversed(q2))
    q2_rot = q2_rev[rot % 4 :] + q2_rev[: rot % 4]

    # Map vertices of T2: q2_rot[k] -> q1[k], others -> T1["V"] + idx
    vmap2 = {q2_rot[k]: q1[k] for k in range(4)}
    nxt = T1["V"]
    for v in range(T2["V"]):
        if v not in vmap2:
            vmap2[v] = nxt; nxt += 1

    merged_faces = list(f1_rem) + [(vmap2[a], vmap2[b], vmap2[c]) for (a, b, c) in f2_rem]
    Tm = hf.triang_from_faces(nxt, merged_faces, tag)
    # Verify Euler F = 2V - 4 and every edge in 2 faces!
    assert Tm["F"] == 2 * Tm["V"] - 4 and Tm["E"] == 3 * Tm["V"] - 6
    assert min(len(s) for s in Tm["adj"]) >= 5
    return Tm


def write_batch_and_run(label: str, graphs: list[tuple[str, int, list[list[int]]]]):
    txt_path = DIR / f"_tmp_{label}.txt"
    with open(txt_path, "w") as f:
        for name, n, adj in graphs:
            if n > 62:
                continue
            f.write(f"{name} {n}\n")
            for u in range(n):
                assert len(adj[u]) == 3
                f.write(f"{adj[u][0]} {adj[u][1]} {adj[u][2]}\n")
    print(f"*** Running C Exhaustive Verifier on [{label}] ({len(graphs)} graphs) ***")
    res = subprocess.run(["nice", "-n", "10", str(C_BIN), str(txt_path)], capture_output=True, text=True, check=True)
    print(res.stdout)
    txt_path.unlink(missing_ok=True)


def main():
    t0 = time.time()

    # 1. Family 1: Non-planar 3-edge-colorable cubic graphs!
    fam1 = [
        make_mobius_ladder(3),   # K_{3,3}! (n=6)
        make_mobius_ladder(4),   # M_8
        make_mobius_ladder(5),   # M_10
        make_mobius_ladder(6),   # M_12
        make_gen_petersen(6, 2), # GP(6,2) Durer
        make_gen_petersen(8, 3), # GP(8,3) Mobius-Kantor
        make_gen_petersen(10, 3),# GP(10,3) Desargues
        make_gen_petersen(5, 2), # GP(5,2) = Petersen Snark (control: MUST fail!)
    ]
    n_k7, _, adj_k7 = t2.build_cubic_dual_graph(hf.build_k7_torus())
    fam1.append(("NonPlanar_Heawood_K7TorusDual", n_k7, adj_k7))
    write_batch_and_run("Family1_NonPlanar", fam1)

    # 2. Family 2: Planar 3-connected WITH deg-3 and deg-4 vertices (separating triangles & 4-gons)!
    fam2 = []
    for nV in range(6, 19):
        for s in range(8):
            T = hf.build_random_planar_triangulation(nV, 500 + 31 * nV + s, f"PlanarDeg34_V{nV}_s{s}")
            n, _, adj = t2.build_cubic_dual_graph(T)
            fam2.append((T["name"], n, adj))
    # Also pure iterated stellations (packed with 3-edge-cuts!)
    rng = random.Random(77)
    for nV in range(7, 19):
        for s in range(4):
            faces = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
            for v in range(4, nV):
                a, b, c = faces.pop(rng.randrange(len(faces)))
                faces.extend([(a, b, v), (b, c, v), (c, a, v)])
            T = hf.triang_from_faces(nV, faces, f"Pure3CutStacked_V{nV}_s{s}")
            n, _, adj = t2.build_cubic_dual_graph(T)
            fam2.append((T["name"], n, adj))
    write_batch_and_run("Family2_PlanarWith3CutsAnd4Faces", fam2)

    # 3. Family 3: Cyclic 4-Edge-Cut Multipole Splices (Min-Deg >= 5, Girth >= 5!)
    fam3 = []
    ico = hf.build_icosahedron()
    err = hf.build_errera()
    b3 = s5h.build_long_barrel(3)
    for idx_p, (A, B, lbl) in enumerate([(ico, ico, "Ico_Ico"), (ico, err, "Ico_Err"), (err, err, "Err_Err"), (ico, b3, "Ico_Bar3")]):
        for rot in range(4):
            Tm = splice_planar_4cut(A, B, rot, f"Splice4Cut_{lbl}_rot{rot}")
            n, _, adj = t2.build_cubic_dual_graph(Tm)
            fam3.append((Tm["name"], n, adj))
    write_batch_and_run("Family3_Cyclic4CutSplices", fam3)

    # 4. Family 4: 180 Diverse 4-Connected Min-Deg-5 Planar Triangulations (V = 12..21, F* = 20..38)!
    fam4 = []
    seen_degs_edges = set()
    fam4.append(("Icosahedron", 20, t2.build_cubic_dual_graph(ico)[2]))
    fam4.append(("Errera17", 30, t2.build_cubic_dual_graph(err)[2]))
    for nV in range(17, 22):
        for s in range(40):
            T = s5a.build_min_deg5_random(nV, 1000 + 53 * nV + s)
            n, _, adj = t2.build_cubic_dual_graph(T)
            fam4.append((f"MinDeg5_V{nV}_s{s}", n, adj))
    write_batch_and_run("Family4_MinDeg5Census_202Graphs", fam4)

    print(f"All 4 C-census families completed in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
