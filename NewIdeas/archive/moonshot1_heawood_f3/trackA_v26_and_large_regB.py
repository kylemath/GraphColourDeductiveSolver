#!/usr/bin/env python3
"""
TRACK A (Parallel High-Scale Falsification & V=26..28 Boundary Hunter):

  1. Scans 800 diverse 4-connected min-deg-5 triangulations at V = 24, 26, 28 (F* = 44, 48, 52),
     including pinched 4-cut / 5-cut dumbbells and twisted barrels, via `c_exhaustive_step5` to test
     whether plain `1-step n_odd drop` ever bends at V >= 26 while `Phi` and `Regime B` hold!
  2. Samples 600 genuine Regime B states directly on HUGE planar cubic duals (`F* = 80 .. 140`:
     long helical barrels, 3-arm Y-tubes with length-5 arms, multi-spliced Errera chains, and
     Goldberg/fullerene tubes) by 4-coloring `T / xy` via DSATUR backtracking, and verifies
     Bridge-Pinned Regime B (`A ni e0 -> n_odd = 0`) via `c_regB_dfs_large`!
"""
from __future__ import annotations

from collections import defaultdict
from pathlib import Path
import random
import subprocess
import time

import heawood_f3_explorer as hf
import track2_petersen_even_2factor_repair as t2
import step5_adversarial_falsifier as s5a
import step5_hardest_adversary as s5h
import dissect_gp9_and_stress_planar as dg
import run_c_census_and_4cut_splices as rc

DIR = Path(__file__).resolve().parent
C_EXH = DIR / "c_exhaustive_step5"
C_LRG = DIR / "c_regB_dfs_large"


def dsatur_4color_with_shared_pair(T: dict, x0: int, y0: int, seed: int) -> list[int] | None:
    """Finds a proper 4-coloring `phi` of `T \\ {(x0, y0)}` with `phi[x0] == phi[y0] == 0`."""
    rng = random.Random(seed)
    V = T["V"]
    adj_minus = [set(T["adj"][u]) for u in range(V)]
    adj_minus[x0].discard(y0)
    adj_minus[y0].discard(x0)

    col = [-1] * V
    col[x0] = 0
    col[y0] = 0
    order_tie = list(range(V))
    rng.shuffle(order_tie)

    steps = 0

    def bt(colored_cnt: int) -> bool:
        nonlocal steps
        if colored_cnt == V:
            return True
        steps += 1
        if steps > 80000:
            return False
        # Pick uncolored vertex with maximum distinct neighbor colors (DSATUR)
        best_u = -1
        best_key = (-1, -1)
        best_forb = 0
        for u in order_tie:
            if col[u] != -1:
                continue
            forb = 0
            for w in adj_minus[u]:
                if col[w] != -1:
                    forb |= 1 << col[w]
            if forb == 15:
                return False
            sat = bin(forb).count("1")
            key = (sat, len(adj_minus[u]))
            if key > best_key:
                best_key = key
                best_u = u
                best_forb = forb
                if sat == 3:
                    break
        cands = [c for c in range(4) if not ((best_forb >> c) & 1)]
        rng.shuffle(cands)
        for c in cands:
            col[best_u] = c
            if bt(colored_cnt + 1):
                return True
            col[best_u] = -1
        return False

    return col if bt(2) else None


def make_regB_matching_from_4col(T: dict, x0: int, y0: int, phi: list[int]):
    """
    Projects proper 4-coloring `phi` of `T \\ {(x0, y0)}` (`phi[x0] == phi[y0] == 0`) to a Regime B
    perfect matching `mate` on `T*`, returning `(u_bridge, mate)` or `None` if `n_odd == 0` (already Tait!).
    """
    faces = T["faces"]
    inc_xy = [fi for fi, f in enumerate(faces) if x0 in f and y0 in f]
    z1 = next(v for v in faces[inc_xy[0]] if v not in (x0, y0))
    z2 = next(v for v in faces[inc_xy[1]] if v not in (x0, y0))
    # Pick a partner color `c_part in {1, 2, 3}` NOT used by z1 or z2 so (x0, y0, z1) and (x0, y0, z2) stay NMT!
    used_z = {phi[z1], phi[z2]}
    c_choices = [c for c in (1, 2, 3) if c not in used_z]
    if not c_choices:
        return None
    c_part = c_choices[0]
    team = [0 if phi[v] in (0, c_part) else 1 for v in range(T["V"])]

    # Build dual matching: dual edge between fi and fj is in M iff shared primal edge (a, b) has team[a] == team[b]!
    ef = defaultdict(list)
    for fi, (a, b, g) in enumerate(faces):
        for u, w in ((a, b), (b, g), (g, a)):
            ef[(min(u, w), max(u, w))].append(fi)

    F = len(faces)
    mate = [-1] * F
    for (u, w), (f1, f2) in ef.items():
        if team[u] == team[w]:
            mate[f1] = f2
            mate[f2] = f1
    assert all(m != -1 for m in mate)

    # Check if n_odd == 2 (it is 0 if x0 and y0 happened to lie in different {0, c_part} components, else 2!)
    _, _, adj = t2.build_cubic_dual_graph(T)
    vis = [False] * F
    odd_cnt = 0
    for s in range(F):
        if not vis[s]:
            ln = 0; cur = s; prev = -1
            while not vis[cur]:
                vis[cur] = True; ln += 1
                nxt = next(nb for nb in adj[cur] if nb != mate[cur] and nb != prev)
                prev, cur = cur, nxt
            if ln & 1:
                odd_cnt += 1
    if odd_cnt != 2:
        return None
    return inc_xy[0], mate


def main():
    t0 = time.time()

    # 1. Exhaustive C scan at V = 24, 26, 28 (F* = 44, 48, 52) on 4-connected min-deg-5 graphs!
    v26_graphs = []
    # (a) Random vertex-split min-deg-5 triangulations at V = 24, 26, 28
    for nV, count in [(24, 200), (26, 300), (28, 120)]:
        for s in range(count):
            T = s5a.build_min_deg5_random(nV, 20000 + 131 * nV + s)
            n, _, adj = t2.build_cubic_dual_graph(T)
            v26_graphs.append((f"MD5_V{nV}_s{s}", n, adj))
    # (b) Pinched 4-cut & 5-cut min-deg-5 dumbbells around V = 26..29 (F* = 48..54)
    err = hf.build_errera()
    hb3 = dg.build_chiral_helical_barrel(3, [0, 1], "HB3")
    for s in range(40):
        A = s5a.build_min_deg5_random(15 if s < 0 else 17, 5000 + s)
        B = err if s % 2 == 0 else hb3
        Tm4 = rc.splice_planar_4cut(A, B, s % 4, f"Dumbbell4Cut_F{2*(A['V']+B['V']-4)-4}_s{s}")
        n4, _, adj4 = t2.build_cubic_dual_graph(Tm4)
        v26_graphs.append((Tm4["name"], n4, adj4))
        Tm5 = dg.splice_planar_5cut(A, B, s % 5, f"Dumbbell5Cut_s{s}", seed=800 + s)
        n5, _, adj5 = t2.build_cubic_dual_graph(Tm5)
        v26_graphs.append((Tm5["name"], n5, adj5))

    dg.run_c_batch("TrackA1_Exhaustive_V24_V26_V28_MinDeg5_700Graphs", v26_graphs, dump_hits=True)

    # 2. Large-Graph (`F* = 80 .. 140`) Direct Regime B C-DFS Falsifier!
    large_Ts = [
        dg.build_chiral_helical_barrel(8, [0, 0, 1, 0, 1], "LargeHelicalBarrel_F80"),
        dg.build_chiral_helical_barrel(11, [0, 0, 0, 1, 0, 1, 1], "LargeHelicalBarrel_F110"),
        dg.build_chiral_helical_barrel(14, [0, 1, 0, 0, 1, 1, 0], "LargeHelicalBarrel_F140"),
        dg.build_3arm_ytube((4, 4, 4), (0, 2, 4), "LargeYTube_4_4_4_F120"),
        dg.build_3arm_ytube((5, 4, 4), (1, 3, 0), "LargeYTube_5_4_4_F130"),
        s5a.build_min_deg5_random(52, 9991),  # F* = 100
        s5a.build_min_deg5_random(64, 9992),  # F* = 124
    ]
    # Multi-stage 5-cut chain of 4 Errera/Helical units (F* = 30+25+25+25 = 105)
    chain_T = err
    for step in range(3):
        chain_T = dg.splice_planar_5cut(chain_T, hb3, (2 * step + 1) % 5, f"Chain5Cut_step{step}", seed=300 + step)
    chain_T["name"] = f"Large4Stage_5Cut_Chain_F{chain_T['F']}"
    large_Ts.append(chain_T)

    inp_lines = []
    rng = random.Random(777)
    tot_sampled = 0
    for T in large_Ts:
        dg.assert_sphere_triangulation(T, min_deg=5)
        n, _, adj = t2.build_cubic_dual_graph(T)
        inp_lines.append(f"GRAPH {T['name']} {n}")
        for u in range(n):
            inp_lines.append(f"{adj[u][0]} {adj[u][1]} {adj[u][2]}")
        edges = [(u, w) for u in range(T["V"]) for w in T["adj"][u] if u < w]
        rng.shuffle(edges)
        got = 0
        for ei, (x0, y0) in enumerate(edges):
            if got >= 75:
                break
            phi = dsatur_4color_with_shared_pair(T, x0, y0, 10000 + 37 * ei + got)
            if phi is None:
                continue
            rb = make_regB_matching_from_4col(T, x0, y0, phi)
            if rb is None:
                continue
            u_b, mate = rb
            got += 1
            tot_sampled += 1
            inp_lines.append(f"STATE s{got}_e{x0}_{y0} {u_b} " + " ".join(map(str, mate)))

    inp_path = DIR / "_tmp_large_regB.txt"
    inp_path.write_text("\n".join(inp_lines) + "\n")
    print(f"=== [TrackA2_Large_F80_to_F140_RegimeB_DFS] ({len(large_Ts)} graphs, {tot_sampled} Regime B states) ===")
    res = subprocess.run(["nice", "-n", "10", str(C_LRG)], stdin=open(inp_path), capture_output=True, text=True, check=True)
    print(res.stdout.strip())
    inp_path.unlink(missing_ok=True)
    print(f"Track A finished in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
