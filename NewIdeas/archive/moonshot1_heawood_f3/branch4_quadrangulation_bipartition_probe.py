#!/usr/bin/env python3
"""
Branch 4 Probe — The Primal Bipartite Quadrangulation `Q_M = T \ M` & `BB / WW` Diagonal Law!
"""
from __future__ import annotations

from collections import deque
import random

import heawood_f3_explorer as hf
import dipole_anatomy_and_monodromy as dam
import track2_petersen_even_2factor_repair as t2
import step5_adversarial_falsifier as s5a


def analyze_primal_quadrangulation(T, trials: int = 40):
    V, F = T["V"], T["F"]
    ef = {}
    for fi, (a, b, c) in enumerate(T["faces"]):
        for p, q in ((a, b), (b, c), (a, c)):
            ef.setdefault((min(p, q), max(p, q)), []).append(fi)
    dual_to_primal = {}
    for ek, (f0, f1) in ef.items():
        dual_to_primal[(min(f0, f1), max(f0, f1))] = ek

    n, _, dadj = t2.build_cubic_dual_graph(T)
    rng = random.Random(42)
    bip_ok = 0
    pure_bb_or_ww_tait = 0
    mixed_tait = 0
    tait_seen = 0

    for _ in range(trials):
        pm = t2.find_initial_perfect_matching(n, dadj, rng)
        deleted_primal = {dual_to_primal[(u, pm[u])] for u in range(n) if u < pm[u]}
        assert len(deleted_primal) == F // 2

        q_adj = [[] for _ in range(V)]
        for ek in T["edges"]:
            if ek not in deleted_primal:
                u, w = ek
                q_adj[u].append(w); q_adj[w].append(u)

        col = [-1] * V
        is_bip = True
        for s in range(V):
            if col[s] == -1:
                col[s] = 0
                q = deque([s])
                while q:
                    u = q.popleft()
                    for w in q_adj[u]:
                        if col[w] == -1:
                            col[w] = 1 - col[u]; q.append(w)
                        elif col[w] == col[u]:
                            is_bip = False
        if is_bip:
            bip_ok += 1
            bb = sum(1 for (u, w) in deleted_primal if col[u] == 0 and col[w] == 0)
            ww = sum(1 for (u, w) in deleted_primal if col[u] == 1 and col[w] == 1)
            cycs = t2.two_factor_cycles(n, dadj, pm)
            if sum(1 for c in cycs if len(c) % 2 == 1) == 0:
                tait_seen += 1
                if bb == 0 or ww == 0:
                    pure_bb_or_ww_tait += 1
                else:
                    mixed_tait += 1

    print(f"  • {T['name']:<20} (V={V:2d}, F*={F:2d}): Q_M bipartite = {bip_ok:2d}/{trials:2d} | "
          f"Tait PMs seen={tait_seen:2d} (pure_BB/WW={pure_bb_or_ww_tait:2d}, mixed_BB+WW={mixed_tait:2d})")


def main():
    print("=== [Branch 4] PRIMAL BIPARTITE QUADRANGULATION `Q_M = T \\ M` (`S^2` vs `RP^2` vs `T^2`) ===\n")
    for T in [
        hf.build_k4(),
        hf.build_octahedron(),
        hf.build_icosahedron(),
        hf.build_errera(),
        s5a.build_min_deg5_random(25, 7),
        s5a.build_goldberg_chamfer(2, "Goldberg_G20_V42"),
        dam.build_k6_rp2(),
        hf.build_k7_torus(),
    ]:
        analyze_primal_quadrangulation(T, trials=40)


if __name__ == "__main__":
    main()
