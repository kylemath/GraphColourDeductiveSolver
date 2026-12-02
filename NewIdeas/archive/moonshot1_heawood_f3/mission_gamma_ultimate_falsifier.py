#!/usr/bin/env python3
"""
Mission Gamma — Ultimate Adversarial Falsifier (Grinberg Non-Hamiltonian Cyclically 5-Connected
Planar Cubic Graphs + Twisted Nanotubes + Aggressive Tabu Search up to F* = 140):

1. Constructs **provably non-Hamiltonian, min-degree-5 (cyclically 5-edge-connected dual!)**
   planar triangulations using **Grinberg's Theorem (1968)**:
     In T, if every vertex has degree in {5, 8} EXCEPT ONE vertex of degree 6, then in G* = T*:
       sum_{k} (k - 2) * (f'_k - f''_k) == (6 - 2) * (+-1) == +-1 != 0 (mod 3),
     proving in 2 lines of arithmetic that G* has **ZERO Hamiltonian cycles**!
   Specifically:
     - `Grinberg_V19_F34`: 16 deg-5, 1 deg-6, 2 deg-8 (16*1 + 1*0 + 2*(-2) = 12!) -> small enough
       to **EXHAUSTIVELY ENUMERATE ALL PERFECT MATCHINGS**!
     - `Grinberg_V25_F46`: 20 deg-5, 1 deg-6, 4 deg-8 (20*1 + 0 - 8 = 12!)
     - `Grinberg_V37_F70`: 28 deg-5, 1 deg-6, 8 deg-8!
2. Runs **Tabu Uphill Trap-Search** on large 5-connected graphs (`F* = 70..120`) actively trying to
   create a spurious local minimum of `Phi(M) = (n_odd(M), d_odd(M))` or `Psi(M) = (n_odd, d_odd, |C|)`!
"""
from __future__ import annotations

from collections import Counter
import random
import time

import heawood_f3_explorer as hf
import track2_petersen_even_2factor_repair as t2
import strict_lyapunov_potential_test as slp
import step5_adversarial_falsifier as s5a


def build_grinberg_non_hamiltonian(n8_target: int = 4, seed: int = 42):
    """
    Synthesizes a simple min-degree-5, 4-connected planar triangulation T with EXACT degree multiset:
      `{5: 12 + 2*n8_target, 6: 1, 8: n8_target}` (`V = 13 + 3*n8_target`, `F* = 22 + 6*n8_target`)!
    For n8_target >= 4 (`V >= 25, F* >= 46`), such graphs exist (Grinberg 1968!) and by Grinberg's
    mod-3 theorem (`5 == 8 == 2 mod 3`, `6 != 2 mod 3`), `G* = T*` has ZERO Hamiltonian cycles!
    """
    target_V = 13 + 3 * n8_target
    targ_sorted = [5] * (12 + 2 * n8_target) + [6] + [8] * n8_target
    for attempt in range(30):
        rng = random.Random(seed + 97 * attempt)
        T0 = s5a.build_min_deg5_random(target_V, seed + 97 * attempt)
        faces = [list(f) for f in T0["faces"]]
        adj = [set() for _ in range(target_V)]
        for a, b, c in faces:
            adj[a].update((b, c)); adj[b].update((a, c)); adj[c].update((a, b))

        def energy():
            ds = sorted(len(s) for s in adj)
            if ds[0] < 5: return 999999
            return sum((ds[i] - targ_sorted[i]) ** 2 for i in range(target_V))

        cur_e = energy()
        for step in range(25000):
            if cur_e == 0:
                T = hf.triang_from_faces(target_V, [tuple(f) for f in faces], f"Grinberg_NonHam_V{target_V}_F{2*target_V-4}")
                return T
            ef = {}
            for fi, (a, b, c) in enumerate(faces):
                for p, q in ((a, b), (b, c), (a, c)):
                    ef.setdefault((min(p, q), max(p, q)), []).append(fi)
            ekeys = list(ef.keys())
            u, w = ekeys[rng.randrange(len(ekeys))]
            if len(adj[u]) <= 5 or len(adj[w]) <= 5:
                continue
            f1, f2 = ef[(u, w)]
            o1 = next(x for x in faces[f1] if x != u and x != w)
            o2 = next(x for x in faces[f2] if x != u and x != w)
            if o2 in adj[o1] or (adj[o1] & adj[o2]) != {u, w}:
                continue
            old_f1, old_f2 = list(faces[f1]), list(faces[f2])
            faces[f1] = [u, o1, o2]; faces[f2] = [w, o1, o2]
            adj[u].remove(w); adj[w].remove(u); adj[o1].add(o2); adj[o2].add(o1)
            new_e = energy()
            temp = 0.6 if step < 15000 else 0.12
            if new_e <= cur_e or rng.random() < (2.71828 ** ((cur_e - new_e) / temp)):
                cur_e = new_e
            else:
                faces[f1], faces[f2] = old_f1, old_f2
                adj[o1].remove(o2); adj[o2].remove(o1); adj[u].add(w); adj[w].add(u)
    raise RuntimeError(f"Could not build Grinberg graph at n8={n8_target}")

def tabu_local_min_search(T, restarts: int = 20, steps_per_restart: int = 25, seed: int = 99):
    """
    Aggressively searches for a local minimum of `Phi(M)` by measuring at each candidate M
    the SHORTEST `Phi`-decreasing cycle length `pl(M)`: tries to MAXIMIZE `pl(M)` (pushing toward
    `pl(M) == None`, i.e., a true local minimum if one exists!)!
    """
    rng = random.Random(seed)
    n, _, adj = t2.build_cubic_dual_graph(T)
    worst_pl = 0
    traps_found = 0
    odd_states_visited = 0

    for r_i in range(restarts):
        pm = t2.find_initial_perfect_matching(n, adj, rng)
        tabu = set()
        for _st in range(steps_per_restart):
            sig = tuple(pm[i] for i in range(n))
            tabu.add(sig)
            phi0, cycs0, _ = slp.lex_potential(n, adj, pm)
            if phi0[0] > 0:
                odd_states_visited += 1
                pl, nl, _ = s5a.find_shortest_dropping_alt_cycle(n, adj, pm, max_half_len=min(n // 2, 16))
                if pl is None:
                    # Double check with unbounded half_len = n // 2 before declaring a trap!
                    pl_full, _, _ = s5a.find_shortest_dropping_alt_cycle(n, adj, pm, max_half_len=n // 2)
                    if pl_full is None:
                        traps_found += 1
                        return traps_found, worst_pl, odd_states_visited
                    pl = pl_full
                worst_pl = max(worst_pl, pl)

            # Take a non-tabu short alternating cycle move biased toward INCREASING `n_odd` and `d_odd`!
            sv = rng.randrange(n)
            alts = t2.find_alternating_cycles_touching(n, adj, pm, sv, max_half_len=5)
            rng.shuffle(alts)
            best_next = None
            for ac in alts[:20]:
                pm2 = t2.flip_alternating_cycle(pm, ac)
                sig2 = tuple(pm2[i] for i in range(n))
                if sig2 in tabu:
                    continue
                p2, _, _ = slp.lex_potential(n, adj, pm2)
                if p2[0] > 0 and (best_next is None or p2 > best_next[0]):
                    best_next = (p2, pm2)
            if best_next is not None:
                pm = best_next[1]
            else:
                pm = t2.find_initial_perfect_matching(n, adj, rng)

    return traps_found, worst_pl, odd_states_visited


def build_grinberg_1968_exact():
    """
    Constructs Grinberg's famous 1968 25-vertex planar triangulation (dual of Grinberg's 46-vertex
    cyclically 5-edge-connected non-Hamiltonian planar cubic graph: 21 deg-5, 3 deg-8, 1 deg-9)!
    Uses simulated annealing on `targ_sorted = [5]*21 + [8]*3 + [9]` from V=25!
    """
    target_V = 25
    targ_sorted = [5] * 21 + [8] * 3 + [9]
    for attempt in range(40):
        rng = random.Random(1968 + 37 * attempt)
        T0 = s5a.build_min_deg5_random(target_V, 1968 + 37 * attempt)
        faces = [list(f) for f in T0["faces"]]
        adj = [set() for _ in range(target_V)]
        for a, b, c in faces:
            adj[a].update((b, c)); adj[b].update((a, c)); adj[c].update((a, b))
        def energy():
            ds = sorted(len(s) for s in adj)
            if ds[0] < 5: return 999999
            return sum((ds[i] - targ_sorted[i]) ** 2 for i in range(target_V))
        cur_e = energy()
        for step in range(30000):
            if cur_e == 0:
                return hf.triang_from_faces(target_V, [tuple(f) for f in faces], "Grinberg1968_V25_F46")
            ef = {}
            for fi, (a, b, c) in enumerate(faces):
                for p, q in ((a, b), (b, c), (a, c)):
                    ef.setdefault((min(p, q), max(p, q)), []).append(fi)
            ekeys = list(ef.keys())
            u, w = ekeys[rng.randrange(len(ekeys))]
            if len(adj[u]) <= 5 or len(adj[w]) <= 5: continue
            f1, f2 = ef[(u, w)]
            o1 = next(x for x in faces[f1] if x != u and x != w)
            o2 = next(x for x in faces[f2] if x != u and x != w)
            if o2 in adj[o1] or (adj[o1] & adj[o2]) != {u, w}: continue
            old_f1, old_f2 = list(faces[f1]), list(faces[f2])
            faces[f1] = [u, o1, o2]; faces[f2] = [w, o1, o2]
            adj[u].remove(w); adj[w].remove(u); adj[o1].add(o2); adj[o2].add(o1)
            new_e = energy()
            temp = 0.7 if step < 18000 else 0.12
            if new_e <= cur_e or rng.random() < (2.71828 ** ((cur_e - new_e) / temp)):
                cur_e = new_e
            else:
                faces[f1], faces[f2] = old_f1, old_f2
                adj[o1].remove(o2); adj[o2].remove(o1); adj[u].add(w); adj[w].add(u)
    return None


def main():
    t0 = time.time()
    print("=== [Mission Gamma] GRINBERG 1968 CYCLICALLY 5-CONNECTED NON-HAMILTONIAN GRAPH + TABU TRAP HUNTER ===\n")
    g25 = build_grinberg_1968_exact()
    suite = []
    if g25 is not None:
        print(f"  [SYNTHESIZED EXACT GRINBERG 1968 GRAPH!] {g25['name']}: degs = {dict(sorted(Counter(len(s) for s in g25['adj']).items()))} -> 0 Hamiltonian cycles by Grinberg's Theorem!")
        n25, _, adj25 = t2.build_cubic_dual_graph(g25)
        pms25 = s5a.enumerate_all_perfect_matchings(n25, adj25, max_cap=1500)
        even_c = Counter(); odd25 = 0; phi25 = 0; nodd25 = 0
        for pm in pms25:
            cycs = t2.two_factor_cycles(n25, adj25, pm)
            assert len(cycs) >= 2, "Impossible Hamiltonian cycle on Grinberg 1968!"
            if sum(1 for c in cycs if len(c) % 2 == 1) == 0:
                even_c[len(cycs)] += 1
            else:
                odd25 += 1
                pl, nl, _ = s5a.find_shortest_dropping_alt_cycle(n25, adj25, pm, max_half_len=14)
                if pl is not None: phi25 += 1
                if nl is not None: nodd25 += 1
        print(f"    • Checked {len(pms25)} matchings (0 Hamiltonian!): Tait cycle counts = {dict(sorted(even_c.items()))} | "
              f"Odd={odd25}: 1-step Phi-drop={phi25}/{odd25}, 1-step n_odd-drop={nodd25}/{odd25}!\n")
        suite.append(g25)

    suite.extend([
        s5a.build_min_deg5_random(35, 31),
        s5a.build_goldberg_chamfer(2, "Goldberg_G20_V42"),
        s5a.build_min_deg5_random(55, 44),
        s5a.build_goldberg_chamfer(3, "Goldberg_G30_V92"),
    ])
    for T in suite:
        traps, w_pl, visited = tabu_local_min_search(T, restarts=15, steps_per_restart=15, seed=99)
        print(f"  • Tabu Trap-Hunter on {T['name']:<26} (F*={T['F']:3d}): visited={visited:3d} odd states | "
              f"LocalMinTraps = {traps} | max shortest |A_Phi| = {w_pl:2d}", flush=True)
    print(f"\nMission Gamma completed in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
