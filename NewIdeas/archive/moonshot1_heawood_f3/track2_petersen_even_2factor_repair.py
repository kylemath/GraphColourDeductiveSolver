#!/usr/bin/env python3
"""
Moonshot 1 — Track 2: Petersen 2-Factor -> Even 2-Factor Parity Repair Dynamics

Recall Discovery #1:
  3 * N_Heawood(T)  =  sum_{P in P_even(T)} 2^(|P| - 1),
where P_even(T) corresponds bijectively to **even-cycle 2-factors** of the dual cubic graph T*
(complements of perfect matchings M of T* whose 2-factor E(T*) \\ M has n_odd(M) = 0 odd cycles!).

By **Petersen's 1891 Theorem** (1-page elementary proof, ZERO 4CT!), EVERY bridgeless cubic graph
already possesses a perfect matching M (hence a 2-factor with an EVEN number of odd cycles:
n_odd(M) in {0, 2, 4, ...}).

Tests on:
  - K_4*, Octahedron* (Cube), Icosahedron* (Dodecahedron)
  - Errera* (F=30), MinDeg5Barrel* (F=40)
  - **TutteDual* (F=46 — Tutte's non-Hamiltonian planar cubic graph, where k=2 Hamiltonian cycles
    DO NOT EXIST, forcing k >= 3 multi-cycle even 2-factors!!)**
  - Random planar cubic duals up to F=66 (V=35)
  - Non-planar controls: **Petersen Snark** (K_6_RP2*, F=10) & **Heawood K_7_Torus*** (F=14)!

Probes:
  1. Starting from arbitrary Petersen perfect matchings M of T*, can M-alternating cycle swaps
     (`M -> M ^ C_alt`) eliminate 100% of odd 2-factor cycles (`n_odd -> 0`) across ALL planar
     cubic duals (including Tutte's non-Hamiltonian graph)?
  2. What is the **minimum alternating-cycle length** needed to strictly decrease `n_odd(M)`,
     and WHY does every alternating cycle on the Petersen snark preserve `n_odd = 2` (`(5,5) -> (5,5)`)?
"""
from __future__ import annotations

from collections import Counter, deque
import random
import time

import heawood_f3_explorer as hf
import dipole_anatomy_and_monodromy as dam
import track1_dipole_monodromy_unwinder as t1


def build_cubic_dual_graph(T):
    """Extracts the cubic dual graph G* = (0..F-1, edges_star)."""
    F = T["F"]
    ef = {}
    for fi, (a, b, c) in enumerate(T["faces"]):
        for p, q in ((a, b), (b, c), (a, c)):
            ek = (min(p, q), max(p, q))
            ef.setdefault(ek, []).append(fi)
    edges = []
    adj = [[] for _ in range(F)]
    for fs in ef.values():
        u, v = fs[0], fs[1]
        e = (min(u, v), max(u, v))
        edges.append(e)
        adj[u].append(v)
        adj[v].append(u)
    return F, edges, adj


def find_initial_perfect_matching(n: int, adj: list[list[int]], rng: random.Random) -> dict[int, int]:
    """Finds a random perfect matching in a bridgeless cubic graph via augmenting paths (Edmonds/DFS on randomized order)."""
    # For n <= 80 cubic bridgeless, randomized augmenting / backtracking with blossom-friendly DFS finds one in <1ms!
    # Use exact Edmonds blossom algorithm (compact 45-line implementation) so it NEVER fails on non-bipartite cubic graphs!
    match = [-1] * n
    order = list(range(n))
    rng.shuffle(order)
    adj_shuf = [list(nb) for nb in adj]
    for nb in adj_shuf:
        rng.shuffle(nb)
    for u in order:
        if match[u] == -1:
            for v in adj_shuf[u]:
                if match[v] == -1:
                    match[u] = v; match[v] = u; break

    def lca(base, p, a, b):
        used = [False] * n
        while True:
            a = base[a]; used[a] = True
            if match[a] == -1: break
            a = p[match[a]]
        while True:
            b = base[b]
            if used[b]: return b
            b = p[match[b]]

    def mark_path(base, blossom, p, v, b, children):
        while base[v] != b:
            blossom[base[v]] = blossom[base[match[v]]] = True
            p[v] = children
            children = match[v]
            v = p[match[v]]

    def find_path(root):
        used = [False] * n
        p = [-1] * n
        base = list(range(n))
        q = deque([root])
        used[root] = True
        while q:
            v = q.popleft()
            for to in adj_shuf[v]:
                if base[v] == base[to] or match[v] == to:
                    continue
                if to == root or (match[to] != -1 and p[match[to]] != -1):
                    curbase = lca(base, p, v, to)
                    blossom = [False] * n
                    mark_path(base, blossom, p, v, curbase, to)
                    mark_path(base, blossom, p, to, curbase, v)
                    for i in range(n):
                        if blossom[base[i]]:
                            base[i] = curbase
                            if not used[i]:
                                used[i] = True; q.append(i)
                elif p[to] == -1:
                    p[to] = v
                    if match[to] == -1:
                        return p, to
                    to_m = match[to]
                    used[to_m] = True; q.append(to_m)
        return p, -1

    for i in order:
        if match[i] == -1:
            p, last = find_path(i)
            assert last != -1, "Petersen theorem violated?! Graph not bridgeless!"
            v = last
            while v != -1:
                pv = p[v]
                nv = match[pv]
                match[v] = pv; match[pv] = v
                v = nv
    return {u: match[u] for u in range(n)}


def two_factor_cycles(n: int, adj: list[list[int]], match: dict[int, int]):
    """Returns list of cycles in E \\ M."""
    vis = [False] * n
    cycles = []
    for s in range(n):
        if not vis[s]:
            cyc = []
            cur = s
            prev = -1
            while not vis[cur]:
                vis[cur] = True
                cyc.append(cur)
                nbs = [nb for nb in adj[cur] if nb != match[cur] and nb != prev]
                prev = cur
                cur = nbs[0]
            cycles.append(cyc)
    return cycles


def find_alternating_cycles_touching(n: int, adj: list[list[int]], match: dict[int, int], start_v: int, max_half_len: int = 7):
    """
    Finds simple M-alternating cycles passing through `start_v` of length <= 2 * max_half_len!
    Starts with matched edge (start_v, m0), then alternates unmatched -> matched -> ... back to start_v!
    """
    m0 = match[start_v]
    found = []

    def dfs(cur: int, visited: set[int], edges_used: list[tuple[int, int]], depth: int):
        # From `cur` (entered via matched edge), take an UNMATCHED edge to `nxt`
        for nxt in adj[cur]:
            if nxt == match[cur]:
                continue
            e_un = (min(cur, nxt), max(cur, nxt))
            if nxt == start_v:
                found.append(edges_used + [e_un])
                continue
            if depth >= max_half_len or nxt in visited:
                continue
            m_nxt = match[nxt]
            if m_nxt in visited:
                continue
            e_ma = (min(nxt, m_nxt), max(nxt, m_nxt))
            visited.add(nxt); visited.add(m_nxt)
            dfs(m_nxt, visited, edges_used + [e_un, e_ma], depth + 1)
            visited.remove(nxt); visited.remove(m_nxt)

    e0 = (min(start_v, m0), max(start_v, m0))
    dfs(m0, {start_v, m0}, [e0], 1)
    return found


def flip_alternating_cycle(match: dict[int, int], cyc_edges: list[tuple[int, int]]) -> dict[int, int]:
    new_m = dict(match)
    # Unmatched edges in cyc_edges (indices 1, 3, 5, ...) become matched!
    for idx in range(1, len(cyc_edges), 2):
        u, v = cyc_edges[idx]
        new_m[u] = v
        new_m[v] = u
    return new_m


def test_even_2factor_repair(T, trials: int = 30, seed: int = 42):
    rng = random.Random(seed)
    n, _, adj = build_cubic_dual_graph(T)
    init_even = 0
    repaired = 0
    final_cycle_counts = Counter()
    drop_alt_lengths = []

    for tr in range(trials):
        match = find_initial_perfect_matching(n, adj, rng)
        cycs = two_factor_cycles(n, adj, match)
        n_odd = sum(1 for c in cycs if len(c) % 2 == 1)
        if n_odd == 0:
            init_even += 1
            repaired += 1
            final_cycle_counts[len(cycs)] += 1
            continue

        # Repair loop: greedily apply M-alternating cycles touching an odd 2-factor cycle
        # that reduce `n_odd` (or diffuse on plateaus if needed)!
        for _step in range(50):
            cycs = two_factor_cycles(n, adj, match)
            odd_cycs = [c for c in cycs if len(c) % 2 == 1]
            n_odd = len(odd_cycs)
            if n_odd == 0:
                break
            improved = False
            plateau_cands = []
            # Search short alternating cycles (length 4..14) rooted on vertices of the smallest odd cycle
            odd_cycs.sort(key=len)
            verts_try = list(odd_cycs[0])
            rng.shuffle(verts_try)
            for sv in verts_try[:8]:
                alts = find_alternating_cycles_touching(n, adj, match, sv, max_half_len=6)
                alts.sort(key=len)
                for ac in alts:
                    m2 = flip_alternating_cycle(match, ac)
                    c2 = two_factor_cycles(n, adj, m2)
                    no2 = sum(1 for c in c2 if len(c) % 2 == 1)
                    if no2 < n_odd:
                        match = m2
                        drop_alt_lengths.append(len(ac))
                        improved = True
                        break
                    elif no2 == n_odd and len(plateau_cands) < 20:
                        plateau_cands.append(m2)
                if improved:
                    break
            if not improved:
                if plateau_cands:
                    match = rng.choice(plateau_cands)
                else:
                    break

        cycs_fin = two_factor_cycles(n, adj, match)
        if sum(1 for c in cycs_fin if len(c) % 2 == 1) == 0:
            repaired += 1
            final_cycle_counts[len(cycs_fin)] += 1

    return {
        "init_even": init_even,
        "repaired": repaired,
        "trials": trials,
        "final_c_hist": dict(sorted(final_cycle_counts.items())),
        "max_alt_len": max(drop_alt_lengths) if drop_alt_lengths else 0,
        "avg_alt_len": round(sum(drop_alt_lengths) / len(drop_alt_lengths), 1) if drop_alt_lengths else 0.0,
    }


def main():
    t0 = time.time()
    suite = [
        hf.build_k4(),
        hf.build_octahedron(),
        hf.build_icosahedron(),
        hf.build_errera(),
        t1.build_kittell(),
        t1.build_tutte_cubic_and_dual(),
        hf.build_random_planar_triangulation(20, 101, "RandPlanar_V20"),
        hf.build_random_planar_triangulation(30, 102, "RandPlanar_V30"),
        hf.build_random_planar_triangulation(35, 103, "RandPlanar_V35"),
        dam.build_k6_rp2(),
        hf.build_k7_torus(),
    ]
    print("=== TRACK 2: PETERSEN 2-FACTOR -> EVEN 2-FACTOR PARITY REPAIR (INCLUDING TUTTE NON-HAMILTONIAN!) ===\n")
    print(f"{'Graph':<20} | {'V':>2} {'F*':>3} | {'InitEven':>8} | {'Repaired':>8} | {'AvgAlt':>6} {'MaxAlt':>6} | Even 2-Factor #Cycles Hist")
    print("-" * 102)
    for T in suite:
        r = test_even_2factor_repair(T, trials=30, seed=42)
        i_str = f"{r['init_even']:2d}/{r['trials']:2d}"
        p_str = f"{r['repaired']:2d}/{r['trials']:2d}"
        print(f"{T['name']:<20} | {T['V']:2d} {T['F']:3d} | {i_str:>8} | {p_str:>8} | "
              f"{r['avg_alt_len']:6.1f} {r['max_alt_len']:6d} | {r['final_c_hist']}")
    print(f"\nTrack 2 completed in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
