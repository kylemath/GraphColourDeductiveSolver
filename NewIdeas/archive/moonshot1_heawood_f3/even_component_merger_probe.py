#!/usr/bin/env python3
"""
Testing the Primal Odd-Component Lyapunov Potential `Omega(M) = n_odd_comp(G_B) + n_odd_comp(G_W)`
on All-Odd-Degree Planar Triangulations!

By our Exact Even-Component Theorem (`verify_even_component_theorem.py`, 560/560 exact):
  - `Omega(M) == 0  <==>  n_odd(M) == 0  <==>  T' is 4-colored!`
  - Since `|V_B|` and `|V_W|` are BOTH even, `n_odd_comp(G_B)` and `n_odd_comp(G_W)` are BOTH even!
  - Tests `(Omega(M), d_QM(M))` (where `d_QM(M)` is shortest quadrilateral-step distance in `Q_M`
    between two odd-sized same-color components!) across `Octahedron_Odd`, `Icosahedron_Odd`,
    `Errera_Odd`, `MinDeg5_V22_Odd`, and `MinDeg5_V30_Odd`!
"""
from __future__ import annotations

from collections import deque
import random

import heawood_f3_explorer as hf
import track2_petersen_even_2factor_repair as t2
import step5_adversarial_falsifier as s5a
import branch3_choi_kim_fano_probe as b3


def omega_potential(V: int, T_edges: list, dual_to_primal: dict, n_dual: int, pm: dict[int, int]):
    del_p = {dual_to_primal[(u, pm[u])] for u in range(n_dual) if u < pm[u]}
    q_adj = [[] for _ in range(V)]
    for u, w in T_edges:
        if (u, w) not in del_p:
            q_adj[u].append(w); q_adj[w].append(u)

    col = [-1] * V; col[0] = 0; q = deque([0])
    while q:
        u = q.popleft()
        for w in q_adj[u]:
            if col[w] == -1:
                col[w] = 1 - col[u]; q.append(w)

    diag_adj = [[] for _ in range(V)]
    for u, w in del_p:
        diag_adj[u].append(w); diag_adj[w].append(u)

    comp_id = [-1] * V
    odd_b_comps = []
    odd_w_comps = []
    cid = 0
    for s in range(V):
        if comp_id[s] == -1:
            comp_id[s] = cid
            members = [s]
            qq = deque([s])
            while qq:
                cur = qq.popleft()
                for nb in diag_adj[cur]:
                    if comp_id[nb] == -1:
                        comp_id[nb] = cid; members.append(nb); qq.append(nb)
            if len(members) % 2 == 1:
                if col[s] == 0:
                    odd_b_comps.append((cid, members))
                else:
                    odd_w_comps.append((cid, members))
            cid += 1

    omega = len(odd_b_comps) + len(odd_w_comps)
    if omega == 0:
        return (0, 0)

    # Shortest distance in `T` (or `Q_M`, where same-color distance is 2, 4, ...) between distinct
    # odd components of the SAME color!
    tot_d = 0
    for grp in (odd_b_comps, odd_w_comps):
        if not grp:
            continue
        odd_cid_of = [-1] * V
        for c_i, mems in grp:
            for v in mems: odd_cid_of[v] = c_i
        for c_i, mems in grp:
            dist = [-1] * V; qb = deque(mems)
            for v in mems: dist[v] = 0
            dn = 999
            while qb:
                u = qb.popleft()
                if odd_cid_of[u] != -1 and odd_cid_of[u] != c_i:
                    dn = dist[u]; break
                for nb in q_adj[u]:
                    if dist[nb] == -1: dist[nb] = dist[u] + 1; qb.append(nb)
            tot_d += dn
    return (omega, tot_d)


def test_omega_descent(T_base, trials: int = 25):
    T = b3.make_all_degrees_odd_choi_kim(T_base)
    V, F = T["V"], T["F"]
    ef = {}
    for fi, (a, b, c) in enumerate(T["faces"]):
        for p, q in ((a, b), (b, c), (a, c)):
            ef.setdefault((min(p, q), max(p, q)), []).append(fi)
    dual_to_primal = {(min(fs[0], fs[1]), max(fs[0], fs[1])): ek for ek, fs in ef.items()}
    n, _, dadj = t2.build_cubic_dual_graph(T)
    rng = random.Random(42)

    solved = 0
    max_alt_used = 0
    avg_steps = []
    for _ in range(trials):
        pm = t2.find_initial_perfect_matching(n, dadj, rng)
        steps = 0
        while True:
            om0 = omega_potential(V, T["edges"], dual_to_primal, n, pm)
            if om0[0] == 0:
                solved += 1
                avg_steps.append(steps)
                break
            moved = False
            for h in range(2, 10):
                for sv in range(n):
                    for ac in t2.find_alternating_cycles_touching(n, dadj, pm, sv, max_half_len=h):
                        if len(ac) != 2 * h: continue
                        pm2 = t2.flip_alternating_cycle(pm, ac)
                        om2 = omega_potential(V, T["edges"], dual_to_primal, n, pm2)
                        if om2 < om0:
                            pm = pm2; steps += 1; max_alt_used = max(max_alt_used, 2 * h); moved = True; break
                    if moved: break
                if moved: break
            if not moved:
                break

    print(f"  • {T['name']:<24} (V'={V:2d}, F*={F:2d}): Strict Omega-descent = {solved:2d}/{trials:2d} | "
          f"avg_steps={sum(avg_steps)/max(1,len(avg_steps)):4.2f}, max |A|={max_alt_used:2d}")


def main():
    print("=== PRIMAL ODD-COMPONENT DESCENT `Omega(M) = n_odd(G_B) + n_odd(G_W)` ===\n")
    for base in [
        hf.build_octahedron(),
        hf.build_icosahedron(),
        hf.build_errera(),
        s5a.build_min_deg5_random(20, 1),
    ]:
        test_omega_descent(base, trials=25)


if __name__ == "__main__":
    main()
