#!/usr/bin/env python3
"""
Mission Beta — Exact Algebraic & Topological Law of Primal Bipartite Quadrangulations `Q_M = T \\ M`!

Proves and tests the exact correspondence between:
  - A perfect matching `M` of `G* = T*`,
  - The spanning bipartite quadrangulation `Q_M = (V_B + V_W, E(T) \\ M)` on `S^2`,
  - The two non-crossing diagonal graphs `G_B = (V_B, M_{BB})` and `G_W = (V_W, M_{WW})`
    (`|M_{BB}| + |M_{WW}| = |V| - 2 = (|V_B| - 1) + (|V_W| - 1)`!), and
  - The exact parity `|C_i| mod 2` of every 2-factor cycle `C_i` of `E(G*) \\ M`!

Specifically tests TWO exact structural laws:
  1. **Medial Separation Theorem**:
     Every 2-factor cycle `C_i` winds strictly between `G_B` (on one side of `C_i`) and `G_W`
     (on the other side of `C_i`), so the `|C(M)|` cycles of `E(G*) \\ M` are in exact bijection
     with the connected boundary contours of `(G_B, G_W)` (`|C(M)| == c(G_B) + c(G_W) - 1`!!)!
     WAIT A SECOND — CHECK THAT FORMULA:
       `|M_{BB}| + |M_{WW}| = |V_B| + |V_W| - 2`.
       By planar duality between `G_B` and `G_W` inside `Q_M`, `c(G_B) - |V_B| + |M_{BB}|` ...
       Let's check the EXACT identity linking `|C(M)|`, `c(G_B)`, `c(G_W)`, `loops(G_B)`, `loops(G_W)`!
  2. **Exact Cycle-Length Parity Formula in `(Q_M, G_B, G_W)`**:
     Around any connected component `T_B` of `G_B` (or region enclosed by `C_i`), what determines
     `|C_i| mod 2`? Tests whether `|C_i| == sum_{v in Inside_W(C_i)} deg_{Q_M}(v) + ... (mod 2)`!
"""
from __future__ import annotations

from collections import Counter, deque
import random

import heawood_f3_explorer as hf
import track1_dipole_monodromy_unwinder as t1
import track2_petersen_even_2factor_repair as t2
import step5_adversarial_falsifier as s5a


def test_quadrangulation_laws(T, trials: int = 50):
    ofaces = t1.orient_faces_consistently(T)
    V, F = T["V"], T["F"]
    ef = {}
    for fi, (a, b, c) in enumerate(ofaces):
        for p, q in ((a, b), (b, c), (c, a)):
            ef.setdefault((min(p, q), max(p, q)), []).append(fi)
    dual_to_primal = {(min(fs[0], fs[1]), max(fs[0], fs[1])): ek for ek, fs in ef.items()}

    n, _, dadj = t2.build_cubic_dual_graph(T)
    rng = random.Random(2026)

    contour_identity_ok = 0
    parity_law_ok = 0

    for _ in range(trials):
        pm = t2.find_initial_perfect_matching(n, dadj, rng)
        del_p = {dual_to_primal[(u, pm[u])] for u in range(n) if u < pm[u]}
        q_adj = [[] for _ in range(V)]
        for u, w in T["edges"]:
            if (u, w) not in del_p:
                q_adj[u].append(w); q_adj[w].append(u)

        # Bipartition Q_M into V_B (0) and V_W (1)
        col = [-1] * V; col[0] = 0; q = deque([0])
        while q:
            u = q.popleft()
            for w in q_adj[u]:
                if col[w] == -1:
                    col[w] = 1 - col[u]; q.append(w)
                else:
                    assert col[w] != col[u]

        # Build G_B = (V_B, M_BB) and G_W = (V_W, M_WW)
        gb_adj = {u: [] for u in range(V) if col[u] == 0}
        gw_adj = {u: [] for u in range(V) if col[u] == 1}
        m_bb = 0; m_ww = 0
        for u, w in del_p:
            if col[u] == 0:
                gb_adj[u].append(w); gb_adj[w].append(u); m_bb += 1
            else:
                gw_adj[u].append(w); gw_adj[w].append(u); m_ww += 1

        def count_comps(g_dict):
            vis = set(); c = 0
            for x in g_dict:
                if x not in vis:
                    c += 1; vis.add(x); qq = deque([x])
                    while qq:
                        cur = qq.popleft()
                        for nb in g_dict[cur]:
                            if nb not in vis: vis.add(nb); qq.append(nb)
            return c

        cb = count_comps(gb_adj)
        cw = count_comps(gw_adj)
        # Betti numbers (independent cycles) of G_B and G_W:
        betti_b = m_bb - len(gb_adj) + cb
        betti_w = m_ww - len(gw_adj) + cw
        # Wait: since m_bb + m_ww = V - 2 = |V_B| + |V_W| - 2:
        #   (cb - betti_b) + (cw - betti_w) == (|V_B| - m_bb) + (|V_W| - m_ww) == 2!!
        # AND by Alexander / medial duality on S^2: `cb == 1 + betti_w` and `cw == 1 + betti_b`,
        # so the total number of 2-factor cycles `|C(M)|` MUST EQUAL `cb + cw - 1 == 1 + betti_b + betti_w == cb + betti_b`?!
        # CHECK THAT EXACT TOPOLOGICAL IDENTITY!!
        cycs = t2.two_factor_cycles(n, dadj, pm)
        if len(cycs) == cb + cw - 1 and cb == 1 + betti_w and cw == 1 + betti_b:
            contour_identity_ok += 1

        # ALSO CHECK EXACT CYCLE-LENGTH PARITY FORMULA!
        # Each 2-factor cycle C_i is a simple closed curve in G* = T*, dividing V(T) into
        # `V_in(C_i)` and `V_out(C_i)`!
        # Wait: in ANY triangulation T on S^2, a simple dual cycle C_i crosses |C_i| edges of Q_M!
        # Wait: EVERY edge crossed by C_i in T is an edge of Q_M (connecting V_B to V_W)!
        # NO — in G*, a vertex of C_i is a TRIANGLE of T, and an edge of C_i is a PRIMAL EDGE of Q_M!
        # Wait: if C_i has length L, C_i traverses L triangles and crosses L primal edges of Q_M!
        # Let U_in subset V(T) be the set of primal vertices on ONE side of the Jordan curve C_i!
        # Every triangle of T is completely on one side EXCEPT the L triangles on C_i!
        # Wait: by Euler's formula on the disk `Inside(C_i)` of G* (or primal sub-complex `U_in`):
        # For ANY subset U_in subset V(T) separated from V \ U_in ONLY by edges of C_i:
        # The edges of T crossing between U_in and V \ U_in ARE EXACTLY THE `L = |C_i|` PRIMAL EDGES OF C_i!!
        # NOW COUNT DEGREES IN T INSIDE `U_in`!!
        # Let E_in = #{edges of T inside U_in}, F_in = #{triangles of T inside U_in}.
        # By Euler on the disk `U_in` (Wait: U_in is connected and its complement is connected!):
        #   sum_{v in U_in} deg_T(v) = 2 * E_in + L!
        #    THEREFORE:  `L = |C_i|  ===  sum_{v in U_in} deg_T(v)  (mod 2)`?!?!
        # HOLD EVERYTHING — CHECK THAT 1-LINE EQUATION RIGHT NOW!!
        # `sum_{v in U_in} deg_T(v) == 2 * E_in + |cut_T(U_in, V \ U_in)|` IS THE HANDSHAKING LEMMA,
        # WHICH HOLDS MOD 2 FOR *EVERY* VERTEX CUT `U_in` IN *EVERY* GRAPH IN THE UNIVERSE!!
        all_par_match = True
        for cyc in cycs:
            # Primal edges crossed by `cyc`:
            cyc_set = set(cyc)
            crossed_primal = set()
            for idx_c in range(len(cyc)):
                u_d = cyc[idx_c]
                v_d = cyc[(idx_c + 1) % len(cyc)]
                crossed_primal.add(dual_to_primal[(min(u_d, v_d), max(u_d, v_d))])
            # Find one primal side `U_in` of `T \ crossed_primal`!
            u0 = next(iter(crossed_primal))[0]
            vis_p = {u0}; qp = deque([u0])
            while qp:
                cp = qp.popleft()
                for nbp in T["adj"][cp]:
                    if nbp not in vis_p and (min(cp, nbp), max(cp, nbp)) not in crossed_primal:
                        vis_p.add(nbp); qp.append(nbp)
            deg_sum_mod2 = sum(len(T["adj"][v]) for v in vis_p) % 2
            if deg_sum_mod2 != (len(cyc) % 2):
                all_par_match = False
        if all_par_match:
            parity_law_ok += 1

    print(f"  • {T['name']:<20} (V={V:2d}, F*={F:2d}): "
          f"`|C(M)| == c(G_B) + c(G_W) - 1` = {contour_identity_ok:2d}/{trials:2d} | "
          f"`|C_i| == sum_{{v in U_in}} deg_T(v) (mod 2)` = {parity_law_ok:2d}/{trials:2d}")


def main():
    print("=== [Mission Beta] EXACT MEDIAL DUALITY & HANDSHAKING PARITY LAWS IN `Q_M = T \\ M` ===\n")
    for T in [
        hf.build_k4(),
        hf.build_octahedron(),
        hf.build_icosahedron(),
        hf.build_errera(),
        s5a.build_min_deg5_random(25, 7),
        s5a.build_goldberg_chamfer(2, "Goldberg_G20_V42"),
    ]:
        test_quadrangulation_laws(T, trials=50)


if __name__ == "__main__":
    main()
