#!/usr/bin/env python3
"""
TRACK B (Analytic Proof Engine — Testing Lemma B.1 & Free-Bipartition Kempe Unlocking on Tangles!):

We just proved unconditionally on paper:
  **Lemma B.1 (Filled-Kempe Jordan Lemma):**
    Given a Regime B state `(T, xy, c)` lifted to a proper 4-coloring `phi : V(T) -> {0,1,2,3}` of
    `T \\ {xy}` with `phi(x) = phi(y) = 0` and `c = 1_{phi in {2,3}}`:
    If EITHER `y not in K_{x,02}(phi)` OR `y not in K_{x,03}(phi)`, then setting
    `S = V(T) \\ U_y` (where `U_y` is the component of `T \\ K_{x,0i}` containing `y`) IMMEDIATELY
    gives a valid connected & co-connected bond repair `S` (`x in S, y not in S`) with `n_odd = 0`!

Now notice the FREE INTERNAL GAUGE GROUP of `c`:
  Before applying Lemma B.1, `T[c=0] \\ {xy}` has connected components `L_0 (containing x,y), L_1, ..., L_p`,
  and `T[c=1]` has connected components `W_1, ..., W_q`.
  Independently swapping `0 <-> 1` on any subset of `{L_1, ..., L_p}` and `2 <-> 3` on any subset of
  `{W_1, ..., W_q}` leaves `c` **100% UNCHANGED** (`0` polytope steps!) while giving `2^(p+q)` distinct
  4-colorings `phi_{eps, delta}` of `T \\ {xy}`!

THIS SCRIPT TESTS EXACTLY:
  1. How many Regime B states across Apollonian, Errera17, HelicalBarrels, Tutte46, and 4/5-cut splices
     are Kempe-locked under the initial lift `phi_0` (`y in K_{x,02}(phi_0) cap K_{x,03}(phi_0)`)?
  2. How many of those Kempe-locked states are IMMEDIATELY UNLOCKED IN 0 STEPS simply by choosing
     one of the `2^(p+q)` gauge-equivalent lifts `phi_{eps, delta}` of the SAME `c` (`Lemma B.1 + Free Gauge`)?!
  3. If ANY state remains locked across ALL `2^(p+q)` gauge lifts of `c` ("Super-Locked Tangle"!),
     extracts and prints the EXACT anatomy of its true bond repair `S` so we see the complete mechanism!
"""
from __future__ import annotations

from collections import Counter, defaultdict, deque
import subprocess

import heawood_f3_explorer as hf
import track2_petersen_even_2factor_repair as t2
import step5_adversarial_falsifier as s5a
import dissect_gp9_and_stress_planar as dg
import run_c_census_and_4cut_splices as rc


def enumerate_all_pms(n: int, adj: list[list[int]]) -> list[list[int]]:
    pms = []
    cur = [-1] * n

    def bt():
        best_u = -1
        best_c = 4
        cands = []
        for u in range(n):
            if cur[u] == -1:
                tmp = [w for w in adj[u] if cur[w] == -1]
                if not tmp:
                    return
                if len(tmp) < best_c:
                    best_c = len(tmp); best_u = u; cands = tmp
                    if best_c == 1:
                        break
        if best_u == -1:
            pms.append(list(cur))
            return
        for w in cands:
            cur[best_u] = w; cur[w] = best_u
            bt()
            cur[best_u] = -1; cur[w] = -1

    bt()
    return pms


def dual_pm_to_primal_team(T: dict, mate: list[int]) -> list[int]:
    """Converts a dual perfect matching `mate` on `T*` to canonical NMT `team : V(T) -> {0,1}` (`team[0] = 0`)."""
    V = T["V"]
    same_adj = defaultdict(list)
    ef = defaultdict(list)
    for fi, (a, b, g) in enumerate(T["faces"]):
        for u, w in ((a, b), (b, g), (g, a)):
            ef[(min(u, w), max(u, w))].append(fi)
    for (u, w), (f1, f2) in ef.items():
        is_same = 1 if mate[f1] == f2 else 0
        same_adj[u].append((w, is_same))
        same_adj[w].append((u, is_same))
    team = [-1] * V
    team[0] = 0
    q = deque([0])
    while q:
        u = q.popleft()
        for w, is_same in same_adj[u]:
            want = team[u] if is_same else (1 - team[u])
            if team[w] == -1:
                team[w] = want
                q.append(w)
            else:
                assert team[w] == want
    return team


def lift_regB_to_canonical_4col(T: dict, x0: int, y0: int, team: list[int]):
    """
    Given `team` where `team[x0] == team[y0]` (normalize so `team[x0] == team[y0] == 0`),
    computes connected components `L_0 (containing x0, y0), L_1..L_p` of `T[team=0] \\ {(x0,y0)}`
    and `W_1..W_q` of `T[team=1]`, plus base 2-colorings `phi_0` in `{0,1}` and `{2,3}`!
    """
    V = T["V"]
    if team[x0] == 1:
        team = [1 - b for b in team]
    assert team[x0] == 0 and team[y0] == 0

    adj_0 = [set() for _ in range(V)]
    adj_1 = [set() for _ in range(V)]
    for u in range(V):
        for w in T["adj"][u]:
            if team[u] == 0 and team[w] == 0 and not ({u, w} == {x0, y0}):
                adj_0[u].add(w)
            elif team[u] == 1 and team[w] == 1:
                adj_1[u].add(w)

    phi0 = [-1] * V
    L_other_comps = []
    vis = set()
    # First BFS from x0 in adj_0
    phi0[x0] = 0
    vis.add(x0)
    q = deque([x0])
    L0 = [x0]
    while q:
        u = q.popleft()
        for w in adj_0[u]:
            if w not in vis:
                vis.add(w); phi0[w] = 1 - phi0[u]; L0.append(w); q.append(w)
            else:
                assert phi0[w] == 1 - phi0[u]
    assert y0 in vis and phi0[y0] == 0, "In Regime B, x0 and y0 must lie at even distance in L0!"

    for s in range(V):
        if team[s] == 0 and s not in vis:
            comp = [s]; vis.add(s); phi0[s] = 0; q = deque([s])
            while q:
                u = q.popleft()
                for w in adj_0[u]:
                    if w not in vis:
                        vis.add(w); phi0[w] = 1 - phi0[u]; comp.append(w); q.append(w)
            L_other_comps.append(comp)

    W_comps = []
    for s in range(V):
        if team[s] == 1 and s not in vis:
            comp = [s]; vis.add(s); phi0[s] = 2; q = deque([s])
            while q:
                u = q.popleft()
                for w in adj_1[u]:
                    if w not in vis:
                        vis.add(w); phi0[w] = 5 - phi0[u]; comp.append(w); q.append(w)
            W_comps.append(comp)

    return team, phi0, L_other_comps, W_comps


def is_kempe_unlocked(T: dict, x0: int, y0: int, phi: list[int]) -> bool:
    """Returns True iff `y0 not in K_{x0, 02}(phi)` OR `y0 not in K_{x0, 03}(phi)` (so Lemma B.1 succeeds!)."""
    for target_c in (2, 3):
        vis = {x0}
        q = deque([x0])
        reached_y = False
        while q:
            u = q.popleft()
            if u == y0:
                reached_y = True
                break
            for w in T["adj"][u]:
                if {u, w} == {x0, y0}:
                    continue
                if w not in vis and phi[w] in (0, target_c):
                    vis.add(w)
                    q.append(w)
        if not reached_y:
            return True
    return False


def main():
    ico = hf.build_icosahedron()
    err = hf.build_errera()
    hb3 = dg.build_chiral_helical_barrel(3, [0, 0, 1], "HelicalBarrel_L3")
    ap2 = hf.triang_from_faces(
        12,
        [(0,1,4),(1,2,4),(2,0,4), (0,1,5),(1,3,5),(3,0,5), (0,2,6),(2,3,6),(3,0,6),
         (1,2,7),(2,3,7),(3,1,7)] if False else [],
        "unused"
    ) if False else None

    # Build test suite including Apollonian, Icosahedron, Errera17, HelicalBarrel, Tutte46, and 4/5-cut splices!
    test_Ts = [
        ico,
        err,
        hb3,
        rc.splice_planar_4cut(ico, err, 1, "Splice4Cut_Ico_Err"),
        dg.splice_planar_5cut(ico, err, 2, "Splice5Cut_Ico_Err", seed=42),
        s5a.build_min_deg5_random(18, 7001),
        s5a.build_min_deg5_random(19, 7002),
    ]
    # Also add Apollonian balanced gen 2 (V=20, F*=36) and spiral F=32
    f_ap = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    Vap = 4
    for _ in range(2):
        nf = []
        for a, b, g in f_ap:
            nf.extend([(a, b, Vap), (b, g, Vap), (g, a, Vap)]); Vap += 1
        f_ap = nf
    test_Ts.append(hf.triang_from_faces(Vap, f_ap, "Apollonian_Gen2_F36"))
    test_Ts.append(dg.build_certified_tutte_46_triangulation())

    tot_rb = 0
    unlocked_base = 0
    locked_base_unlocked_gauge = 0
    super_locked = 0
    super_locked_examples = []

    for T in test_Ts:
        n, dual_edges, adj = t2.build_cubic_dual_graph(T)
        # Map dual edge (f1, f2) to primal edge (x0, y0)
        ef = defaultdict(list)
        for fi, (a, b, g) in enumerate(T["faces"]):
            for u, w in ((a, b), (b, g), (g, a)):
                ef[(min(u, w), max(u, w))].append(fi)
        fpair_to_pedge = {(min(f1, f2), max(f1, f2)): e for e, (f1, f2) in ef.items()}

        pms = enumerate_all_pms(n, adj)
        tait_pms = []
        rb_states = []
        for m in pms:
            vis = [False] * n
            odd_cycs = []
            for s in range(n):
                if not vis[s]:
                    cyc = []; cur = s; prev = -1
                    while not vis[cur]:
                        vis[cur] = True; cyc.append(cur)
                        nxt = next(nb for nb in adj[cur] if nb != m[cur] and nb != prev)
                        prev, cur = cur, nxt
                    if len(cyc) & 1:
                        odd_cycs.append(set(cyc))
            if len(odd_cycs) == 0:
                tait_pms.append(m)
            elif len(odd_cycs) == 2:
                ub = next((u for u in odd_cycs[0] if m[u] in odd_cycs[1]), -1)
                if ub != -1:
                    rb_states.append((m, ub))

        g_base_ok = 0; g_gauge_ok = 0; g_super = 0
        for m, ub in rb_states:
            tot_rb += 1
            vb = m[ub]
            x0, y0 = fpair_to_pedge[(min(ub, vb), max(ub, vb))]
            team = dual_pm_to_primal_team(T, m)
            team_n, phi0, L_other, W_comps = lift_regB_to_canonical_4col(T, x0, y0, team)

            if is_kempe_unlocked(T, x0, y0, phi0):
                unlocked_base += 1
                g_base_ok += 1
                continue

            # Try all 2^(p+q) zero-cost internal gauge choices!
            k_free = len(L_other) + len(W_comps)
            assert k_free <= 16
            found_gauge = False
            for mask in range(1, 1 << k_free):
                phi_g = list(phi0)
                for idx_l, comp in enumerate(L_other):
                    if (mask >> idx_l) & 1:
                        for v in comp:
                            phi_g[v] = 1 - phi_g[v]
                for idx_w, comp in enumerate(W_comps):
                    if (mask >> (len(L_other) + idx_w)) & 1:
                        for v in comp:
                            phi_g[v] = 5 - phi_g[v]
                if is_kempe_unlocked(T, x0, y0, phi_g):
                    found_gauge = True
                    break

            if found_gauge:
                locked_base_unlocked_gauge += 1
                g_gauge_ok += 1
            else:
                super_locked += 1
                g_super += 1
                if len(super_locked_examples) < 5:
                    # Find an actual repairing Tait matching M* (with M ^ M* = 1 cycle through ub) and inspect S!
                    for ms in tait_pms:
                        if ms[ub] == vb:
                            continue
                        # Check 1 cycle
                        diff = [u for u in range(n) if m[u] != ms[u]]
                        vis_d = set(); c_d = diff[0]
                        while c_d not in vis_d:
                            vis_d.add(c_d); a_d = m[c_d]; vis_d.add(a_d); c_d = ms[a_d]
                        if len(vis_d) == len(diff):
                            team_s = dual_pm_to_primal_team(T, ms)
                            # Align S so x0 in S, y0 not in S
                            S1 = {v for v in range(T["V"]) if team_n[v] != team_s[v]}
                            S = S1 if (x0 in S1 and y0 not in S1) else (set(range(T["V"])) - S1)
                            assert x0 in S and y0 not in S
                            col_hist = Counter(phi0[v] for v in S)
                            super_locked_examples.append((T["name"], (x0, y0), len(L_other), len(W_comps), len(S), dict(col_hist), sorted(S)))
                            break
        print(f"  • `{T['name']:<30s}` (RegB={len(rb_states):4d}): LemmaB1_base={g_base_ok:4d}, "
              f"Gauge_unlocked={g_gauge_ok:3d}, SUPER_LOCKED={g_super:3d}")

    print("\n=== TRACK B GRAND SUMMARY: LEMMA B.1 + ZERO-COST GAUGE GROUP ===")
    print(f"  • Total Regime B states analyzed:         {tot_rb}")
    print(f"  • Proved directly by Lemma B.1 (base):    {unlocked_base} ({100.0*unlocked_base/tot_rb:.2f}%)")
    print(f"  • Unlocked by 0-cost free gauge flip:     {locked_base_unlocked_gauge} ({100.0*locked_base_unlocked_gauge/tot_rb:.2f}%)")
    print(f"  • SUPER-LOCKED (needs genuine multi-color S): {super_locked} ({100.0*super_locked/tot_rb:.2f}%)")
    for ex in super_locked_examples:
        print(f"    [SUPER-LOCKED ANATOMY] graph={ex[0]} xy={ex[1]} free_comps=(L:{ex[2]},W:{ex[3]}) |S|={ex[4]} phi0_colors_in_S={ex[5]} S={ex[6]}")


if __name__ == "__main__":
    main()
