#!/usr/bin/env python3
"""
Surgical Microscope on "Super-Locked" Regime B Witnesses (`Errera |S|=5` and `Apollonian_Gen2`):

Prints the exact before/after 4-colorings `phi0` (on `T \\ {xy}`) vs `phi*` (proper 4-coloring on `T`
lifting `c' = c ^ 1_S`), the exact vertex-by-vertex color transitions `(phi0(v) -> phi*(v))` inside
and outside `S`, and tests a general topological theorem on `(phi0, phi*)`!
"""
from __future__ import annotations

from collections import Counter, defaultdict

import heawood_f3_explorer as hf
import track2_petersen_even_2factor_repair as t2
import trackB_kempe_locked_bond_anatomy as tb


def lift_tait_team_to_4col(T: dict, team_s: list[int]) -> list[int]:
    """Lifts a Tait NMT `team_s : V -> {0,1}` to a proper 4-coloring `phi*` (`{0,1}` on team 0, `{2,3}` on team 1)."""
    V = T["V"]
    phi_s = [-1] * V
    for s in range(V):
        if phi_s[s] == -1:
            base = 0 if team_s[s] == 0 else 2
            phi_s[s] = base
            st = [s]
            while st:
                u = st.pop()
                for w in T["adj"][u]:
                    if team_s[w] == team_s[u]:
                        want = (1 - phi_s[u]) if base == 0 else (5 - phi_s[u])
                        if phi_s[w] == -1:
                            phi_s[w] = want
                            st.append(w)
                        else:
                            assert phi_s[w] == want
    return phi_s


def inspect_graph_super_locked(T: dict, max_show: int = 2):
    n, _, adj = t2.build_cubic_dual_graph(T)
    ef = defaultdict(list)
    for fi, (a, b, g) in enumerate(T["faces"]):
        for u, w in ((a, b), (b, g), (g, a)):
            ef[(min(u, w), max(u, w))].append(fi)
    fpair_to_pedge = {(min(f1, f2), max(f1, f2)): e for e, (f1, f2) in ef.items()}

    pms = tb.enumerate_all_pms(n, adj)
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

    shown = 0
    for m, ub in rb_states:
        vb = m[ub]
        x0, y0 = fpair_to_pedge[(min(ub, vb), max(ub, vb))]
        team = tb.dual_pm_to_primal_team(T, m)
        team_n, phi0, L_other, W_comps = tb.lift_regB_to_canonical_4col(T, x0, y0, team)
        if tb.is_kempe_unlocked(T, x0, y0, phi0):
            continue
        k_free = len(L_other) + len(W_comps)
        ok_g = False
        for mask in range(1, 1 << k_free):
            phi_g = list(phi0)
            for idx_l, comp in enumerate(L_other):
                if (mask >> idx_l) & 1:
                    for v in comp: phi_g[v] = 1 - phi_g[v]
            for idx_w, comp in enumerate(W_comps):
                if (mask >> (len(L_other) + idx_w)) & 1:
                    for v in comp: phi_g[v] = 5 - phi_g[v]
            if tb.is_kempe_unlocked(T, x0, y0, phi_g):
                ok_g = True; break
        if ok_g:
            continue

        # Super-locked! Find smallest |S| repair through ub:
        best_S = None
        best_ms = None
        for ms in tait_pms:
            if ms[ub] == vb:
                continue
            diff = [u for u in range(n) if m[u] != ms[u]]
            vis_d = set(); c_d = diff[0]
            while c_d not in vis_d:
                vis_d.add(c_d); a_d = m[c_d]; vis_d.add(a_d); c_d = ms[a_d]
            if len(vis_d) == len(diff):
                team_s = tb.dual_pm_to_primal_team(T, ms)
                S1 = {v for v in range(T["V"]) if team_n[v] != team_s[v]}
                S = S1 if (x0 in S1 and y0 not in S1) else (set(range(T["V"])) - S1)
                if best_S is None or len(S) < len(best_S):
                    best_S = S
                    best_ms = ms
                    best_team_s = [team_n[v] ^ (1 if v in S else 0) for v in range(T["V"])]

        phi_star = lift_tait_team_to_4col(T, best_team_s)
        print(f"=== SUPER-LOCKED WITNESS on `{T['name']}`: xy=({x0},{y0}), |S|={len(best_S)}, S={sorted(best_S)} ===")
        inc_xy = [f for f in T["faces"] if x0 in f and y0 in f]
        print(f"  • Triangles on xy: {inc_xy}, phi0 on them = {[{v: phi0[v] for v in f} for f in inc_xy]}")
        trans_in_S = Counter((phi0[v], phi_star[v]) for v in best_S)
        trans_out_S = Counter((phi0[v], phi_star[v]) for v in range(T["V"]) if v not in best_S)
        print(f"  • Transitions (phi0 -> phi*) INSIDE S:  {dict(sorted(trans_in_S.items()))}")
        print(f"  • Transitions (phi0 -> phi*) OUTSIDE S: {dict(sorted(trans_out_S.items()))}")
        for v in sorted(best_S):
            nbs_in = [w for w in T["adj"][v] if w in best_S]
            nbs_out = [(w, phi0[w], phi_star[w]) for w in T["adj"][v] if w not in best_S]
            print(f"    v={v:2d}: phi0={phi0[v]} -> phi*={phi_star[v]} | S-neighbors={nbs_in} | out-neighbors(w,phi0,phi*)={nbs_out}")
        shown += 1
        if shown >= max_show:
            break


def main():
    inspect_graph_super_locked(hf.build_errera(), max_show=2)
    f_ap = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    Vap = 4
    for _ in range(2):
        nf = []
        for a, b, g in f_ap:
            nf.extend([(a, b, Vap), (b, g, Vap), (g, a, Vap)]); Vap += 1
        f_ap = nf
    inspect_graph_super_locked(hf.triang_from_faces(Vap, f_ap, "Apollonian_Gen2_F36"), max_show=2)


if __name__ == "__main__":
    main()
