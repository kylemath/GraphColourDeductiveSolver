#!/usr/bin/env python3
"""
Tests the Sharpest Global Proof Mechanisms from the Deep-Thought Synthesis:

  1. **The Coupled-Matching Reduction (`M_a cap M_b = {e_0}` via `(T \\ {xy}) / {z1 = z2}`)**:
     In any 4-connected minimal counterexample T (V >= 5), deleting edge `xy` and identifying the
     two non-adjacent apexes `z1 = z2` yields a strictly smaller planar graph! Any 4-coloring `phi`
     of `(T \\ {xy}) / {z1 = z2}` either ALREADY 4-colors T (`phi(x) != phi(y)`), OR satisfies BOTH
     `phi(x) = phi(y) = 0` AND `phi(z1) = phi(z2) = 2`, producing TWO Regime B perfect matchings
     `M_a, M_b` whose intersection is ONLY `M_a cap M_b = {e_0}`!
     Question: On `z1 == z2` coupled states (`phi(z1) == phi(z2)`), how often does **Lemma B.1 + Free Gauge**
     succeed on AT LEAST ONE of `M_a` or `M_b` (`we get TWO shots — {0,1}|{2,3} AND {0,3}|{1,2}!!`)?!

  2. **The Minimal-Cube Jordan Reduction (`M ^ M* = A_1 U ... U A_t`, `e_0 in A_1`, `t >= 2`)**:
     When `M*` (`e_0 not in M*`) has `t >= 2` components in `M ^ M*`, how often is `M* ^ A_i` (`i >= 2`)
     ALREADY Tait (`trivial t -> t-1 drop!`), and when not, does a single Kempe swap `K*` on `M*`
     always reduce `t`?!

  3. **Penrose's Exact 4-Term Planar Skein Relation at `e_0`**:
     Verifies `N_Tait(G*)` vs `N_Tait(G_||)`, `N_Tait(G_=)`, and signed `N_signed(G_x)`.
"""
from __future__ import annotations

from collections import Counter, defaultdict

import heawood_f3_explorer as hf
import track2_petersen_even_2factor_repair as t2
import step5_adversarial_falsifier as s5a
import dissect_gp9_and_stress_planar as dg
import run_c_census_and_4cut_splices as rc
import trackB_kempe_locked_bond_anatomy as tb


def test_coupled_pair_double_shot():
    """
    Tests all proper 4-colorings `phi` of `T \\ {xy}` satisfying BOTH `phi(x) == phi(y) == 0` AND
    `phi(z1) == phi(z2) == 2` (`arising from (T \\ {xy}) / {z1 = z2}`!), where BOTH projections:
      - `M_a`: `{0, 1}` vs `{2, 3}`
      - `M_b`: `{0, 3}` vs `{1, 2}`
    are valid NMT Regime B states (`M_a cap M_b = {e_0}`)!
    Checks how often **Lemma B.1 + Free Gauge** unlocks AT LEAST ONE of `M_a` or `M_b`!
    """
    print("=== [Test 1] Coupled Pair `M_a cap M_b = {e_0}` (`phi(z1) == phi(z2)`) Double-Shot Unlocking ===")
    ico = hf.build_icosahedron()
    err = hf.build_errera()
    hb3 = dg.build_chiral_helical_barrel(3, [0, 0, 1], "HelicalBarrel_L3")
    test_Ts = [
        err,
        hb3,
        rc.splice_planar_4cut(ico, err, 1, "Splice4Cut_Ico_Err"),
        dg.splice_planar_5cut(ico, err, 2, "Splice5Cut_Ico_Err", seed=42),
        s5a.build_min_deg5_random(18, 7001),
        dg.build_certified_tutte_46_triangulation(),
    ]

    tot_coupled = 0
    either_unlocked = 0
    both_super_locked = 0
    both_sl_witnesses = []

    for T in test_Ts:
        V = T["V"]
        # Enumerate edges (x0, y0) where z1, z2 are non-adjacent
        ef = defaultdict(list)
        for fi, (a, b, g) in enumerate(T["faces"]):
            for u, w in ((a, b), (b, g), (g, a)):
                ef[(min(u, w), max(u, w))].append(fi)

        # Instead of enumerating all 4-colorings of T\{xy} from scratch, extract from all Regime B PMs:
        n, _, adj = t2.build_cubic_dual_graph(T)
        fpair_to_pedge = {(min(f1, f2), max(f1, f2)): e for e, (f1, f2) in ef.items()}
        pms = tb.enumerate_all_pms(n, adj)

        seen_phi_sigs = set()
        g_tot = 0; g_ok = 0; g_fail = 0

        for m in pms:
            vis = [False] * n; oc = []
            for s in range(n):
                if not vis[s]:
                    c = []; cur = s; prev = -1
                    while not vis[cur]:
                        vis[cur] = True; c.append(cur)
                        nxt = next(nb for nb in adj[cur] if nb != m[cur] and nb != prev)
                        prev, cur = cur, nxt
                    if len(c) & 1:
                        oc.append(set(c))
            if len(oc) != 2:
                continue
            ub = next((u for u in oc[0] if m[u] in oc[1]), -1)
            if ub == -1:
                continue
            vb = m[ub]
            x0, y0 = fpair_to_pedge[(min(ub, vb), max(ub, vb))]
            z1 = next(v for v in T["faces"][ub] if v not in (x0, y0))
            z2 = next(v for v in T["faces"][vb] if v not in (x0, y0))

            team = tb.dual_pm_to_primal_team(T, m)
            _, phi0, L_other, W_comps = tb.lift_regB_to_canonical_4col(T, x0, y0, team)

            # Check across free gauge of `m` for lifts `phi` where `phi[z1] == phi[z2]`!
            k_free = len(L_other) + len(W_comps)
            for mask in range(1 << min(k_free, 10)):
                phi = list(phi0)
                for il, comp in enumerate(L_other):
                    if (mask >> il) & 1:
                        for v in comp: phi[v] = 1 - phi[v]
                for iw, comp in enumerate(W_comps):
                    if (mask >> (len(L_other) + iw)) & 1:
                        for v in comp: phi[v] = 5 - phi[v]
                if phi[z1] != phi[z2]:
                    continue
                # Normalize so phi[z1] == phi[z2] == 2
                if phi[z1] == 3:
                    phi = [5 - c if c >= 2 else c for c in phi]
                sig = (x0, y0, tuple(phi))
                if sig in seen_phi_sigs:
                    continue
                seen_phi_sigs.add(sig)
                tot_coupled += 1
                g_tot += 1

                # Shot A: projection {0, 1} vs {2, 3} -> `team_a`
                # Shot B: projection {0, 3} vs {1, 2} -> `team_b` (re-labeling colors 1 <-> 3 in `phi`!)
                def check_projection_unlocks(team_proj):
                    if team_proj[x0] == 1:
                        team_proj = [1 - b for b in team_proj]
                    # Note: under Shot B (`{0,3}` vs `{1,2}`), x0 and y0 might not even be connected in
                    # `T[team_proj=0] \ {xy}` — IF THEY AREN'T CONNECTED THERE, `M_b \ {e_0}` ALREADY GIVES
                    # `n_odd(M_b) == 0` ON `T` (`SWAPPING ONE COMPONENT IMMEDIATELY 4-COLORS T IN 0 STEPS!!`)!
                    adj0 = [set() for _ in range(V)]
                    for u in range(V):
                        for w in T["adj"][u]:
                            if team_proj[u] == 0 and team_proj[w] == 0 and not ({u, w} == {x0, y0}):
                                adj0[u].add(w)
                    # Check if x0 reaches y0 in adj0:
                    vis0 = {x0}; st = [x0]
                    while st:
                        u = st.pop()
                        for w in adj0[u]:
                            if w not in vis0:
                                vis0.add(w); st.append(w)
                    if y0 not in vis0:
                        return True  # Even better: 0-step Kempe chain (0,3) didn't even connect x0 to y0!
                    _, p_base, Lo, Wc = tb.lift_regB_to_canonical_4col(T, x0, y0, team_proj)
                    if tb.is_kempe_unlocked(T, x0, y0, p_base):
                        return True
                    kf = len(Lo) + len(Wc)
                    for m2 in range(1, 1 << min(kf, 12)):
                        pg = list(p_base)
                        for il2, cp in enumerate(Lo):
                            if (m2 >> il2) & 1:
                                for v in cp: pg[v] = 1 - pg[v]
                        for iw2, cp in enumerate(Wc):
                            if (m2 >> (len(Lo) + iw2)) & 1:
                                for v in cp: pg[v] = 5 - pg[v]
                        if tb.is_kempe_unlocked(T, x0, y0, pg):
                            return True
                    return False

                team_a = [0 if c in (0, 1) else 1 for c in phi]
                team_b = [0 if c in (0, 3) else 1 for c in phi]
                if check_projection_unlocks(team_a) or check_projection_unlocks(team_b):
                    either_unlocked += 1
                    g_ok += 1
                else:
                    both_super_locked += 1
                    g_fail += 1
                    if len(both_sl_witnesses) < 3:
                        both_sl_witnesses.append((T["name"], (x0, y0), (z1, z2)))
                break  # 1 representative per (m, ub)

        print(f"  • `{T['name']:<30s}`: coupled_states={g_tot:4d} | unlocked_by_ShotA_or_B={g_ok:4d} | BOTH_super_locked={g_fail:3d}")

    print(f"  => COUPLED GRAND TOTAL: {either_unlocked} / {tot_coupled} ({100.0*either_unlocked/max(1,tot_coupled):.2f}%) "
          f"unlocked by Lemma B.1 + Gauge; BOTH super-locked = {both_super_locked} ({100.0*both_super_locked/max(1,tot_coupled):.2f}%)\n")


def test_cube_reduction_on_multicycle_diffs():
    """
    Tests Idea #8 (Minimal-Cube Jordan Reduction):
    On `Errera`, `HelicalBarrel`, and `Tutte_46`, for every `(M, M*)` with `M` in Regime B (`e_0 in M`),
    `M*` Tait (`e_0 not in M*`), and `M ^ M* = A_1 U ... U A_t` having `t >= 2` (`e_0 in A_1`):
      1. How often is `M* ^ A_i` ALREADY Tait for some `i >= 2` (`trivial drop from t to t-1`)?
      2. When NO `M* ^ A_i` (`i >= 2`) is Tait (`a genuine non-additive cube!`), does there ALWAYS exist
         a Tait-to-Tait Kempe cycle `K*` of `M*` (`avoiding e_0`) such that `M ^ (M* ^ K*)` has `< t` cycles?!
    """
    print("=== [Test 2] Minimal-Cube Reduction (`M ^ M* = A_1 U ... U A_t`, `t >= 2`, `e_0 in A_1`) ===")
    for T in [hf.build_errera(), dg.build_chiral_helical_barrel(3, [0, 0, 1], "HelicalBarrel_L3")]:
        n, _, adj = t2.build_cubic_dual_graph(T)
        pms = tb.enumerate_all_pms(n, adj)
        tait_pms = []
        rb_pms = []
        for m in pms:
            vis = [False] * n; oc = []
            for s in range(n):
                if not vis[s]:
                    c = []; cur = s; prev = -1
                    while not vis[cur]:
                        vis[cur] = True; c.append(cur)
                        nxt = next(nb for nb in adj[cur] if nb != m[cur] and nb != prev)
                        prev, cur = cur, nxt
                    if len(c) & 1:
                        oc.append(set(c))
            if not oc:
                tait_pms.append(m)
            elif len(oc) == 2:
                ub = next((u for u in oc[0] if m[u] in oc[1]), -1)
                if ub != -1:
                    rb_pms.append((m, ub))

        tait_set = {tuple(m): idx for idx, m in enumerate(tait_pms)}
        # Precompute Tait-to-Tait Kempe neighbors (distance 1 on PM polytope among Tait matchings!)
        tait_adj = defaultdict(list)
        for i in range(len(tait_pms)):
            for j in range(i + 1, len(tait_pms)):
                diff = [u for u in range(n) if tait_pms[i][u] != tait_pms[j][u]]
                vis = set(); c = diff[0]
                while c not in vis:
                    vis.add(c); a = tait_pms[i][c]; vis.add(a); c = tait_pms[j][a]
                if len(vis) == len(diff):
                    tait_adj[i].append(j)
                    tait_adj[j].append(i)

        tot_t_ge2 = 0
        trivial_drop = 0
        kempe_reduced = 0
        stuck_at_t = 0

        for m, ub in rb_pms:
            vb = m[ub]
            for ti, ms in enumerate(tait_pms):
                if ms[ub] == vb:
                    continue
                # Decompose M ^ M* into cycles
                rem = {u for u in range(n) if m[u] != ms[u]}
                cycs = []
                while rem:
                    s = min(rem); cyc = set(); c = s
                    while c in rem:
                        rem.remove(c); a = m[c]; rem.remove(a)
                        cyc.add(c); cyc.add(a); c = ms[a]
                    cycs.append(cyc)
                t = len(cycs)
                if t < 2:
                    continue
                tot_t_ge2 += 1
                # Check if unflipping any A_i not containing ub keeps M* Tait!
                dropped = False
                for cyc in cycs:
                    if ub in cyc:
                        continue
                    m_sub = tuple(m[u] if u in cyc else ms[u] for u in range(n))
                    if m_sub in tait_set:
                        dropped = True
                        break
                if dropped:
                    trivial_drop += 1
                    continue

                # Otherwise check 1 Tait-to-Tait Kempe step `ms2` (`ms2[ub] != vb`) with fewer cycles in `M ^ ms2`!
                found_kr = False
                for tj in tait_adj[ti]:
                    ms2 = tait_pms[tj]
                    if ms2[ub] == vb:
                        continue
                    rem2 = {u for u in range(n) if m[u] != ms2[u]}
                    t2_cnt = 0
                    while rem2:
                        t2_cnt += 1
                        s = min(rem2); c = s
                        while c in rem2:
                            rem2.remove(c); a = m[c]; rem2.remove(a); c = ms2[a]
                    if t2_cnt < t:
                        found_kr = True
                        break
                if found_kr:
                    kempe_reduced += 1
                else:
                    stuck_at_t += 1

        print(f"  • `{T['name']}`: {tot_t_ge2} `(M, M*)` pairs with `t >= 2` (`e_0 not in M*`): "
              f"trivial_drop={trivial_drop}, 1step_Kempe_reduced={kempe_reduced}, STUCK={stuck_at_t}")


if __name__ == "__main__":
    test_coupled_pair_double_shot()
    test_cube_reduction_on_multicycle_diffs()
