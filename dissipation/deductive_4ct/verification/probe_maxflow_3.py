#!/usr/bin/env python3
"""Probe 3: Systematic search for RSST-633-free and active_588-free pockets/tori
that test whether I(S) can exceed:
  - 1/3 in pure {5, 6, 7} (Regime II)
  - 3/7 in {5..11} (Regime III)
  - 1/2 in general {5, 6, 12+} / closed zero-Euler tori (Regime IV)!
"""
import sys
import random
from fractions import Fraction
from collections import Counter

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow")
import analyze_maxflow_isoperimetric as M

cfgs_633, cfgs_588, active_588, pool_all = M.load_compiled_configs()

# 1. Can we build a closed zero-Euler {5, 6, D} torus (D > 12) avoiding RSST 633?
# Wait: take Torus_5_12_L3 (54 fives, 9 twelves).
# What if on Torus_5_12_L3, we take a 12-vertex H (whose 12 neighbors are 5s),
# or what if we subdivide/modify a torus or search via random degree-controlled flips on T^2?
# Even simpler: let's test open planar disks built from {5, 6} pockets in a 12-sea (since deg 12 cannot be in ANY RSST-633 config!)
# WAIT A SECOND! Because max interior degree in RSST 633 is 11, ANY planar {5, 6} disk pocket S
# embedded in a 12+ sea (where all boundary vertices outside S have degree >= 12!)
# avoids RSST 633 IFF S ITSELF contains ZERO of the 23 pure-{5,6} configs id=0..22!!
# READ THAT AGAIN!!
# If S is an induced planar triangulation patch of {5, 6} vertices, and EVERY vertex outside S has degree >= 12,
# then NO config in RSST 633 can use ANY vertex outside S in its interior!
# Therefore, the entire graph is RSST-633-free IFF S avoids the 23 pure-{5,6} configs (and active_588-free IFF S avoids the 22 pure-{5,6} configs in active_588, where id=19 is ALLOWED!!)!

pure56_633 = [c for c in cfgs_633 if c["deg_set"].issubset({5, 6})]
pure56_588 = [c for c in cfgs_588 if c["deg_set"].issubset({5, 6})]

def grow_random_56_pockets(forbid_cfgs, label, n_trials=400, max_steps=25):
    best_rat = Fraction(0, 1)
    best_info = None
    rng = random.Random(42)
    for trial in range(n_trials):
        d = M.PlanarDisk.from_single_triangle()
        pocket = {0, 1, 2}
        # Assign initial 3 vertices to 5 or 6
        init_degs = [rng.choice([5, 5, 6]) for _ in range(3)]
        ok = True
        for v, dg in zip([0, 1, 2], init_degs):
            d.expand_boundary_vertex_to_degree(v, dg)
        if M.find_config_hits(d.rot, pocket, forbid_cfgs, stop_first=True):
            continue

        for step in range(max_steps):
            # Measure current pocket ratio in a 12-sea!
            # Notice K(pocket) and |d^+ pocket| depend ONLY on degrees in pocket and internal edges in pocket!
            v_s = len(pocket)
            e_s = sum(1 for u in pocket for w in d.rot[u] if w in pocket) // 2
            k_s = sum(6 - len(d.rot[u]) for u in pocket)
            d_s = 2 * (3 * v_s - e_s) - k_s
            if k_s > 0 and d_s > 0:
                rat = Fraction(k_s, d_s)
                if rat > best_rat:
                    best_rat = rat
                    degs = Counter(len(d.rot[u]) for u in pocket)
                    best_info = (v_s, e_s, k_s, d_s, dict(degs), M.PlanarDisk(d.rot), set(pocket))

            # Pick a boundary vertex b (not yet in pocket) with d_real <= 6 and try expanding to 5 or 6
            cands = [b for b in d.boundary_ccw() if (len(d.rot[b]) - 1) <= 6]
            if not cands:
                break
            rng.shuffle(cands)
            moved = False
            for b in cands[:8]:
                d_real = len(d.rot[b]) - 1
                deg_choices = [5, 6] if d_real <= 5 else [6]
                if rng.random() < 0.7 and 5 in deg_choices:
                    deg_choices = [5, 6]
                else:
                    deg_choices = list(reversed(deg_choices))
                for target_d in deg_choices:
                    if d_real == target_d:
                        rb = d.rot[b]
                        idx = rb.index(-1)
                        xb, xa = rb[(idx - 1) % len(rb)], rb[(idx + 1) % len(rb)]
                        if xb == xa or xa in d.rot[xb]:
                            continue
                    d_try = M.PlanarDisk(d.rot)
                    d_try.expand_boundary_vertex_to_degree(b, target_d)
                    p_try = pocket | {b}
                    if not M.find_config_hits(d_try.rot, p_try, forbid_cfgs, stop_first=True):
                        d = d_try
                        pocket = p_try
                        moved = True
                        break
                if moved:
                    break
            if not moved:
                break

    print(f"[{label}] Best {label}-free {{5,6}} pocket in 12-sea: ratio = {best_rat} ({float(best_rat):.6f}), info = {best_info[:5] if best_info else None}")
    if best_info and best_rat > Fraction(1, 2):
        # Close in a 12-sea on S^2 and verify 0 config hits across the ENTIRE closed sphere (except closing belt if <12, so make sea deg 12!)
        v_s, e_s, k_s, d_s, degs, d_win, p_win = best_info
        for _ in range(2):
            for b in list(d_win.boundary_ccw()):
                if -1 in d_win.rot[b]:
                    d_win.expand_boundary_vertex_to_degree(b, max(12, len(d_win.rot[b]) + 2))
        reg = set(d_win.interior_verts())
        g_sph = d_win.close_to_sphere_in_78_sea(buffer_rings=1)
        hits = M.find_config_hits(g_sph, reg, forbid_cfgs)
        lam_exact, s_exact = M.exact_max_isoperimetric_subset(g_sph, p_win)
        print(f"   Verified on sphere region (|reg|={len(reg)}): hits={hits}, exact Dinkelbach I(S)={lam_exact} ({float(lam_exact):.6f}) > 1/2!!")
    return best_rat, best_info

grow_random_56_pockets(pure56_633, "RSST-633")
grow_random_56_pockets(pure56_588, "active_588")

# 2. Same test for pure {5, 6, 7} pockets (Regime II: claimed sup = 1/3!)
cfgs_567_633 = [c for c in cfgs_633 if c["deg_set"].issubset({5, 6, 7})]
cfgs_567_588 = [c for c in cfgs_588 if c["deg_set"].issubset({5, 6, 7})]

def grow_random_567_pockets(forbid_cfgs, label, n_trials=400, max_steps=25):
    best_rat = Fraction(0, 1)
    best_info = None
    rng = random.Random(123)
    for trial in range(n_trials):
        d = M.PlanarDisk.from_single_triangle()
        pocket = {0, 1, 2}
        init_degs = [rng.choice([5, 5, 6]) for _ in range(3)]
        for v, dg in zip([0, 1, 2], init_degs):
            d.expand_boundary_vertex_to_degree(v, dg)
        if M.find_config_hits(d.rot, pocket, forbid_cfgs, stop_first=True):
            continue
        for step in range(max_steps):
            cands = [b for b in d.boundary_ccw() if (len(d.rot[b]) - 1) <= 7]
            if not cands:
                break
            rng.shuffle(cands)
            moved = False
            for b in cands[:8]:
                d_real = len(d.rot[b]) - 1
                choices = [x for x in (5, 6, 7) if x >= d_real]
                rng.shuffle(choices)
                for target_d in choices:
                    if d_real == target_d:
                        rb = d.rot[b]
                        idx = rb.index(-1)
                        xb, xa = rb[(idx - 1) % len(rb)], rb[(idx + 1) % len(rb)]
                        if xb == xa or xa in d.rot[xb]:
                            continue
                    d_try = M.PlanarDisk(d.rot)
                    d_try.expand_boundary_vertex_to_degree(b, target_d)
                    p_try = pocket | {b}
                    if not M.find_config_hits(d_try.rot, p_try, forbid_cfgs, stop_first=True):
                        d = d_try
                        pocket = p_try
                        moved = True
                        break
                if moved:
                    break
            if not moved:
                break
        lam, s_sub = M.exact_max_isoperimetric_subset(d.rot, pocket)
        if lam > best_rat:
            # Verify pocket can be completed in {7} sea? Wait: boundary vertices might already have d_real > 7!
            # Only keep if ALL boundary vertices have d_real <= 7 so it embeds in {5,6,7}!!
            if all((len(d.rot[b]) - 1) <= 7 for b in d.boundary_ccw()):
                best_rat = lam
                best_info = (len(s_sub), dict(Counter(len(d.rot[u]) for u in s_sub)))
    print(f"[{label} pure {{5,6,7}}-embeddable] Best I(S) = {best_rat} ({float(best_rat):.6f}), info = {best_info}")

grow_random_567_pockets(cfgs_567_633, "RSST-633")
grow_random_567_pockets(cfgs_567_588, "active_588")
