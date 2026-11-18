#!/usr/bin/env python3
"""Inspect the Hub 8 group of 4 and Hub 7 groups, and test exact level-set box covering on SP_ and full F_h."""
import sys, os, collections as C, random
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code/fable')
os.environ['RULES'] = '/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt'
import common, merge
from explore_levelset2 import build_level_mdd, check_exact_equal, norm_slots_full, clean_slots, mirror_slots, box_min_on_mdd, mdd_minmax, expand_box_greedy, FULL

P = common.load()
W497 = merge.reduce(P, 2)[1]

# 1. Inspect the Hub 8 group of 4!
h = 8
orig8 = [(p['w'], common.norm(p)[1]) for p in P if p['hub'] == 8]
m497_8 = [(s, w) for (hub, s), w in W497.items() if hub == 8]
root8, nodes8 = build_level_mdd(orig8, 8)
for s, w in m497_8:
    es = expand_box_greedy(root8, nodes8, s, min_val=w)
    if es == (((5, 5), (5, 9), ()), ((5, 5), (5, 9), ()), ((7, 9), (5, 9), ()), ((5, 5), (5, 9), ()), ((5, 5), (5, 5), ()), ((5, 9), (5, 9), ()), ((5, 9), (5, 9), ()), ((5, 9), (5, 9), ())):
        print("Hub 8 colliding box:", w, s)

# 2. Check SP_ ONLY with level-set overlapping covering vs merge.py!
for h in (7, 8):
    sp_orig = [(p['w'], common.norm(p)[1]) for p in P if p['hub'] == h and p['pre'] == 'SP_']
    # First run merge.py on SP_ only:
    sp_P = [p for p in P if p['hub'] == h and p['pre'] == 'SP_']
    best_sp = None
    for seed in range(10):
        _, Wm = merge.reduce(sp_P, seed)
        if best_sp is None or len(Wm) < len(best_sp): best_sp = Wm
    print(f"\nSP_ only hub {h}: orig={len(sp_orig)}, merge.py={len(best_sp)}")
    # Build MDD of SP_ only!
    r_sp, n_sp = build_level_mdd(sp_orig, h)
    mn, mx = mdd_minmax(r_sp, n_sp)
    print(f"  SP_ only F range: [{mn}, {mx}]")
    # Extract disjoint cubes for each level L_k = {F_sp >= 3k}
    for k in range(1, mx // 3 + 1):
        from explore_levelset2 import find_all_boxes_in_level, merge_boxes_list
        cubes = find_all_boxes_in_level(r_sp, n_sp, h, 3 * k, max_boxes=5000)
        mb = merge_boxes_list([(c, 3) for c in cubes])
        print(f"  SP_ level L_{k} (F>={3*k}): raw_cubes={len(cubes)} -> merged={len(mb)}")

# 3. Check: if we decompose F_h (ALL parts) into:
#    - Positive level-set cover starting from `drule` + `ST` OR greedily maximizing (boxes in m497 covered)!
# Wait: what if we expand EVERY box in m497 inside {F_total >= 3} (note: even w=6 boxes have two w=3 copies, or keep w=6 and try expanding inside {F >= 6} AND {F >= 3})
# and test whether ANY expanded box absorbs >= 2 boxes of m497?!
for h in (5, 6, 7, 8):
    orig = [(p['w'], common.norm(p)[1]) for p in P if p['hub'] == h]
    m497 = [(s, w) for (hub, s), w in W497.items() if hub == h]
    root, nodes = build_level_mdd(orig, h)
    # Count how many m497 boxes each maximal box inside {F >= 3} contains!
    def subbox(a, b):
        for (sa, ha, fa), (sb, hb, fb) in zip(a, b):
            if sa[0] < sb[0] or sa[1] > sb[1]: return False
            if ha[0] < hb[0] or ha[1] > hb[1]: return False
            if fb:
                if not fa: return False
                for (a1, a2), (b1, b2) in zip(fa, fb):
                    if a1 < b1 or a2 > b2: return False
        return True
    pos_m = [(s, w) for s, w in m497 if w > 0]
    seen_exp = set()
    for s, w in pos_m:
        es = expand_box_greedy(root, nodes, s, min_val=3)
        if es in seen_exp: continue
        seen_exp.add(es)
        contained = [idx for idx, (ps, pw) in enumerate(pos_m) if subbox(ps, es)]
        if len(contained) > 1:
            print(f"Hub {h}: maximal box inside F>=3 contains {len(contained)} m497 boxes! (weights={[pos_m[i][1] for i in contained]})")