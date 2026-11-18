#!/usr/bin/env python3
"""Inspect hub 7 maximal box expansions and test greedy residual-MDD peeling & overlap-absorption."""
import sys, os, collections as C, random, time
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code/fable')
os.environ['RULES'] = '/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt'
import common, merge
from explore_levelset2 import build_level_mdd, check_exact_equal, norm_slots_full, clean_slots, box_min_on_mdd, mdd_minmax, expand_box_greedy, FULL

P = common.load()
W497 = merge.reduce(P, 2)[1]

# 1. Inspect why hub 7 318 boxes collapsed to 163 unique expanded boxes!
for h in (7, 8):
    orig = [(p['w'], common.norm(p)[1]) for p in P if p['hub'] == h]
    m497 = [(s, w) for (hub, s), w in W497.items() if hub == h]
    root, nodes = build_level_mdd(orig, h)
    exp_groups = C.defaultdict(list)
    for idx, (s, w) in enumerate(m497):
        if w <= 0: continue
        es = expand_box_greedy(root, nodes, s, min_val=w)
        exp_groups[(es, w)].append((idx, s))
    print(f"\n=== Hub {h}: {len(m497)} boxes -> {len(exp_groups)} unique (expanded, w) groups ===")
    multi = [(k, v) for k, v in exp_groups.items() if len(v) > 1]
    print(f"  Groups with >1 original box collapsing to same maximal box: {len(multi)} (total boxes in them: {sum(len(v) for _, v in multi)})")
    for (es, w), v in multi[:5]:
        # Check min(F) on es vs max(F) on es!
        print(f"    w={w}, count={len(v)}, box={es}")

# 2. Test Greedy Overlapping Peeling on Residual MDD:
# Idea: We want sum_i w_i * 1_{B_i} == F_h.
# Wait: what if we keep negative parts (or eliminate them) and iteratively peel?
# Wait: if we start from `cur_boxes = m497` (which already equals F_h!) and try:
# (A) Check whether ANY box A in cur_boxes (weight w) can be widened inside {F_rem >= w} (Wait: F_rem = F_h - sum(cur \ {A}) = A! So A can't widen without changing F_h UNLESS we borrow from OTHER boxes in cur_boxes!)
# (B) How can two boxes A, B in cur_boxes combine?
#     ONLY if we have THREE (or more) boxes, or A (w=3) and B (w=3) have a bounding box M = span(A, B) such that EVERY point in M \ (A u B) ALREADY has F_h >= 3 (Wait: covered by OTHER boxes in cur_boxes that can shrink OR split, OR M is covered by overlapping boxes)!
#     Wait: if M \ (A u B) is covered by OTHER boxes C_1, C_2, ..., when you replace A + B by M (+3), C_1 shrinks by M \ (A u B)! If C_1 is a single box and M \ (A u B) == C_1, then {A, B, C_1} (3 boxes) -> {M} (1 box)!! Wait: if M \ (A u B) == C_1, then A u B u C_1 == M, which is just a 3-box partition of M!
#     What if C_1 has weight 6 (say a drule!) and M \ (A u B) \subset C_1?! Then replacing A(+3), B(+3) with M(+3) leaves C_1(+6) needing -3 on M \ (A u B), which would SPLIT C_1(+6) into pieces (bad!).
#     UNLESS C_1(+6) ALSO gets split or peeled in level-set order!!

# Let's test ACTUAL Level-Set Peeling on SP_ ONLY first, then on ALL of F_h!
# On SP_ ONLY (positive, small!), there are NO drules causing 2^10 blowups!
# Wait: on SP_ ONLY + drules, what if we peel maximal boxes in {F >= 6} and {F >= 3} from scratch,
# OR keep drules+ST intact (since drules are already near-optimal additive boxes!) and ONLY replace SP_ + overlapping drule-SP interactions?!
print("\n=== Test: What happens when we greedily peel maximal boxes from residual MDD on HUB 8 and HUB 7? ===")
def greedy_peel_mdd(orig_boxes, h, try_weights=(6, 3)):
    """Represent F_h as sum of positive boxes by greedily peeling maximal boxes from residual MDD."""
    # Note: since F_h >= 0 everywhere, we start with residual = orig_boxes.
    # At each step, if residual has a box (from residual cubes or existing boxes), expand it to a maximal box in {F_rem >= w}!
    # Wait: how to avoid breaking existing drules into fragments?
    # Seed candidates from remaining positive boxes OR MDD 1-paths!
    rem_list = list(orig_boxes) # list of (w, slots) representing F_rem = sum(rem_list)
    chosen = []
    # To make residual MDD fast, represent F_rem directly as MDD? No, subtracting boxes is just appending (-w, B) to rem_list and rebuilding MDD!
    # Wait: if we subtract boxes, rem_list grows! Instead, keep a grid/MDD? Rebuilding MDD for 150 boxes takes 0.02s!
    # Even better: only extract cubes from current residual MDD to seed next box!
    for step in range(400):
        root, nodes = build_level_mdd(rem_list, h)
        mn, mx = mdd_minmax(root, nodes)
        if mx == 0:
            break
        assert mn >= 0, f"Negative residual {mn}!"
        # Find highest or lowest non-zero cube in residual MDD
        # Walk down MDD to find a path to non-zero terminal!
        def find_one_cube(u, j, stage, spv, done, cur_sp, cur_hat, cur_fans):
            nd = nodes[u]
            if nd[0] == 't':
                if nd[1] > 0:
                    s = list(done)
                    if stage >= 1: s.append((cur_sp, cur_hat if stage >= 2 else FULL, tuple(cur_fans)))
                    while len(s) < h: s.append((FULL, FULL, ()))
                    return tuple(s), nd[1]
                return None
            _, nj, nstage, ch = nd
            while (j, stage) < (nj, nstage):
                if stage == 0:
                    if nj > j: done = done + ((FULL, FULL, ()),); j += 1; stage = 0; spv = 0
                    else: cur_sp = FULL; cur_hat = FULL; cur_fans = []; stage = 1; spv = 0
                elif stage == 1:
                    cur_hat = FULL; nf = spv - 5 if 6 <= spv <= 8 else 0
                    if nf > 0 and nj == j: cur_fans = [FULL] * nf; stage = 2
                    else: done = done + ((cur_sp, cur_hat, ()),); j += 1; stage = 0; spv = 0
                else:
                    k = stage - 2; nf = spv - 5; cur_fans = list(cur_fans); cur_fans[k] = FULL
                    if k + 1 < nf: stage += 1
                    else: done = done + ((cur_sp, cur_hat, tuple(cur_fans)),); j += 1; stage = 0; spv = 0
            # pick child with non-zero max
            for idx_c in range(5):
                c = ch[idx_c]
                if mdd_minmax(c, nodes)[1] > 0:
                    v = 5 + idx_c
                    if stage == 0:
                        return find_one_cube(c, j, 1, v, done, (v, v), FULL, ())
                    elif stage == 1:
                        nf = spv - 5 if 6 <= spv <= 8 else 0
                        if nf > 0 and nodes[c][0] == 'n' and nodes[c][1] == j:
                            return find_one_cube(c, j, 2, spv, done, cur_sp, (v, v), (FULL,)*nf)
                        return find_one_cube(c, j+1, 0, 0, done + ((cur_sp, (v,v), ()),), None, None, ())
                    else:
                        k = stage - 2; nf = spv - 5; nfans = list(cur_fans); nfans[k] = (v, v); nfans = tuple(nfans)
                        if k + 1 < nf: return find_one_cube(c, j, stage+1, spv, done, cur_sp, cur_hat, nfans)
                        return find_one_cube(c, j+1, 0, 0, done + ((cur_sp, cur_hat, nfans),), None, None, ())
            return None
        res = find_one_cube(root, 0, 0, 0, (), None, None, ())
        assert res is not None
        cube, val = res
        # Expand cube inside {F_rem >= w} where w = val (or 6 if val >= 6 else 3)!
        w_try = 6 if val >= 6 else 3
        box = expand_box_greedy(root, nodes, cube, min_val=w_try)
        chosen.append((w_try, box))
        rem_list.append((-w_try, norm_slots_full(box)))
    return chosen

for h in (5, 6, 8):
    orig = [(p['w'], common.norm(p)[1]) for p in P if p['hub'] == h]
    ch = greedy_peel_mdd(orig, h)
    ok = check_exact_equal(orig, ch, h)
    print(f"hub {h}: orig={len(orig)} -> greedy_peel_mdd={len(ch)} (exact={ok})")