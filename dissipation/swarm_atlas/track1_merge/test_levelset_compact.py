#!/usr/bin/env python3
"""Test algebraic + MDD level-set overlapping box covering on synth_rules_588.txt."""
import sys, os, collections as C, itertools, random
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code/fable')
os.environ['RULES'] = '/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt'
import common, merge
from explore_levelset2 import build_level_mdd, check_exact_equal, norm_slots_full, clean_slots, mirror_slots, box_min_on_mdd, FULL

P = common.load()
W497 = merge.reduce(P, 2)[1]

# 1. Inspect ALL 1-coord adjacency groups (ignoring weight!) in merge_497
print("=== 1. Inspect 1-coord families (ignoring weight) in merge_497 ===")
for h in (5, 6, 7, 8):
    m_boxes = [(s, w) for (hub, s), w in W497.items() if hub == h]
    by_blank = C.defaultdict(list)
    for idx, (s, w) in enumerate(m_boxes):
        b = (h, s)
        for c in merge.coords(b):
            k = merge.blank(b, c)
            if k is not None:
                by_blank[k].append((idx, w, merge.get(b, c)))
    shown = 0
    for k, items in by_blank.items():
        if len(items) >= 2:
            items_s = sorted(items, key=lambda x: x[2])
            if any(x[1] != items_s[0][1] for x in items_s):
                print(f"  hub {h} coord {k[2]}: {[(w, iv) for _, w, iv in items_s]}")
                shown += 1

# 2. Test splitting every w=+6 into w=+3 + w=+3 (and keeping w=-6) in a multiset where boxes with SAME slots stay separate until end,
# OR better: can two boxes with weights (w1, w2) where w1, w2 > 0 merge via overlapping intervals?!
# Wait: consider ANY collection of boxes along 1 coordinate k: we have a piecewise-constant non-negative function f: {5,6,7,8,9} -> Z_{>=0}!
# Wait: along ONE coordinate k (for fixed other coords), f(v) = sum_{i: v in iv_i} w_i (for w_i > 0).
# What is the MINIMUM number of weighted intervals (iv, w) with w > 0 whose sum equals f(v) for v in {5..9}?
# For a 5-point function f[0..4] (multiples of 3):
# Let's write an exact solver for minimum positive interval decomposition of f[0..4]!
def min_pos_intervals_5(vals):
    """Exact minimum number of (lo, hi, w>0) intervals summing to vals[0..4]."""
    if all(v == 0 for v in vals):
        return []
    # For 5 elements, minimum positive interval cover is <= 5, typically 1..3!
    # Wait: by greedy/BFS on non-negative integer vectors <= max(vals):
    # Actually, let's check: any minimal cover uses intervals [a,b] with w > 0.
    # Let's use BFS/memoized search (state = tuple of 5 ints)!
    from functools import lru_cache
    all_ivs = [(a, b) for a in range(5) for b in range(a, 5)]
    @lru_cache(None)
    def solve(state):
        if all(x == 0 for x in state):
            return ()
        # Must cover first non-zero index i with some interval [i, b] of weight w <= min_{i<=t<=b} state[t]
        i = next(idx for idx, x in enumerate(state) if x > 0)
        best = None
        for b in range(i, 5):
            mx_w = min(state[i:b + 1])
            if mx_w == 0:
                break
            # Try w = mx_w (or any divisor/step? Wait: actually could splitting w < mx_w ever help? Yes! e.g. [3, 6, 3]: at i=0 mx_w=3; at [3,6,6,3]...)
            # Try all multiples of 3 up to mx_w (or gcd of vals):
            # Actually step by g = gcd of non-zero vals!
            g = 0
            for x in state:
                if x > 0: g = x if g == 0 else __import__('math').gcd(g, x)
            for w in range(mx_w, 0, -g):
                nxt = list(state)
                for t in range(i, b + 1): nxt[t] -= w
                # Wait: we only consider intervals starting at i?
                # YES! Because i is the FIRST non-zero position, ANY interval covering i MUST start at i (since state[0..i-1]==0)!
                # Wait: that makes the search tree TINY! At each step we eliminate at least one boundary or reduce state[i] to 0!
                sub = solve(tuple(nxt))
                cand = ((5 + i, 5 + b, w),) + sub
                if best is None or len(cand) < len(best):
                    best = cand
        return best
    return solve(tuple(vals))

print("\n=== 2. Check 1-coord interval optimization (overlapping positive intervals) on merge_497 ===")
total_saved_1c = 0
for h in (5, 6, 7, 8):
    m_boxes = [(s, w) for (hub, s), w in W497.items() if hub == h]
    # Note: keep negative weights separate for 1-coord check, OR include them if non-negative!
    by_blank = C.defaultdict(list)
    for idx, (s, w) in enumerate(m_boxes):
        if w < 0: continue
        b = (h, s)
        for c in merge.coords(b):
            k = merge.blank(b, c)
            if k is not None:
                by_blank[k].append((idx, w, merge.get(b, c)))
    for k, items in by_blank.items():
        if len(items) < 2: continue
        vals = [0]*5
        for _, w, (lo, hi) in items:
            for v in range(lo, hi + 1):
                vals[v - 5] += w
        sol = min_pos_intervals_5(vals)
        if len(sol) < len(items):
            print(f"  hub {h} coord {k[2]}: {len(items)} -> {len(sol)}! old={[(iv, w) for _, w, iv in sorted(items, key=lambda x: x[2])]} new={sol}")
            total_saved_1c += len(items) - len(sol)
print("Total 1-coord overlapping savings found directly in merge_497:", total_saved_1c)

# 3. NOW check what happens if we test Level-Set Overlapping Box Cover on SP_ ONLY vs ALL boxes!
# Wait: what if we greedily expand boxes inside F >= 3 (level 1), subtract +3, and also try peeling boxes inside F >= 6 (+6), etc.?
# Let's test a direct MDD-based Maximal Box Peeling algorithm on hub 8 and hub 7!
def peel_mdd(orig_boxes, h, try_w=(6, 3)):
    """Peel maximal boxes inside residual MDD F_rem >= w."""
    # Start with residual = orig_boxes
    rem_pos = [(s, w) for w, s in orig_boxes]
    root_orig, nodes_orig = build_level_mdd(orig_boxes, h)
    # Wait: to peel efficiently, we need an updated residual MDD!
    chosen = []
    # Candidate seeds: all boxes from merge_497 (for this hub) + any cubes from F_rem > 0!
    cur_boxes = list(orig_boxes)
    # Let's check first: how many boxes in merge_497 overlap or sit inside another box or can absorb each other?
    return []

# Let's also check 2-coord pairs in merge_497!
# Suppose two boxes b1, b2 have weights > 0 and differ in 2 coordinates (c1, c2).
# Could there be a 3rd box b3 differing in {c1, c2} (an L-shape + corner, or cross-weight ridge, or 3-box -> 2-box)?
print("\n=== 3. Inspect 2-coord blank groups (blanking TWO coordinates) in merge_497 ===")
for h in (5, 6, 7, 8):
    m_boxes = [(s, w) for (hub, s), w in W497.items() if hub == h]
    # Group by all slots except 2 coords!
    # Easier: collect pairs of coordinates (c1, c2) where blank(blank(b, c1), c2) matches >= 3 boxes!
    by_blank2 = C.defaultdict(list)
    for idx, (s, w) in enumerate(m_boxes):
        if w < 0: continue
        b = (h, s)
        cs = [c for c in merge.coords(b) if merge.blank(b, c) is not None]
        for i in range(len(cs)):
            c1 = cs[i]
            k1 = merge.blank(b, c1)
            b1 = (k1[0], k1[1])
            for j in range(i + 1, len(cs)):
                c2 = cs[j]
                if c2[0] == c1[0] and c1[1] == 'sp': continue # spoke became '*', fans dropped
                k2 = merge.blank(b1, c2)
                if k2 is not None:
                    by_blank2[(k2[0], k2[1], c1, c2)].append((idx, w, merge.get(b, c1), merge.get(b, c2)))
    saved_2d = 0
    for key, items in by_blank2.items():
        if len(items) >= 3:
            # Build 5x5 grid of values
            grid = [[0]*5 for _ in range(5)]
            for _, w, iv1, iv2 in items:
                for x in range(iv1[0]-5, iv1[1]-4):
                    for y in range(iv2[0]-5, iv2[1]-4):
                        grid[x][y] += w
            # Check if fewer than len(items) rectangles cover grid!
            # Quick check: try greedy maximal rectangles on grid
            print(f"  hub {h} {key[2:]} count={len(items)} items={[(w, iv1, iv2) for _, w, iv1, iv2 in items]}")