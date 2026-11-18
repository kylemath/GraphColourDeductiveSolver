#!/usr/bin/env python3
"""Test multiple exact level-set box covering strategies on F_h (h=5..8)."""
import sys, os, collections as C, random, time
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code/fable')
os.environ['RULES'] = '/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt'
import common, merge
from explore_levelset2 import build_level_mdd, check_exact_equal, norm_slots_full, clean_slots, mirror_slots, box_min_on_mdd, mdd_minmax, FULL

P = common.load()
W497 = merge.reduce(P, 2)[1]

# Strategy 1: Cross-weight / Multi-level Merge with splitting w=6 <-> 3+3 + STm_ cancellation check
def box_volume(slots):
    """Number of concrete 2-ball assignments in box (approx/exact product)."""
    v = 1
    for sp, hat, fans in slots:
        v *= (sp[1] - sp[0] + 1) * (hat[1] - hat[0] + 1)
        for f in fans:
            v *= (f[1] - f[0] + 1)
    return v

# First check STm_ (-6) vs intersecting positive boxes!
print("=== Check STm_ (-6) cancellation on each hub ===")
for h in (5, 6, 7):
    orig = [(p['w'], common.norm(p)[1]) for p in P if p['hub'] == h]
    m497 = [(s, w) for (hub, s), w in W497.items() if hub == h]
    neg = [(s, w) for s, w in m497 if w < 0]
    pos = [(s, w) for s, w in m497 if w > 0]
    # Can we replace all boxes by purely positive boxes?
    # Let's check for each STm_ box: which positive boxes in orig/m497 intersect it, and is STm_ contained inside a single drule?
    def subbox(a, b):
        # True if box a <= box b (a subset of b)
        for (sa, ha, fa), (sb, hb, fb) in zip(a, b):
            if sa[0] < sb[0] or sa[1] > sb[1]: return False
            if ha[0] < hb[0] or ha[1] > hb[1]: return False
            if fb:
                # b constrains fans -> sa must equal sb (same exact 6..8)
                if not fa: return False
                for (a1, a2), (b1, b2) in zip(fa, fb):
                    if a1 < b1 or a2 > b2: return False
        return True
    for s, w in neg:
        supers = [(idx, pw) for idx, (ps, pw) in enumerate(pos) if subbox(s, ps)]
        print(f"  hub {h} neg box (w={w}) is subbox of {len(supers)} positive boxes in m497: {supers}")

# Strategy 2: Greedy Level-Set Overlapping Cover directly on residual MDD!
# Idea: keep a residual MDD r(x) = F_h(x) - sum(chosen). Wait: building MDD takes 0.05s per call!
# Even faster: we only rebuild MDD after each batch OR compute F_rem by subtracting chosen boxes!
# Wait: for hub 5 (26 parts), hub 6 (30 parts), hub 8 (153 parts), rebuilding MDD takes 0.01s!
# Let's test on hub 8 and hub 7:
# Suppose we keep `drule + ST` (or only `drule`? No, check both!) vs covering ALL of F_h!
# Wait: what if we cover SP_ ONLY (positive, 351 parts at hub 7 -> 318 in m497, 142 at hub 8 -> 124 in m497) OR cover F_h with level sets {F >= 3k}?!
# Wait: let's test splitting m497 into weight-3 unit layers (so w=6 becomes two w=3 boxes, w=12 becomes four w=3 boxes),
# and running a Level-Set Box Peeler / Layered Merger!

def layer_split_merge(m497_hub, h, n_iters=50):
    """Given m497 positive boxes (and keep neg boxes or cancel them),
    test splitting w=6 into 3+3 and finding merges across 3-units!"""
    # Represent as a list of (slots, w) where w = 3 (or -6 kept aside).
    # Wait: if we have two identical (slots, 3), they combine to (slots, 6) at the end!
    # So we want a multi-set of weight-3 boxes (and optionally weight-6 boxes!) with FEWEST DISTINCT BOXES!
    # Wait: if you split (A, 6) into two (A, 3), and ONE (A, 3) merges with (B, 3) -> (A u B, 3),
    # then you have {(A u B, 3), (A, 3)} = STILL 2 distinct boxes, UNLESS:
    # (1) (A, 3) ALSO merges with some (C, 3) -> {(A u B, 3), (A u C, 3)} = STILL 2 boxes, wait if (A u B) merges with D -> 2->1!
    # Let's assign each unit-3 box to a "layer" 1..K, OR let's test multi-label greedy merging!
    pos3 = []
    neg = []
    for s, w in m497_hub:
        if w < 0:
            neg.append((s, w))
        else:
            assert w % 3 == 0
            for k in range(w // 3):
                pos3.append((s, k)) # tagged by layer index k initially!
    # Wait: if (s, 0) and (s, 1) stay unmerged, they collapse back to 1 box (s, 6).
    # So the cost of a box multiset B = list of slots (each w=3) is len(Counter(B))!
    # What moves reduce len(Counter(B))?!
    # Move 1: Merge ANY two disjoint 1-coord-adjacent boxes A, B in B -> replace {A, B} with {A u B}! (reduces len(B) by 1, and if A u B already in Counter(B), reduces distinct boxes by 1!)
    # Move 2: Take a box A (currently appearing twice, i.e. w=6) and two disjoint boxes B, C adjacent to A on coords c1, c2?
    #   Wait: if {A, A, B, C} -> {(A u B), (A u C)}: len(Counter) goes from 3 ({A:6, B:3, C:3}) -> 2 ({A u B: 3, A u C: 3})!!
    #   THAT'S THE EXACT 3 -> 2 OVERLAPPING LEVEL-SET MOVE!!
    return pos3, neg

# Let's actually search for ALL 3 -> 2 (and general k -> k-1) overlapping moves AND test greedy MDD peeling!
def test_overlapping_moves(orig_boxes, m497_hub, h):
    # Represent boxes as Counter: slots -> count_of_3units (only positive, handle neg separately)
    pos_cnt = C.Counter()
    neg = []
    for s, w in m497_hub:
        if w < 0: neg.append((s, w))
        else: pos_cnt[clean_slots(s)] += w // 3

    # Also build MDD of positive part (orig_boxes minus neg)!
    pos_mdd_boxes = [(3 * c, s) for s, c in pos_cnt.items()]
    root_pos, nodes_pos = build_level_mdd([(w, norm_slots_full(s)) for w, s in pos_mdd_boxes], h)

    # Test 1: Check ALL pairs (A, B) in pos_cnt where A has count >= 2 (w >= 6), B has count >= 1, and A, B are 1-coord adjacent!
    # Whenever A (w>=6) + B (w>=3) -> (A u B)(+3) + A(+3), that changes pos_cnt from {A:c, B:1} to {A:c-1, A u B:1}.
    # Notice: if A had c=2 and we ALSO have C adjacent to A (so A + C -> A u C), then {A:2, B:1, C:1} (3 parts) -> {A u B:1, A u C:1} (2 parts)!
    # Even more generally: what if we run beam search / random-walk simulated annealing over 1-coord splits & merges?!
    # Every move picks two boxes A, B (even if count[A] >= 2!) that are 1-coord adjacent:
    #   decrement count[A] by 1, decrement count[B] by 1, increment count[A u B] by 1!
    # Wait: also allow UN-MERGING a box M into two smaller boxes along 1 coord? Only if needed, or just random order of split+merge!
    # Wait: if count[A] == 2, decrementing count[A] by 1 leaves count[A] == 1 (cost 0 in distinct boxes so far!),
    # and if count[A] == 1, decrementing count[A] to 0 REDUCES distinct boxes by 1!
    best_cnt = pos_cnt.copy()
    best_n = len(best_cnt) + len(neg)

    rng = random.Random(42)
    for trial in range(40):
        cur = pos_cnt.copy()
        for step in range(200):
            # Find all 1-coord adjacent pairs (a, b) with cur[a] >= 1, cur[b] >= 1
            idx = C.defaultdict(list)
            for b in cur:
                if cur[b] <= 0: continue
                hb = (h, b)
                for c in merge.coords(hb):
                    k = merge.blank(hb, c)
                    if k is not None:
                        idx[k].append(b)
            moves = []
            for k, bs in idx.items():
                if len(bs) < 2: continue
                c = k[2]
                bs.sort(key=lambda b: merge.get((h, b), c))
                for i in range(len(bs) - 1):
                    a, b = bs[i], bs[i + 1]
                    ia, ib = merge.get((h, a), c), merge.get((h, b), c)
                    if ia[1] + 1 == ib[0]:
                        m = clean_slots(merge.put((h, a), c, (ia[0], ib[1]))[1])
                        # Score change in number of distinct keys!
                        dkeys = 0
                        if cur[a] == 1: dkeys -= 1
                        if cur[b] == 1: dkeys -= 1
                        if cur[m] == 0: dkeys += 1
                        moves.append((dkeys, a, b, m))
            if not moves:
                break
            # Prefer moves with dkeys < 0, else dkeys == 0 (shuffling/splitting w=6!)
            moves.sort(key=lambda x: (x[0], rng.random()))
            best_dk = moves[0][0]
            if best_dk > 0:
                break
            cands = [mv for mv in moves if mv[0] == best_dk]
            _, a, b, m = rng.choice(cands)
            cur[a] -= 1
            if cur[a] == 0: del cur[a]
            cur[b] -= 1
            if cur[b] == 0: del cur[b]
            cur[m] += 1
            if len(cur) + len(neg) < best_n:
                best_n = len(cur) + len(neg)
                best_cnt = cur.copy()
    # Verify exact equality!
    out_list = [(3 * c, s) for s, c in best_cnt.items()] + [(w, s) for s, w in neg]
    ok = check_exact_equal(orig_boxes, out_list, h)
    assert ok
    return best_n, out_list

for h in (5, 6, 7, 8):
    orig = [(p['w'], common.norm(p)[1]) for p in P if p['hub'] == h]
    m497 = [(s, w) for (hub, s), w in W497.items() if hub == h]
    bn, out_l = test_overlapping_moves(orig, m497, h)
    print(f"hub {h}: m497={len(m497)} -> overlap_split_merge={bn}")
