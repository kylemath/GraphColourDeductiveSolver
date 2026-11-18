#!/usr/bin/env python3
"""Inspect geometry of SP_, drule, ST parts and merge_497 boxes: overlaps, cross-weight adjacencies, L-shapes."""
import sys, os, collections as C
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code/fable')
os.environ['RULES'] = '/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt'
import common, merge
from explore_levelset2 import build_level_mdd, mdd_minmax, find_all_boxes_in_level, box_min_on_mdd, expand_box_greedy, clean_slots, FULL

P = common.load()
W497 = merge.reduce(P, 2)[1]

# Check SP_ only MDD and values!
for h in (7, 8):
    sp_boxes = [(p['w'], common.norm(p)[1]) for p in P if p['hub'] == h and p['pre'] == 'SP_']
    r_sp, n_sp = build_level_mdd(sp_boxes, h)
    mn, mx = mdd_minmax(r_sp, n_sp)
    print(f'SP_ only hub {h}: parts={len(sp_boxes)}, mdd_nodes={len(n_sp)}, F_sp range=[{mn},{mx}]')
    # Check if any two SP_ boxes intersect!
    def boxes_intersect(s1, s2):
        for (a1, b1, f1), (a2, b2, f2) in zip(s1, s2):
            if max(a1[0], a2[0]) > min(b1[1], b2[1]): return False
            if max(b1[0], b2[0]) > min(b1[1], b2[1]): return False
        return True
    # Wait: check exact intersection of two normalized slots
    def inter_norm(s1, s2):
        for (sp1, h1, f1), (sp2, h2, f2) in zip(s1, s2):
            lo, hi = max(sp1[0], sp2[0]), min(sp1[1], sp2[1])
            if lo > hi: return False
            if max(h1[0], h2[0]) > min(h1[1], h2[1]): return False
            if f1 and f2:
                for (a1, b1), (a2, b2) in zip(f1, f2):
                    if max(a1, a2) > min(b1, b2): return False
        return True
    overlaps = 0
    for i in range(len(sp_boxes)):
        for j in range(i + 1, len(sp_boxes)):
            if inter_norm(sp_boxes[i][1], sp_boxes[j][1]):
                overlaps += 1
    print(f'  SP_ pairwise overlaps at hub {h}: {overlaps}')

# Now check merge_497 boxes: for each hub, check how many pairs differ in 1 coord (regardless of weight!) or 2 coords!
for h in (5, 6, 7, 8):
    m_boxes = [(s, w) for (hub, s), w in W497.items() if hub == h]
    # Check 1-coord differences ignoring weight!
    by_blank = C.defaultdict(list)
    for idx, (s, w) in enumerate(m_boxes):
        b = (h, s)
        for c in merge.coords(b):
            k = merge.blank(b, c)
            if k is not None:
                by_blank[k].append((idx, w, merge.get(b, c)))
    cross_w_adj = 0
    overlap_1c = 0
    for k, items in by_blank.items():
        if len(items) < 2: continue
        for a_i in range(len(items)):
            for b_i in range(a_i + 1, len(items)):
                idx1, w1, iv1 = items[a_i]
                idx2, w2, iv2 = items[b_i]
                if max(iv1[0], iv2[0]) <= min(iv1[1], iv2[1]):
                    overlap_1c += 1
                elif iv1[1] + 1 == iv2[0] or iv2[1] + 1 == iv1[0]:
                    if w1 != w2:
                        cross_w_adj += 1
    print(f'merge_497 hub {h} ({len(m_boxes)} parts): 1-coord overlaps={overlap_1c}, 1-coord cross-weight adjacent={cross_w_adj}')

# Also check if splitting w=6 into w=3+3 allows ANY new 1-coord merges on 2-coord L-shapes!
# Check how many pairs differ in 2 coordinates!
for h in (7, 8):
    m_boxes = [(s, w) for (hub, s), w in W497.items() if hub == h]
    diff2 = 0
    lshapes = 0
    for i in range(len(m_boxes)):
        s1, w1 = m_boxes[i]
        for j in range(i + 1, len(m_boxes)):
            s2, w2 = m_boxes[j]
            diffs = []
            ok = True
            for slot_idx in range(h):
                if s1[slot_idx] != s2[slot_idx]:
                    sp1, h1, f1 = s1[slot_idx]
                    sp2, h2, f2 = s2[slot_idx]
                    if sp1 != sp2:
                        if any(f != FULL for f in f1) or any(f != FULL for f in f2):
                            ok = False; break
                        diffs.append(('sp', slot_idx))
                    if h1 != h2: diffs.append(('hat', slot_idx))
                    if f1 != f2:
                        for fk, (fa, fb) in enumerate(zip(f1, f2)):
                            if fa != fb: diffs.append(('fan', slot_idx, fk))
                    if len(diffs) > 2: ok = False; break
            if ok and len(diffs) == 2:
                diff2 += 1
    print(f'merge_497 hub {h}: pairs differing in exactly 2 coords = {diff2}')
