#!/usr/bin/env python3
"""Cheapest decisive test: Round 1 = RSST71 + ST40, Round 2 = constructive FORWARD rules only."""
import collections as C
import itertools
import json
import math
import os
import sys

sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow')
from parts import parse
from behav import to3
from prepare_ledgers import (
    RULES_588, OUT_DIR, RULE_DIR, canon_picture, refl_0,
    make_parts_for_ledger, write_rules, spoke_expected_rsst_charge, npriv
)

R1_LEAVES = os.path.join(OUT_DIR, 'round1_rsst71_st40_violated.jsonl')
FULL = (5, 9)


def intervals(dgs):
    if dgs == list(range(min(dgs), max(dgs) + 1)):
        return [(min(dgs), max(dgs))]
    runs = []
    s = prev = dgs[0]
    for x in dgs[1:]:
        if x == prev + 1:
            prev = x
        else:
            runs.append((s, prev))
            s = prev = x
    runs.append((s, prev))
    return runs


def spoke_stats(canon_slots, i, rsst, rsst_s3, compute_slack=True):
    h = len(canon_slots)
    d_i = canon_slots[i][0]
    n5_first = int(canon_slots[(i - 1) % h][0] == 5) + int(canon_slots[(i + 1) % h][0] == 5)
    n5_vis = n5_first
    if canon_slots[i][2:4] == (5, 5):
        n5_vis += 1
    if canon_slots[(i + 1) % h][2:4] == (5, 5):
        n5_vis += 1
    for f in canon_slots[i][4]:
        if f == (5, 5):
            n5_vis += 1
    exp_rsst = 0.0
    if compute_slack:
        padded = tuple(
            (s[0], s[1], s[2], s[3], s[4] if len(s[4]) == npriv(s[0]) else ((5, 9),) * npriv(s[0]))
            for s in canon_slots
        )
        exp_rsst = spoke_expected_rsst_charge(padded, i, rsst, rsst_s3)
    return {
        'spoke': i,
        'deg': d_i,
        'n5_first': n5_first,
        'n5_vis': n5_vis,
        'exp_rsst': exp_rsst,
    }


def extract_498_exact_boxes(leaves):
    by_word = C.defaultdict(list)
    for lf in leaves:
        d = lf['d']
        lk = [int(c) for c in lf['link']]
        vmap = {vc: dgs for vc, dgs in lf['vars']}
        var_opts, split_vcs = {}, []
        for j in range(d):
            iv_h = intervals(vmap.get(100 + ((j - 1) % d), [5, 6, 7, 8, 9]))
            var_opts[('h', j)] = iv_h
            if len(iv_h) > 1:
                split_vcs.append(('h', j))
            for fi in range(npriv(lk[j])):
                iv_f = [(5, 9)] if (lk[j] >= 9 and fi == 1) else intervals(vmap.get(200 + 3 * j + fi, [5, 6, 7, 8, 9]))
                var_opts[('f', j, fi)] = iv_f
                if len(iv_f) > 1:
                    split_vcs.append(('f', j, fi))
        for combo in itertools.product(*[var_opts[k] for k in split_vcs]):
            ch = dict(zip(split_vcs, combo))
            flat = []
            for j in range(d):
                flat.append(ch.get(('h', j), var_opts[('h', j)][0]))
                for fi in range(npriv(lk[j])):
                    flat.append(ch.get(('f', j, fi), var_opts[('f', j, fi)][0]))
            by_word[(d, lf['link'])].append(tuple(flat))

    canon_map = {}
    raw_cnt = sum(len(v) for v in by_word.values())
    word_merged_cnt = 0
    for (d, lstr), items in sorted(by_word.items()):
        lk = [int(c) for c in lstr]
        s_items = set(items)
        changed = True
        while changed:
            changed = False
            cur = sorted(s_items)
            m = len(cur[0])
            for coord in range(m):
                groups = C.defaultdict(list)
                for it in cur:
                    groups[it[:coord] + it[coord + 1:]].append(it[coord])
                new_items = set()
                any_g = False
                for key, rngs in groups.items():
                    sr = sorted(rngs)
                    res = [sr[0]]
                    for lo, hi in sr[1:]:
                        if lo <= res[-1][1] + 1:
                            res[-1] = (res[-1][0], max(res[-1][1], hi))
                            any_g = True
                        else:
                            res.append((lo, hi))
                    for r in res:
                        new_items.add(key[:coord] + (r,) + key[coord:])
                if any_g:
                    s_items = new_items
                    changed = True
                    break
        lst = sorted(s_items)
        word_merged_cnt += len(lst)
        for i in range(len(lst)):
            for j in range(i + 1, len(lst)):
                assert not all(max(a[0], b[0]) <= min(a[1], b[1]) for a, b in zip(lst[i], lst[j]))
        for it in lst:
            idx = 0
            slots = []
            for sp in lk:
                h = it[idx]
                idx += 1
                fns = tuple(it[idx + f] for f in range(npriv(sp)))
                idx += npriv(sp)
                if all(f == FULL for f in fns):
                    fns = ()
                slots.append((sp, sp, h[0], h[1], fns))
            slots = tuple(slots)
            cp = canon_picture(slots)
            canon_map[cp] = slots

    canon_boxes = [canon_map[k] for k in sorted(canon_map)]
    print(f'Exact box reduction: {len(leaves)} leaves -> {raw_cnt} raw boxes -> {word_merged_cnt} word-merged -> {len(canon_boxes)} canonical boxes')
    return canon_boxes


def main():
    sc, P = parse(RULES_588)
    assert sc == 60
    rsst = [p for p in P if p['pre'] == 'drule']
    st = [p for p in P if p['pre'].startswith('ST')]
    rsst_s3 = [to3(p['slots']) for p in rsst]
    leaves = [json.loads(l) for l in open(R1_LEAVES)]

    # 1. Level 1: 114 word-exact 1-ring FORWARD boxes
    words = sorted(set((lf['d'], lf['link']) for lf in leaves))
    w114_boxes = []
    for d, lstr in words:
        slots = tuple((int(c), int(c), 5, 9, ()) for c in lstr)
        w114_boxes.append(canon_picture(slots)[1])

    parts_114_b1_78 = list(rsst) + list(st)
    rsst_240 = [dict(p, w=p['w'] * 4) for p in rsst]
    st_240 = [dict(p, w=p['w'] * 4) for p in st]

    # Scale mult = 4 (SCALE 240, W=24) handles 1,2,3,4 eligible spokes cleanly even on mirror pairs!
    elig_counts_114 = [sum(1 for s in cs if s[0] >= 7) for cs in w114_boxes]
    mult_114 = 4
    print(f'114 words |elig| dist: {C.Counter(elig_counts_114)}, using scale_mult={mult_114} (M={60*mult_114})')
    parts_114_u = [dict(p, w=p['w'] * mult_114) for p in (rsst + st)]

    from prepare_ledgers import rotate_to_target, mirror_slots
    for idx, cs in enumerate(w114_boxes):
        h = len(cs)
        auts = []
        for is_ref, T in [(0, cs), (1, tuple(refl_0(cs)))]:
            for r in range(h):
                if tuple(T[r:] + T[:r]) == cs:
                    auts.append((is_ref, r))
        rot_r = [r for ir, r in auts if ir == 0 and r > 0]
        assert not rot_r, (idx, cs, auts)
        refl_r = [r for ir, r in auts if ir == 1]
        elig = [spoke_stats(cs, i, rsst, rsst_s3, compute_slack=False) for i in range(h) if cs[i][0] >= 7]
        pool78 = [e for e in elig if e['deg'] in (7, 8)] or elig
        e_b1 = min(pool78, key=lambda e: (e['n5_first'], e['deg'], e['spoke']))
        rm = {i: (-(refl_r[0] + i)) % h for i in range(h)} if refl_r else None
        sp = e_b1['spoke']
        tw = {sp: 3, rm[sp]: 3} if (rm and rm[sp] != sp) else {sp: 6}
        p_b1 = make_parts_for_ledger(idx, cs, auts, tw, 'F114B1')
        parts_114_b1_78.extend(p_b1)
        assert sum(p['w'] * sum(1 for r in range(h) if tuple(cs[r:] + cs[:r]) == p['slots']) for p in p_b1) == 6

        W_tot = 6 * mult_114
        per_elig = W_tot // len(elig)
        assert W_tot % len(elig) == 0
        tw_u = {e['spoke']: per_elig for e in elig}
        p_u = make_parts_for_ledger(idx, cs, auts, tw_u, 'F114U')
        parts_114_u.extend(p_u)
        assert sum(p['w'] * sum(1 for r in range(h) if tuple(cs[r:] + cs[:r]) == p['slots']) for p in p_u) == W_tot

    write_rules(os.path.join(RULE_DIR, 'rules_fwd_114_b1_78.txt'), 60, parts_114_b1_78)
    write_rules(os.path.join(RULE_DIR, 'rules_fwd_114_uniform.txt'), 60 * mult_114, parts_114_u)
    print(f'Wrote 114-word rules: b1_78={len(parts_114_b1_78)} parts, uniform={len(parts_114_u)} parts (M={60*mult_114})')

    # 2. Level 2: 498 exact canonical Round-1 leaf boxes
    boxes_498 = extract_498_exact_boxes(leaves)
    parts_498_canon = list(rsst) + list(st)
    parts_498_b1 = list(rsst) + list(st)
    parts_498_b2 = list(rsst) + list(st)
    parts_498_u240 = list(rsst_240) + list(st_240)
    parts_498_u78_240 = list(rsst_240) + list(st_240)

    for idx, cs in enumerate(boxes_498):
        h = len(cs)
        auts = [(0, 0)]
        elig = [spoke_stats(cs, i, rsst, rsst_s3, compute_slack=True) for i in range(h) if cs[i][0] >= 7]
        pool78 = [e for e in elig if e['deg'] in (7, 8)] or elig

        e_c = min(pool78, key=lambda e: (e['spoke'],))
        e_b1 = min(pool78, key=lambda e: (e['n5_first'], e['n5_vis'], e['deg'], e['spoke']))
        e_b2 = min(pool78, key=lambda e: (e['exp_rsst'], e['n5_first'], e['deg'], e['spoke']))

        parts_498_canon.extend(make_parts_for_ledger(idx, cs, auts, {e_c['spoke']: 6}, 'F498C'))
        parts_498_b1.extend(make_parts_for_ledger(idx, cs, auts, {e_b1['spoke']: 6}, 'F498B1'))
        parts_498_b2.extend(make_parts_for_ledger(idx, cs, auts, {e_b2['spoke']: 6}, 'F498B2'))

        tw_u = {e['spoke']: 24 // len(elig) for e in elig}
        parts_498_u240.extend(make_parts_for_ledger(idx, cs, auts, tw_u, 'F498U'))

        tw_u78 = {e['spoke']: 24 // len(pool78) for e in pool78}
        parts_498_u78_240.extend(make_parts_for_ledger(idx, cs, auts, tw_u78, 'F498U78'))

    write_rules(os.path.join(RULE_DIR, 'rules_fwd_498_canon_min_78.txt'), 60, parts_498_canon)
    write_rules(os.path.join(RULE_DIR, 'rules_fwd_498_b1_78.txt'), 60, parts_498_b1)
    write_rules(os.path.join(RULE_DIR, 'rules_fwd_498_b2_slack_78.txt'), 60, parts_498_b2)
    write_rules(os.path.join(RULE_DIR, 'rules_fwd_498_uniform_240.txt'), 240, parts_498_u240)
    write_rules(os.path.join(RULE_DIR, 'rules_fwd_498_uniform78_240.txt'), 240, parts_498_u78_240)
    print('Wrote all 498-box Round-2 FORWARD rule files:',
          len(parts_498_canon), len(parts_498_b1), len(parts_498_b2), len(parts_498_u240), len(parts_498_u78_240))


if __name__ == '__main__':
    main()
