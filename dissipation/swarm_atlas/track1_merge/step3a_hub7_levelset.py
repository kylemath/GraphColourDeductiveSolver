#!/usr/bin/env python3
"""Step 3(a) Hub 7 + cross-weight bridge + positive-only level-set analysis."""
import sys, os, time, random, collections as C

sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code/fable')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge')
os.environ['RULES'] = '/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt'
import common, merge
import rules_io
import explore_levelset as el
import explore_levelset2 as el2
import test_overlap_levelset as tol

FULL = (5, 9)


def test_split3_crossweight_bridges(orig_parts, m497_parts):
    """Test if splitting w=6 boxes into (3, 3) lets any w=6 box bridge two w=3 neighbors (3 -> 2 parts)."""
    print('=== Cross-Weight (w=6 -> 3+3) Bridge Search ===', flush=True)
    for h in (5, 6, 7, 8):
        m_h = [(s, w) for _, hub, w, s in m497_parts if hub == h]
        # Index by coordinate-blanked signature (c, blank_box)
        by_blank = C.defaultdict(list)
        for idx, (s, w) in enumerate(m_h):
            box = (h, s)
            for c in merge.coords(box):
                b = merge.blank(box, c)
                if b is not None:
                    by_blank[(c, b)].append((idx, w, merge.get(box, c)))

        # Find w=6 boxes with >=2 w=3 adjacent neighbors along different (or same) axes
        w6_neighbors = C.defaultdict(list)
        for (c, b), items in by_blank.items():
            if len(items) < 2:
                continue
            for i in range(len(items)):
                for j in range(len(items)):
                    if i == j:
                        continue
                    idx1, w1, iv1 = items[i]
                    idx2, w2, iv2 = items[j]
                    if w1 == 6 and w2 == 3 and (iv1[1] + 1 == iv2[0] or iv2[1] + 1 == iv1[0]):
                        merged_iv = (min(iv1[0], iv2[0]), max(iv1[1], iv2[1]))
                        w6_neighbors[idx1].append((idx2, c, merged_iv))

        bridges = {k: v for k, v in w6_neighbors.items() if len(v) >= 2}
        single_adj = {k: v for k, v in w6_neighbors.items() if len(v) == 1}
        print(f'  Hub {h}: w=6 with >=2 w=3 1-coord neighbors: {len(bridges)} (total w=6 with >=1 w=3 neighbor: {len(w6_neighbors)})', flush=True)
        for k, nbrs in list(bridges.items())[:5]:
            print(f'    idx={k} s6={m_h[k][0]} -> nbrs={[(idx2, c) for idx2, c, _ in nbrs]}', flush=True)


def test_hub7_fast_overlap(orig_parts, m497_parts):
    """Fast candidate generation & MILP for Hub 7 (395 orig -> 320 m497)."""
    t0 = time.time()
    h = 7
    orig_h = [(w, s) for _, hub, w, s in orig_parts if hub == h]
    m497_h = [(s, w) for _, hub, w, s in m497_parts if hub == h]
    r_lvl, n_lvl = el.build_level_mdd(orig_h, h)
    print(f'\nHub 7 MDD built in {time.time()-t0:.2f}s (nodes={len(n_lvl)})', flush=True)

    cands = {}
    def add_cand(cs, ws):
        cs = el.clean_slots(el.norm_slots_full(cs))
        cands.setdefault(cs, set()).update(ws)

    P = common.load()
    P_h = [p for p in P if p['hub'] == h]
    for w, s in orig_h:
        add_cand(s, [w] if w < 0 else [3, 6])
    for s, w in m497_h:
        add_cand(s, [w] if w < 0 else [3, 6])
    for seed in range(6):
        _, Wm = merge.reduce(P_h, seed)
        for (hub, s), w in Wm.items():
            add_cand(s, [w] if w < 0 else [3, 6])

    rng = random.Random(777)
    # 1. Expand unique m497 boxes inside F >= 3 and F >= 6 (1 pass)
    for s, w in m497_h:
        if w > 0:
            es3 = tol.expand_max(r_lvl, n_lvl, s, min_val=3, rng=rng)
            add_cand(es3, [3])
            if w >= 6:
                es6 = tol.expand_max(r_lvl, n_lvl, s, min_val=6, rng=rng)
                add_cand(es6, [3, 6])

    # 2. Check close pairs (<= 2 differing slots) for F >= 3 bridges!
    pos_list = list({el.clean_slots(s) for s, w in m497_h if w > 0})
    n_bridges = 0
    for i in range(len(pos_list)):
        for j in range(i + 1, len(pos_list)):
            diffs = sum(1 for a, b in zip(pos_list[i], pos_list[j]) if a != b)
            if diffs <= 2:
                # Also check total interval diffs <= 2
                cdiffs = 0
                for (sa, ha, fa), (sb, hb, fb) in zip(pos_list[i], pos_list[j]):
                    if sa != sb: cdiffs += 1
                    if ha != hb: cdiffs += 1
                    if fa != fb: cdiffs += 1
                if cdiffs <= 2:
                    bb = tol.box_bbox(pos_list[i], pos_list[j])
                    mn = el2.box_min_on_mdd(r_lvl, n_lvl, el.norm_slots_full(bb))
                    if mn >= 3:
                        n_bridges += 1
                        add_cand(bb, [3, 6] if mn >= 6 else [3])
                        es = tol.expand_max(r_lvl, n_lvl, bb, min_val=3, rng=rng)
                        add_cand(es, [3])

    cands_signed = [(cs, sorted(ws)) for cs, ws in cands.items()]
    print(f'Hub 7 fast cands: total={len(cands_signed)} (2-coord bridges={n_bridges}), gen_time={time.time()-t0:.2f}s', flush=True)

    res = tol.solve_exact_box_cover_milp(orig_h, cands_signed, h, baseline_count=len(m497_h), time_limit=60.0, allow_colgen=False)
    if res and res.get('status') == 'EXACT':
        w_cnt = C.Counter(w for w, _ in res['boxes'])
        print(f'  [Hub 7 SIGNED MILP] EXACT count={len(res["boxes"])} (vs m497={len(m497_h)}), weights={dict(sorted(w_cnt.items()))}, iters={res["iters"]}, pts={res["pts"]}', flush=True)
    else:
        print(f'  [Hub 7 SIGNED MILP] {res}', flush=True)


def main():
    _, orig_parts = rules_io.load_rules_txt('/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt')
    _, m497_parts = rules_io.load_rules_txt('/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/rules_fable_merge_497.txt')
    test_split3_crossweight_bridges(orig_parts, m497_parts)
    test_hub7_fast_overlap(orig_parts, m497_parts)


if __name__ == '__main__':
    main()
