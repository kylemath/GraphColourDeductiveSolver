#!/usr/bin/env python3
"""Step 2: Mirror-closed exact merge, Phase-1 verification, and third-ring upper-reading caveat quantification."""
import sys, os, random, time, collections as C, itertools

sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code/fable')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge')

os.environ['RULES'] = '/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt'
import common, merge
import rules_io
import explore_levelset as el
import verify_compact_4ct as v4

OUTDIR = '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge'
ORIG_TXT = '/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt'


def merge_mirror_closed(P, seed=0):
    rng = random.Random(seed)
    W = {}
    for p in P:
        h, s = common.norm(p)
        k = (h, rules_io.clean_slots(s))
        W[k] = W.get(k, 0) + p['w']
    W = {k: w for k, w in W.items() if w != 0}

    while True:
        # Index buckets by (h, w, c, blank_signature)
        buckets = C.defaultdict(list)
        for k, w in W.items():
            h, s = k
            for c in merge.coords(k):
                b = merge.blank(k, c)
                if b is not None:
                    buckets[(h, w, c, b)].append((k, merge.get(k, c)))

        moves = []
        for (h, w, c, b), grp in buckets.items():
            if len(grp) < 2:
                continue
            grp.sort(key=lambda t: t[1])
            for idx in range(len(grp) - 1):
                (k1, (lo1, hi1)), (k2, (lo2, hi2)) = grp[idx], grp[idx + 1]
                if hi1 + 1 == lo2:
                    _, s_raw = merge.put(k1, c, (lo1, hi2))
                    s_new = rules_io.clean_slots(s_raw)
                    ms_new = rules_io.mirror_slots(s_new)
                    mk1 = (h, rules_io.mirror_slots(k1[1]))
                    mk2 = (h, rules_io.mirror_slots(k2[1]))
                    if ms_new == s_new:
                        moves.append(('self', (k1, k2, (h, s_new), w)))
                    elif mk1 in W and mk2 in W and W[mk1] == w and W[mk2] == w and len({k1, k2, mk1, mk2}) == 4:
                        pair_a = tuple(sorted([k1, k2]))
                        pair_b = tuple(sorted([mk1, mk2]))
                        if pair_a < pair_b:
                            moves.append(('pair', (k1, k2, (h, s_new), mk1, mk2, (h, ms_new), w)))

        if not moves:
            break
        rng.shuffle(moves)
        # Try applying non-overlapping moves greedily
        changed = False
        for kind, data in moves:
            if kind == 'self':
                k1, k2, kn, w = data
                if k1 in W and k2 in W and W[k1] == w and W[k2] == w:
                    del W[k1]
                    del W[k2]
                    W[kn] = w
                    changed = True
            else:
                k1, k2, kn, mk1, mk2, mkn, w = data
                if k1 in W and k2 in W and mk1 in W and mk2 in W:
                    if len({k1, k2, mk1, mk2}) == 4 and kn not in W and mkn not in W:
                        del W[k1]; del W[k2]; del W[mk1]; del W[mk2]
                        W[kn] = w; W[mkn] = w
                        changed = True
        if not changed:
            break
    return W


def main():
    P = common.load()
    scale_M, orig_parts = rules_io.load_rules_txt(ORIG_TXT)
    print('orig_604 stats:', rules_io.rule_stats(orig_parts))

    # Dedup check (with exact weight summing, matching merge.py!)
    W_dedup = {}
    dup_events = []
    for p in P:
        k = common.norm(p)
        if k in W_dedup:
            dup_events.append((p['tag'], p['hub'], W_dedup[k], p['w']))
        W_dedup[k] = W_dedup.get(k, 0) + p['w']
    print('5 dup events in common.norm(P):', dup_events)
    dedup_parts = rules_io.parts_dict_to_list(W_dedup, 'DEDUP')
    print('dedup_599 stats:', rules_io.rule_stats(dedup_parts))

    # 1. Unrestricted merge.reduce across seeds 0..50
    best_unres = None
    unres_counts = C.Counter()
    unres_mc = []
    for seed in range(51):
        _, Wm = merge.reduce(P, seed)
        unres_counts[len(Wm)] += 1
        st_m = rules_io.rule_stats(rules_io.parts_dict_to_list(Wm, 'U'))
        if st_m['mirror_mismatches'] == 0:
            unres_mc.append((seed, len(Wm), st_m['mirror_classes']))
        if best_unres is None or len(Wm) < len(best_unres[0]):
            best_unres = (Wm, seed)
    print('Unrestricted merge.reduce seeds 0..50 part counts:', dict(sorted(unres_counts.items())))
    print('Unrestricted seeds naturally mirror-closed:', unres_mc)

    m497_scale, m497_parts = rules_io.load_rules_txt(os.path.join(OUTDIR, 'rules_fable_merge_497.txt'))
    print('merge_497 stats:', rules_io.rule_stats(m497_parts))

    # 2. Mirror-closed merge across seeds 0..100
    best_mc = None
    mc_counts = C.Counter()
    for seed in range(101):
        Wm = merge_mirror_closed(P, seed)
        mc_counts[len(Wm)] += 1
        if best_mc is None or len(Wm) < len(best_mc[0]):
            best_mc = (Wm, seed)
    Wm_mc, mc_seed = best_mc
    print('Mirror-closed merge seeds 0..100 part counts:', dict(sorted(mc_counts.items())))
    mc_parts = rules_io.parts_dict_to_list(Wm_mc, 'MC')
    mc_stats = rules_io.rule_stats(mc_parts)
    print(f'best mirror_closed (seed={mc_seed}) stats:', mc_stats)

    # Verify exact MDD equality of best mirror-closed vs orig across all hubs 5..8
    for h in (5, 6, 7, 8):
        orig_h = [(w, el.norm_slots_full(subs)) for _, hub, w, subs in orig_parts if hub == h]
        mc_h = [(w, el.norm_slots_full(subs)) for _, hub, w, subs in mc_parts if hub == h]
        eq = el.check_exact_equal(orig_h, mc_h, h)
        assert eq, f'MDD mismatch on hub {h}!'
    print('Verified exact MDD equality of mirror_closed vs orig_604 across hubs 5..8!')

    # Export mirror-closed txt & json and run verify_compact_4ct Phase 1
    mc_txt = os.path.join(OUTDIR, f'rules_mirror_closed_{len(mc_parts)}.txt')
    mc_json = os.path.join(OUTDIR, f'rules_mirror_closed_{len(mc_parts)}.json')
    rules_io.export_txt(mc_parts, scale_M, mc_txt)
    rules_io.export_json(mc_parts, scale_M, mc_json)
    m_ret, n_ret = rules_io.verify_phase1_and_karp_py(mc_json)
    print(f'[PASS] verify_compact_4ct Phase 1 (mirror involution + icosahedron & mixed sphere conservation): scale_M={m_ret}, parts={n_ret}')

    # Confirm merge_497 fails syntactic check_weighted_mirror_closed
    m497_json = os.path.join(OUTDIR, 'rules_fable_merge_497.json')
    rules_io.export_json(m497_parts, scale_M, m497_json)
    try:
        rules_io.verify_phase1_and_karp_py(m497_json)
        print('UNEXPECTED: merge_497 passed Phase 1!')
    except AssertionError as e:
        print(f'[CONFIRMED] merge_497 fails Phase 1 mirror closure as expected: {e}')

    # 3. Quantify third-ring upper-reading caveat on d=5,6,7 canonical words
    def to_by_n(parts_list):
        d = {5: [], 6: [], 7: [], 8: []}
        for tag, h, w, subs in parts_list:
            d[h].append((tag, w, list(subs)))
        return d

    sets = [
        ('orig_604', to_by_n(orig_parts)),
        ('dedup_599', to_by_n(dedup_parts)),
        ('merge_497', to_by_n(m497_parts)),
        (f'mc_{len(mc_parts)}', to_by_n(mc_parts)),
    ]

    print('\n=== Third-ring open-term & ub0 comparison on canonical words (d=5,6,7) ===')
    for d in (5, 6, 7):
        canon_links = []
        for w in itertools.product((5, 6, 7, 8, 9), repeat=d):
            if v4.is_dihedral_canon(w):
                canon_links.append(list(w))
        windows = [(lk, v4.Window2Ball(d, lk)) for lk in canon_links]

        stats_by_name = {}
        ub0_lists = {}
        for name, pbn in sets:
            tot_pt = 0
            tot_pt_open = 0
            tot_pt_closed = 0
            tot_mt = 0
            tot_mt_open_dropped = 0
            ub0_le0 = 0
            ub0s = []
            max_ub0 = -10**9
            sum_ub0 = 0
            rel_vars_sum = 0
            for lk, W in windows:
                pt, mt = v4.build_ub_lb_terms(W, pbn)
                base_v = scale_M * (6 - d)
                # Count open vs closed in pt and mt
                # Recall build_ub_lb_terms filters open out of mt already, wait let's check both
                p_open = sum(1 for _, io, _, _ in pt if io)
                p_closed = len(pt) - p_open
                tot_pt += len(pt)
                tot_pt_open += p_open
                tot_pt_closed += p_closed
                tot_mt += len(mt)
                ub0 = base_v + sum(wt for _, _, wt, _ in pt) - sum(wt for cs, io, wt, _ in mt if not cs and not io)
                ub0s.append(ub0)
                if ub0 <= 0:
                    ub0_le0 += 1
                if ub0 > max_ub0:
                    max_ub0 = ub0
                sum_ub0 += ub0
                rel = {c for cs, _, _, _ in (pt + mt) for c, _, _ in cs}
                rel_vars_sum += len(rel)
            ub0_lists[name] = ub0s
            stats_by_name[name] = (len(canon_links), ub0_le0, max_ub0, sum_ub0 / len(canon_links), tot_pt, tot_pt_open, tot_pt_closed, tot_mt, rel_vars_sum / len(canon_links))
            print(f'  d={d} {name:10s}: words={len(canon_links):4d} | ub0<=0: {ub0_le0:4d} | max_ub0={max_ub0:4d} | avg_ub0={sum_ub0/len(canon_links):7.2f} | pt={tot_pt:6d} (open={tot_pt_open:6d}, closed={tot_pt_closed:5d}) | mt={tot_mt:6d} | avg_rel={rel_vars_sum/len(canon_links):5.2f}')

        # Compare ub0 deltas: merge_497 vs orig_604 and dedup_599
        diffs_orig = [b - a for a, b in zip(ub0_lists['orig_604'], ub0_lists['merge_497'])]
        diffs_dedup = [b - a for a, b in zip(ub0_lists['dedup_599'], ub0_lists['merge_497'])]
        print(f'  d={d} delta_ub0 (merge_497 - orig_604) : min={min(diffs_orig):+d}, max={max(diffs_orig):+d}, tightened(<0)={sum(1 for x in diffs_orig if x < 0)}, loosened(>0)={sum(1 for x in diffs_orig if x > 0)}')
        print(f'  d={d} delta_ub0 (merge_497 - dedup_599): min={min(diffs_dedup):+d}, max={max(diffs_dedup):+d}, tightened(<0)={sum(1 for x in diffs_dedup if x < 0)}, loosened(>0)={sum(1 for x in diffs_dedup if x > 0)}')


if __name__ == '__main__':
    main()
