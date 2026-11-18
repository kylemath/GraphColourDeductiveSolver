#!/usr/bin/env python3
"""Post-process fast_widen output:
1. Convert widened parts to clean format, check mirror symmetry & exact stats.
2. Test mirror-closed exact box merging (merge_mirror_closed across seeds 0..49)
   and unrestricted merge.reduce (seeds 0..19) to see whether literal widening unlocks extra merges < 499 / < 497.
3. Export rules_relaxed_raw.json/.txt and rules_relaxed_final.json/.txt, and run
   verify_compact_4ct Phase 1 + unmodified fast_compress --mode sep.
"""
import sys, os, subprocess, time
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code/fable')
os.environ['RULES'] = '/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt'

import common, merge
import rules_io
import step2_mirror_and_caveat as s2

OUTDIR = '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge'
FC_BIN = '/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/bin/fast_compress'
POOL = '/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt'
ACTIVE = os.path.join(OUTDIR, 'active_588.txt')


def to_fable_dicts(parts_list):
    out = []
    for tag, h, w, subs in parts_list:
        out.append({
            'tag': tag,
            'hub': h,
            'w': w,
            'slots': [
                (sp[0], sp[1], hat[0], hat[1], list(fans))
                for sp, hat, fans in subs
            ],
        })
    return out


def main():
    raw_txt = os.path.join(OUTDIR, 'rules_relaxed_raw.txt')
    raw_json = os.path.join(OUTDIR, 'rules_relaxed_raw.json')
    scale_M, raw_parts = rules_io.load_rules_txt(raw_txt)
    print('=== Widened raw stats ===')
    print(rules_io.rule_stats(raw_parts))
    rules_io.export_json(raw_parts, scale_M, raw_json)
    m_res, c_res = rules_io.verify_phase1_and_karp_py(raw_json)
    print(f'[PASS] Phase 1 on rules_relaxed_raw.json: scale_M={m_res}, parts={c_res}')

    # Check if two widened parts became identical (same (h, clean_slots)) with weights to sum,
    # and run merge_mirror_closed across seeds 0..49
    P_fable = to_fable_dicts(raw_parts)
    best_mc = None
    mc_counts = {}
    for seed in range(50):
        W_mc = s2.merge_mirror_closed(P_fable, seed=seed)
        cnt = len(W_mc)
        mc_counts[cnt] = mc_counts.get(cnt, 0) + 1
        if best_mc is None or cnt < len(best_mc[0]):
            best_mc = (W_mc, seed)
    print(f'merge_mirror_closed(widened, seeds 0..49) counts: {dict(sorted(mc_counts.items()))}')

    # Also test unrestricted merge.reduce across seeds 0..19 for comparison
    unr_counts = {}
    best_unr = None
    for seed in range(20):
        _, W_unr = merge.reduce(P_fable, seed=seed)
        cnt = len(W_unr)
        unr_counts[cnt] = unr_counts.get(cnt, 0) + 1
        if best_unr is None or cnt < len(best_unr[0]):
            best_unr = (W_unr, seed)
    print(f'unrestricted merge.reduce(widened, seeds 0..19) counts: {dict(sorted(unr_counts.items()))}')

    W_best_mc, best_seed = best_mc
    final_parts = rules_io.parts_dict_to_list(W_best_mc, 'REL')
    print(f'=== Final mirror-closed relaxed+merged stats (seed={best_seed}) ===')
    st_fin = rules_io.rule_stats(final_parts)
    print(st_fin)
    assert st_fin['mirror_mismatches'] == 0

    fin_txt = os.path.join(OUTDIR, 'rules_relaxed_final.txt')
    fin_json = os.path.join(OUTDIR, 'rules_relaxed_final.json')
    rules_io.export_txt(final_parts, scale_M, fin_txt)
    rules_io.export_json(final_parts, scale_M, fin_json)

    # Also save best unrestricted merge if strictly fewer parts
    unr_parts = rules_io.parts_dict_to_list(best_unr[0], 'RELU')
    unr_st = rules_io.rule_stats(unr_parts)
    print(f'=== Unrestricted relaxed+merged stats (seed={best_unr[1]}) ===')
    print(unr_st)
    unr_txt = os.path.join(OUTDIR, 'rules_relaxed_unrestricted_merged.txt')
    rules_io.export_txt(unr_parts, scale_M, unr_txt)

    # Phase 1 verification on rules_relaxed_final.json
    m2, c2 = rules_io.verify_phase1_and_karp_py(fin_json)
    print(f'[PASS] Phase 1 on rules_relaxed_final.json: scale_M={m2}, parts={c2}')

    # Full unmodified fast_compress --mode sep on rules_relaxed_final.txt
    sep_out = os.path.join(OUTDIR, 'sep_relaxed_final.jsonl')
    cmd = [FC_BIN, '--pool', POOL, '--rules', fin_txt, '--active', ACTIVE, '--mode', 'sep', '--out', sep_out, '--threads', '6']
    print('Running:', ' '.join(cmd), flush=True)
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True)
    print(f'fast_compress rc={p.returncode} ({time.time()-t0:.2f}s)')
    print(p.stdout.strip())
    if p.stderr.strip():
        print('STDERR:', p.stderr.strip())
    assert p.returncode == 0, 'fast_compress --mode sep FAILED on rules_relaxed_final.txt!'


if __name__ == '__main__':
    main()
