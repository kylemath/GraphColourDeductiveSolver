#!/usr/bin/env python3
"""Step 4: Negative controls on active_588.txt with fast_compress --mode sep and verify_compact_4ct."""
import sys, os, subprocess, re

sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge')
import rules_io

FC_BIN = '/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/bin/fast_compress'
POOL = '/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt'
ACTIVE = '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/active_588.txt'
OUTDIR = '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge'


def run_sep(rules_path, out_jsonl, threads=6):
    cmd = [FC_BIN, '--pool', POOL, '--rules', rules_path, '--active', ACTIVE, '--mode', 'sep', '--out', out_jsonl, '--threads', str(threads)]
    p = subprocess.run(cmd, capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


def main():
    base_txt = os.path.join(OUTDIR, 'rules_mirror_closed_499.txt')
    # Also check relaxed final rule set if present
    relaxed_txt = os.path.join(OUTDIR, 'rules_relaxed_final.txt')
    target_txt = relaxed_txt if os.path.exists(relaxed_txt) else base_txt
    scale_M, parts = rules_io.load_rules_txt(target_txt)
    print(f'Running Step 4 Negative Controls against: {target_txt} ({len(parts)} parts)')

    # NC1: Drop one essential mirror-class pair (or single hub-5 drule / SP_ part)
    # Pick a weight=+6 hub-5 or hub-7 part whose removal violates sep!
    drop_idx = None
    for i, (tag, h, w, subs) in enumerate(parts):
        if h == 5 and w == 6:
            drop_idx = i
            break
    nc1_parts = [p for i, p in enumerate(parts) if i != drop_idx]
    nc1_txt = os.path.join(OUTDIR, 'nc1_drop_essential.txt')
    nc1_jsonl = os.path.join(OUTDIR, 'nc1_drop_essential.jsonl')
    rules_io.export_txt(nc1_parts, scale_M, nc1_txt)
    rc1, out1 = run_sep(nc1_txt, nc1_jsonl, threads=6)
    print('\n=== NC1: Drop 1 essential part ===')
    print(f'Dropped: {parts[drop_idx][0]} (h={parts[drop_idx][1]}, w={parts[drop_idx][2]}), returncode={rc1}')
    print(out1.strip())
    assert rc1 != 0, 'NC1 failed to catch dropped essential part!'

    # NC2: Over-widen a binding literal on a hub-7/8 positive rule (widen all spoke/hat/fan to [5,9] -> Karp blowup / violated > 0)
    nc2_parts = list(parts)
    widen_idx = None
    for i, (tag, h, w, subs) in enumerate(nc2_parts):
        if h == 7 and w == 6:
            wide_subs = tuple(((5, 9), (5, 9), ()) for _ in subs)
            if subs != wide_subs:
                widen_idx = i
                nc2_parts[i] = (tag, h, w, wide_subs)
                break
    assert widen_idx is not None, 'No non-trivial h=7 w=6 part found for NC2!'
    nc2_txt = os.path.join(OUTDIR, 'nc2_overwiden_literal.txt')
    nc2_jsonl = os.path.join(OUTDIR, 'nc2_overwiden_literal.jsonl')
    rules_io.export_txt(nc2_parts, scale_M, nc2_txt)
    rc2, out2 = run_sep(nc2_txt, nc2_jsonl, threads=6)
    print('\n=== NC2: Over-widen binding literals on a hub-7 w=6 part ===')
    print(f'Over-widened: {parts[widen_idx][0]} (h={parts[widen_idx][1]}, w={parts[widen_idx][2]}), returncode={rc2}')
    print(out2.strip())
    assert rc2 != 0, 'NC2 failed to catch over-widening!'

    # NC3: Over-widen a SINGLE binding literal (fan or hat on hub-5 STm_ w=-6 or hub-7 w=6)
    nc3_parts = list(parts)
    widen3_idx = None
    changed_desc = None
    for i, (tag, h, w, subs) in enumerate(nc3_parts):
        if h == 5 and w == -6:
            s_mut = list(subs)
            for j, (sp, hat, fans) in enumerate(s_mut):
                if fans and any(f != (5, 9) for f in fans):
                    s_mut[j] = (sp, hat, ())
                    widen3_idx = i
                    changed_desc = f'spoke {j} fans {fans} -> FULL'
                    break
                if hat != (5, 9):
                    s_mut[j] = (sp, (5, 9), fans)
                    widen3_idx = i
                    changed_desc = f'spoke {j} hat {hat} -> FULL'
                    break
            if widen3_idx is not None:
                nc3_parts[i] = (tag, h, w, tuple(s_mut))
                break
    assert widen3_idx is not None, 'No non-FULL literal found on h=5 w=-6 for NC3!'
    nc3_txt = os.path.join(OUTDIR, 'nc3_overwiden_single_fan.txt')
    nc3_jsonl = os.path.join(OUTDIR, 'nc3_overwiden_single_fan.jsonl')
    rules_io.export_txt(nc3_parts, scale_M, nc3_txt)
    rc3, out3 = run_sep(nc3_txt, nc3_jsonl, threads=6)
    print('\n=== NC3: Over-widen single literal on hub-5 w=-6 part ===')
    print(f'Over-widened 1 slot of: {parts[widen3_idx][0]} ({changed_desc}), returncode={rc3}')
    print(out3.strip())
    assert rc3 != 0, 'NC3 failed to catch single-literal over-widening!'


if __name__ == '__main__':
    main()
