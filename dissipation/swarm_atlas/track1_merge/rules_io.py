#!/usr/bin/env python3
"""Shared rule I/O, counting, mirror-closure, and Phase-1/Karp utilities for track1_merge."""
import sys, os, json
from collections import Counter

sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code/fable')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633')

FULL = (5, 9)


def clean_slots(slots):
    out = []
    for sp, hat, fans in slots:
        sp_t = (int(sp[0]), int(sp[1]))
        hat_t = (int(hat[0]), int(hat[1]))
        if fans and any(tuple(f) != FULL for f in fans):
            assert sp_t[0] == sp_t[1] and 6 <= sp_t[0] <= 8, (sp_t, fans)
            assert len(fans) == sp_t[0] - 5, (sp_t, fans)
            out.append((sp_t, hat_t, tuple((int(a), int(b)) for a, b in fans)))
        else:
            out.append((sp_t, hat_t, ()))
    return tuple(out)


def mirror_slots(slots):
    n = len(slots)
    return tuple(
        (slots[(4 - k) % n][0], slots[(5 - k) % n][1], tuple(reversed(slots[(4 - k) % n][2])))
        for k in range(n)
    )


def load_rules_txt(path):
    """Parse synth_rules format -> (scale_M, [(tag, hub, w, clean_slots), ...])."""
    lines = [ln.strip() for ln in open(path) if ln.strip() and not ln.strip().startswith('#')]
    assert lines[0].startswith('SCALE '), lines[0]
    scale_M = int(lines[0].split()[1])
    assert lines[1].startswith('PARTS '), lines[1]
    nparts = int(lines[1].split()[1])
    assert len(lines) == 2 + nparts
    parts = []
    for ln in lines[2:]:
        toks = ln.split()
        tag = toks[0]
        n = int(toks[1])
        w = int(toks[2])
        idx = 3
        subs = []
        for _ in range(n):
            sp = (int(toks[idx]), int(toks[idx + 1]))
            hat = (int(toks[idx + 2]), int(toks[idx + 3]))
            nf = int(toks[idx + 4])
            idx += 5
            fans = []
            for _ in range(nf):
                fans.append((int(toks[idx]), int(toks[idx + 1])))
                idx += 2
            subs.append((sp, hat, tuple(fans)))
        assert idx == len(toks), (tag, idx, len(toks))
        parts.append((tag, n, w, clean_slots(subs)))
    return scale_M, parts


def parts_dict_to_list(W_dict, prefix='P'):
    """Convert {(hub, slots): weight} -> sorted [(tag, hub, w, clean_slots)]."""
    items = sorted(((h, clean_slots(s), int(w)) for (h, s), w in W_dict.items() if w != 0))
    # Build mirror-paired tags when possible
    item_map = {(h, s): w for h, s, w in items}
    seen = set()
    out = []
    idx = 0
    for h, s, w in items:
        if (h, s) in seen:
            continue
        ms = mirror_slots(s)
        if ms == s:
            seen.add((h, s))
            out.append((f'{prefix}_h{h}_{idx:04d}', h, w, s))
            idx += 1
        elif (h, ms) in item_map and item_map[(h, ms)] == w:
            seen.add((h, s))
            seen.add((h, ms))
            out.append((f'{prefix}_h{h}_{idx:04d}a', h, w, s))
            out.append((f'{prefix}_h{h}_{idx:04d}b', h, w, ms))
            idx += 1
        else:
            seen.add((h, s))
            out.append((f'{prefix}_h{h}_{idx:04d}_asym', h, w, s))
            idx += 1
    return out


def rule_stats(parts_list):
    """Exact counts: parts, mirror classes, mirror mismatches, non-wildcard literals."""
    sp_lits = 0
    hat_lits = 0
    fan_lits = 0
    multi = Counter()
    by_hub = Counter()
    by_w = Counter()
    for _, h, w, subs in parts_list:
        cs = clean_slots(subs)
        multi[(h, cs, w)] += 1
        by_hub[h] += 1
        by_w[w] += 1
        for sp, hat, fans in cs:
            if sp != FULL:
                sp_lits += 1
            if hat != FULL:
                hat_lits += 1
            for f in fans:
                if f != FULL:
                    fan_lits += 1
    mismatches = 0
    self_mirror = 0
    pair_items = 0
    classes = 0
    visited = set()
    for (h, cs, w), cnt in multi.items():
        if (h, cs, w) in visited:
            continue
        mcs = mirror_slots(cs)
        mcnt = multi.get((h, mcs, w), 0)
        if mcs == cs:
            self_mirror += cnt
            classes += cnt
            visited.add((h, cs, w))
        elif (h, mcs, w) in multi:
            visited.add((h, cs, w))
            visited.add((h, mcs, w))
            common_cnt = min(cnt, mcnt)
            pair_items += 2 * common_cnt
            mismatches += abs(cnt - mcnt)
            classes += common_cnt + abs(cnt - mcnt)
        else:
            visited.add((h, cs, w))
            mismatches += cnt
            classes += cnt
    return {
        'parts': len(parts_list),
        'mirror_classes': classes,
        'self_mirror_parts': self_mirror,
        'mirror_mismatches': mismatches,
        'non_wildcard_literals': sp_lits + hat_lits + fan_lits,
        'sp_literals': sp_lits,
        'hat_literals': hat_lits,
        'fan_literals': fan_lits,
        'by_hub': dict(sorted(by_hub.items())),
        'by_weight': dict(sorted(by_w.items())),
    }


def export_txt(parts_list, scale_M, path):
    with open(path, 'w') as f:
        f.write(f'SCALE {scale_M}\n')
        f.write(f'PARTS {len(parts_list)}\n')
        for tag, h, w, subs in parts_list:
            cs = clean_slots(subs)
            assert len(cs) == h and w != 0
            toks = [tag, str(h), str(w)]
            for sp, hat, fans in cs:
                toks.extend([str(sp[0]), str(sp[1]), str(hat[0]), str(hat[1]), str(len(fans))])
                for fr in fans:
                    toks.extend([str(fr[0]), str(fr[1])])
            f.write(' '.join(toks) + '\n')


def export_json(parts_list, scale_M, path):
    arr = []
    for tag, h, w, subs in parts_list:
        cs = clean_slots(subs)
        arr.append({
            'tag': tag,
            'hub': h,
            'target': 2,
            'weight': w,
            'subs': [
                [[sp[0], sp[1]], [hat[0], hat[1]], [[fr[0], fr[1]] for fr in fans]]
                for sp, hat, fans in cs
            ],
        })
    obj = {'scale_M': scale_M, 'count': len(arr), 'parts': arr}
    with open(path, 'w') as f:
        json.dump(obj, f)


def verify_phase1_and_karp_py(json_path):
    """Run verify_compact_4ct's Phase 1 (mirror closure + sphere conservation) in Python."""
    import verify_compact_4ct as v
    scale_M, parts = v.load_and_verify_rules(json_path)
    parts_by_n = {5: [], 6: [], 7: [], 8: []}
    for tag, w, subs in parts:
        parts_by_n[len(subs)].append((tag, w, subs))
    T_ico = v.make_icosahedron()
    v.verify_sphere_discharging_and_windows(T_ico, scale_M, parts_by_n)
    T_mix = v.build_mixed_degree_sphere()
    v.verify_sphere_discharging_and_windows(T_mix, scale_M, parts_by_n)
    return scale_M, len(parts)
