#!/usr/bin/env python3
"""Summarize 174-ledger sweep results and emit simultaneous / witness verification rule files."""
import collections as C
import json
import os
import sys

sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow')
from parts import parse
from prepare_ledgers import (
    RULES_588, OUT_DIR, RULE_DIR, refl_0, make_parts_for_ledger, write_rules
)


def single_target_weights(m, chosen_i):
    W = m['W_total']
    rm = {int(k): v for k, v in m['refl_map'].items()} if m['refl_map'] else None
    if rm is not None and rm[chosen_i] != chosen_i:
        assert W % 2 == 0
        return {chosen_i: W // 2, rm[chosen_i]: W // 2}
    return {chosen_i: W}


def to_tuple_slots(slots):
    return tuple((s[0], s[1], s[2], s[3], tuple(tuple(f) for f in s[4])) for s in slots)


def main():
    meta = json.load(open(os.path.join(OUT_DIR, 'ledger_meta.json')))
    sweep_path = os.path.join(OUT_DIR, 'sweep_out.jsonl')
    rows = {r['label']: r for r in (json.loads(l) for l in open(sweep_path))}
    print(f'Loaded {len(rows)} sweep results.')
    if 'sanity_rebuilt_orig' in rows:
        print('sanity_rebuilt_orig:', rows['sanity_rebuilt_orig'])

    essential = 0
    redundant_ids = []
    cats = C.Counter()
    by_hub_cat = C.Counter()
    uniform_pass = 0
    uniform_fail = 0
    fail_deg_counts = C.Counter()
    pass_deg_counts = C.Counter()
    fail_reasons = C.Counter()

    per_ledger = []
    for m in meta:
        lid = m['id']
        r_drop = rows[f'L{lid:03d}_drop']
        is_ess = (r_drop['status'] != 'PASS')
        if is_ess:
            essential += 1
        else:
            redundant_ids.append(lid)

        rm = {int(k): v for k, v in m['refl_map'].items()} if m['refl_map'] else None
        # Count distinct spoke orbits (if symmetric, {sp, rm[sp]} produce identical rule pairs)
        orbits = []
        seen_sp = set()
        for e in m['elig']:
            sp = e['spoke']
            if sp in seen_sp:
                continue
            orb = {sp} if rm is None else {sp, rm[sp]}
            seen_sp |= orb
            res = rows[f'L{lid:03d}_s{sp}']
            orbits.append((sp, e['deg'], res))
            if res['status'] == 'PASS':
                pass_deg_counts[e['deg']] += 1
            else:
                fail_deg_counts[e['deg']] += 1
                fail_reasons[res['status']] += 1

        n_orb = len(orbits)
        n_pass = sum(1 for _, _, r in orbits if r['status'] == 'PASS')
        u_res = rows.get(f'L{lid:03d}_uniform')
        u_pass = (u_res['status'] == 'PASS') if u_res is not None else (n_pass == 1)
        if len(m['elig']) >= 2:
            if u_pass:
                uniform_pass += 1
            else:
                uniform_fail += 1

        if len(m['elig']) == 1:
            cat = 'singleton_elig'
        elif n_pass == n_orb:
            cat = 'fully_flexible'
        elif n_pass >= 2:
            cat = 'partially_flexible'
        elif n_pass == 1:
            cat = 'forced_single'
        else:
            cat = 'forced_split'

        cats[cat] += 1
        by_hub_cat[(m['hub'], cat)] += 1
        per_ledger.append({
            'id': lid,
            'hub': m['hub'],
            'cat': cat,
            'essential': is_ess,
            'n_elig': len(m['elig']),
            'n_orbits': n_orb,
            'n_pass_orbits': n_pass,
            'uniform_pass': u_pass,
            'passing_spokes': [sp for sp, _, r in orbits if r['status'] == 'PASS'],
            'failing_spokes': [(sp, dg, r['status'], r.get('viol_words', -1), r.get('tail_d0', -1), r.get('first_fail', '')) for sp, dg, r in orbits if r['status'] != 'PASS'],
            'orig_weights': m['orig_weights'],
        })

    print('\n=== 174-LEDGER SUMMARY ===')
    print(f'Essential ledgers (FAIL if dropped): {essential}/174; Redundant: {len(redundant_ids)} {redundant_ids[:15]}')
    print('Category counts:', dict(cats))
    print('By hub category:', dict(sorted(by_hub_cat.items())))
    print(f'Uniform split (among |elig|>=2 = 169): PASS={uniform_pass}, FAIL={uniform_fail}')
    print('Passing spoke degrees (orbits):', dict(sorted(pass_deg_counts.items())))
    print('Failing spoke degrees (orbits):', dict(sorted(fail_deg_counts.items())), 'reasons:', dict(fail_reasons))

    with open(os.path.join(OUT_DIR, 'sweep_summary.json'), 'w') as f:
        json.dump(per_ledger, f, indent=2)

    # Emit simultaneous combination test rule files + witness files for official fast_compress!
    _, P = parse(RULES_588)
    rsst = [p for p in P if p['pre'] == 'drule']
    st = [p for p in P if p['pre'].startswith('ST')]
    rsst_240 = [dict(p, w=p['w'] * 4) for p in rsst]
    st_240 = [dict(p, w=p['w'] * 4) for p in st]

    # 1. All single-spoke-compatible ledgers (174 - forced_split) simultaneously using passing min-deg / alt spoke
    #    Wait: specifically test (A) switching ALL fully/partially flexible ledgers to a NON-ORIGINAL passing spoke (when orig is single) or passing canon_min spoke!
    parts_sim_alt = list(rsst) + list(st)
    parts_sim_u240 = list(rsst_240) + list(st_240)
    n_switched_alt = 0
    n_switched_u = 0

    forced_witness = None
    for m, info in zip(meta, per_ledger):
        cs = to_tuple_slots(m['canon_slots'])
        auts = [(0, 0)]
        if m['is_sym']:
            r_ax = [r for r in range(m['hub']) if tuple(refl_0(cs)[r:] + refl_0(cs)[:r]) == cs][0]
            auts.append((1, r_ax))

        # Choose alternative passing single spoke if any exists other than exact orig, else keep orig
        orig_keys = set(int(k) for k in m['orig_weights'])
        alt_cands = [sp for sp in info['passing_spokes'] if {sp} != orig_keys]
        if alt_cands:
            chosen = min(alt_cands)
            tw = single_target_weights(m, chosen)
            n_switched_alt += 1
        elif info['passing_spokes'] and len(orig_keys) > 1 and not m['is_sym']:
            # orig was multi-spoke split, single spoke works!
            chosen = info['passing_spokes'][0]
            tw = single_target_weights(m, chosen)
            n_switched_alt += 1
        else:
            tw = {int(k): v for k, v in m['orig_weights'].items()}
        parts_sim_alt.extend(make_parts_for_ledger(m['id'], cs, auts, tw, 'SIMALT'))

        if len(m['elig']) >= 2 and info['uniform_pass']:
            k = len(m['elig'])
            W240 = m['W_total'] * 4
            tw_u = {e['spoke']: W240 // k for e in m['elig']}
            parts_sim_u240.extend(make_parts_for_ledger(m['id'], cs, auts, tw_u, 'SIMU'))
            n_switched_u += 1
        else:
            tw_o = {int(k): v * 4 for k, v in m['orig_weights'].items()}
            parts_sim_u240.extend(make_parts_for_ledger(m['id'], cs, auts, tw_o, 'SIMORIG'))

        if forced_witness is None and info['cat'] in ('forced_single', 'forced_split') and info['failing_spokes']:
            forced_witness = (m, cs, auts, info['failing_spokes'][0])

    write_rules(os.path.join(RULE_DIR, 'rules_sim_alt_passing.txt'), 60, parts_sim_alt)
    write_rules(os.path.join(RULE_DIR, 'rules_sim_uniform_passing_240.txt'), 240, parts_sim_u240)
    print(f'Wrote simultaneous tests: sim_alt switched {n_switched_alt}/174 ledgers; sim_uniform switched {n_switched_u}/169 ledgers')

    if forced_witness is not None:
        m, cs, auts, (fail_sp, fail_dg, st_f, vw_f, td0_f, ff_f) = forced_witness
        parts_fw = list(rsst) + list(st)
        for m2 in meta:
            cs2 = to_tuple_slots(m2['canon_slots'])
            auts2 = [(0, 0)]
            if m2['is_sym']:
                r_ax2 = [r for r in range(m2['hub']) if tuple(refl_0(cs2)[r:] + refl_0(cs2)[:r]) == cs2][0]
                auts2.append((1, r_ax2))
            tw2 = single_target_weights(m2, fail_sp) if m2['id'] == m['id'] else {int(k): v for k, v in m2['orig_weights'].items()}
            parts_fw.extend(make_parts_for_ledger(m2['id'], cs2, auts2, tw2, 'FW'))
        fw_path = os.path.join(RULE_DIR, f'rules_witness_forced_L{m["id"]}_s{fail_sp}.txt')
        write_rules(fw_path, 60, parts_fw)
        print(f'Wrote forced-failure witness: {fw_path} (expected {st_f}, first_fail={ff_f})')


if __name__ == '__main__':
    main()
