#!/usr/bin/env python3
"""Generate extra deterministic policies preferring {7,8} spokes over 9+."""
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
    sc, P = parse(RULES_588)
    assert sc == 60
    rsst = [p for p in P if p['pre'] == 'drule']
    st = [p for p in P if p['pre'].startswith('ST')]
    meta = json.load(open(os.path.join(OUT_DIR, 'ledger_meta.json')))

    parts_b1_deg7 = list(rsst) + list(st)
    parts_b1_78 = list(rsst) + list(st)
    parts_b2_78 = list(rsst) + list(st)

    stats = {'b1_deg7_9p': 0, 'b1_78_9p': 0, 'b2_78_9p': 0}

    for m in meta:
        cs = to_tuple_slots(m['canon_slots'])
        auts = [(0, 0)]
        if m['is_sym']:
            r_ax = [r for r in range(m['hub']) if tuple(refl_0(cs)[r:] + refl_0(cs)[:r]) == cs][0]
            auts.append((1, r_ax))
        elig = m['elig']
        pool78 = [e for e in elig if e['deg'] in (7, 8)] or elig

        e_b1_d7 = min(elig, key=lambda e: (e['n5_first'], e['n5_vis'], e['deg'], e['spoke']))
        if e_b1_d7['deg'] >= 9:
            stats['b1_deg7_9p'] += 1
        parts_b1_deg7.extend(make_parts_for_ledger(m['id'], cs, auts, single_target_weights(m, e_b1_d7['spoke']), 'SPB1D7'))

        e_b1_78 = min(pool78, key=lambda e: (e['n5_first'], e['n5_vis'], e['deg'], e['spoke']))
        if e_b1_78['deg'] >= 9:
            stats['b1_78_9p'] += 1
        parts_b1_78.extend(make_parts_for_ledger(m['id'], cs, auts, single_target_weights(m, e_b1_78['spoke']), 'SPB178'))

        e_b2_78 = min(pool78, key=lambda e: (e['exp_rsst'], e['n5_first'], e['deg'], e['spoke']))
        if e_b2_78['deg'] >= 9:
            stats['b2_78_9p'] += 1
        parts_b2_78.extend(make_parts_for_ledger(m['id'], cs, auts, single_target_weights(m, e_b2_78['spoke']), 'SPB278'))

    write_rules(os.path.join(RULE_DIR, 'rules_policy_b1_deg7_pref.txt'), 60, parts_b1_deg7)
    write_rules(os.path.join(RULE_DIR, 'rules_policy_b1_78.txt'), 60, parts_b1_78)
    write_rules(os.path.join(RULE_DIR, 'rules_policy_b2_slack_78.txt'), 60, parts_b2_78)
    print('Extra policies written:', stats,
          'lens:', len(parts_b1_deg7), len(parts_b1_78), len(parts_b2_78))


if __name__ == '__main__':
    main()
