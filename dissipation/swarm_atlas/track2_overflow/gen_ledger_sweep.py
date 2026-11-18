#!/usr/bin/env python3
"""Generate single-ledger target-flexibility sweep cases for fast_ledger_sweep."""
import collections as C
import json
import os
import sys

sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow')
from parts import parse
from prepare_ledgers import (
    RULES_588, OUT_DIR, canon_picture, refl_0, make_parts_for_ledger, format_part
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


def write_case(f, label, mult, drop_idx, add_parts):
    f.write(f'CASE {label} {mult} {len(drop_idx)}')
    for x in drop_idx:
        f.write(f' {x}')
    f.write(f' {len(add_parts)}\n')
    for p in add_parts:
        f.write(format_part(p['tag'], p['hub'], p['w'], p['slots']) + '\n')


def main():
    sc, P = parse(RULES_588)
    assert sc == 60 and len(P) == 604
    meta = json.load(open(os.path.join(OUT_DIR, 'ledger_meta.json')))
    assert len(meta) == 174

    # Map canon_picture -> ledger id
    key_to_id = {}
    for m in meta:
        cs = to_tuple_slots(m['canon_slots'])
        key_to_id[(m['hub'], cs)] = m['id']

    ledger_indices = C.defaultdict(list)
    for idx, p in enumerate(P):
        if p['pre'] == 'SP_':
            lid = key_to_id[canon_picture(p['slots'])]
            ledger_indices[lid].append(idx)

    assert len(ledger_indices) == 174
    assert sum(len(v) for v in ledger_indices.values()) == 493

    cases = []

    # Sanity check: replacing all 493 SP_ by clean ledger-merged orig_weights
    all_sp_idx = [i for i, p in enumerate(P) if p['pre'] == 'SP_']
    rebuilt_orig = []
    for m in meta:
        cs = to_tuple_slots(m['canon_slots'])
        auts = [(0, 0)]
        if m['is_sym']:
            r_ax = [r for r in range(m['hub']) if tuple(refl_0(cs)[r:] + refl_0(cs)[:r]) == cs][0]
            auts.append((1, r_ax))
        ow = {int(k): v for k, v in m['orig_weights'].items()}
        rebuilt_orig.extend(make_parts_for_ledger(m['id'], cs, auts, ow, 'SPOR'))
    cases.append(('sanity_rebuilt_orig', 1, all_sp_idx, rebuilt_orig))

    for m in meta:
        lid = m['id']
        cs = to_tuple_slots(m['canon_slots'])
        auts = [(0, 0)]
        if m['is_sym']:
            r_ax = [r for r in range(m['hub']) if tuple(refl_0(cs)[r:] + refl_0(cs)[:r]) == cs][0]
            auts.append((1, r_ax))
        drop_idx = ledger_indices[lid]
        assert len(drop_idx) == m['n_orig_parts']

        # 1. Drop ledger completely (essentiality check)
        cases.append((f'L{lid:03d}_drop', 1, drop_idx, []))

        # 2. Every eligible >=7 spoke individually
        for e in m['elig']:
            sp = e['spoke']
            add_p = make_parts_for_ledger(lid, cs, auts, single_target_weights(m, sp), f'S{lid}')
            cases.append((f'L{lid:03d}_s{sp}', 1, drop_idx, add_p))

        # 3. Uniform split across all eligible >=7 spokes (SCALE 240 -> mult=4)
        k = len(m['elig'])
        if k >= 2:
            W240 = m['W_total'] * 4
            assert W240 % k == 0
            tw = {e['spoke']: W240 // k for e in m['elig']}
            add_u = make_parts_for_ledger(lid, cs, auts, tw, f'U{lid}')
            cases.append((f'L{lid:03d}_uniform', 4, drop_idx, add_u))

    out_path = os.path.join(OUT_DIR, 'sweep_cases.txt')
    with open(out_path, 'w') as f:
        f.write(f'CASES {len(cases)}\n')
        for label, mult, drop_idx, add_p in cases:
            write_case(f, label, mult, drop_idx, add_p)

    # Also save ledger_indices for downstream combination tests
    with open(os.path.join(OUT_DIR, 'ledger_indices.json'), 'w') as f:
        json.dump({str(k): v for k, v in sorted(ledger_indices.items())}, f)

    print(f'Wrote {len(cases)} sweep cases to {out_path}')


if __name__ == '__main__':
    main()
