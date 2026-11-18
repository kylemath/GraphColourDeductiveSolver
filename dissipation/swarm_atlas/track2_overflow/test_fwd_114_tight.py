#!/usr/bin/env python3
"""Test 1 tight bounding hull per Round-1 violated (d, link) word (<=114 ledgers)."""
import collections as C
import json
import os
import sys

sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow')
from parts import parse
from behav import to3
from prepare_ledgers import (
    RULES_588, OUT_DIR, RULE_DIR, canon_picture, refl_0, make_parts_for_ledger, write_rules, npriv
)
from analyze_round2_forward import spoke_stats

R1_LEAVES = os.path.join(OUT_DIR, 'round1_rsst71_st40_violated.jsonl')


def main():
    _, P = parse(RULES_588)
    rsst = [p for p in P if p['pre'] == 'drule']
    st = [p for p in P if p['pre'].startswith('ST')]
    rsst_s3 = [to3(p['slots']) for p in rsst]
    rsst_240 = [dict(p, w=p['w'] * 4) for p in rsst]
    st_240 = [dict(p, w=p['w'] * 4) for p in st]

    leaves = [json.loads(l) for l in open(R1_LEAVES)]
    by_w = C.defaultdict(list)
    for lf in leaves:
        by_w[(lf['d'], lf['link'])].append(lf)

    canon_map = {}
    for (d, lstr), lfs in sorted(by_w.items()):
        lk = [int(c) for c in lstr]
        # Bounding box across all leaves of this word
        slots = []
        for j in range(d):
            vc_h = 100 + ((j - 1) % d)
            h_vals = set()
            for lf in lfs:
                vm = {vc: dgs for vc, dgs in lf['vars']}
                h_vals.update(vm.get(vc_h, [5, 6, 7, 8, 9]))
            h_lo, h_hi = min(h_vals), max(h_vals)

            k = npriv(lk[j])
            fns = []
            for fi in range(k):
                if lk[j] >= 9 and fi == 1:
                    fns.append((5, 9))
                else:
                    vc_f = 200 + 3 * j + fi
                    f_vals = set()
                    for lf in lfs:
                        vm = {vc: dgs for vc, dgs in lf['vars']}
                        f_vals.update(vm.get(vc_f, [5, 6, 7, 8, 9]))
                    fns.append((min(f_vals), max(f_vals)))
            if all(f == (5, 9) for f in fns):
                fns = ()
            else:
                fns = tuple(fns)
            slots.append((lk[j], lk[j], h_lo, h_hi, fns))
        slots = tuple(slots)
        cp = canon_picture(slots)
        canon_map[cp] = cp[1]

    print(f'114 words collapsed into {len(canon_map)} canonical tight-hull ledgers')

    parts_canon = list(rsst) + list(st)
    parts_b1 = list(rsst) + list(st)
    parts_b2 = list(rsst) + list(st)
    parts_u240 = list(rsst_240) + list(st_240)

    for idx, ((h, _), cs) in enumerate(sorted(canon_map.items())):
        auts = []
        for is_ref, T in [(0, cs), (1, tuple(refl_0(cs)))]:
            for r in range(h):
                if tuple(T[r:] + T[:r]) == cs:
                    auts.append((is_ref, r))
        rot_r = [r for ir, r in auts if ir == 0 and r > 0]
        assert not rot_r, (idx, cs, auts)
        refl_r = [r for ir, r in auts if ir == 1]
        rm = {i: (-(refl_r[0] + i)) % h for i in range(h)} if refl_r else None

        elig = [spoke_stats(cs, i, rsst, rsst_s3, compute_slack=True) for i in range(h) if cs[i][0] >= 7]
        pool78 = [e for e in elig if e['deg'] in (7, 8)] or elig

        def add_choice(dst, chosen_e, pref):
            sp = chosen_e['spoke']
            tw = {sp: 3, rm[sp]: 3} if (rm and rm[sp] != sp) else {sp: 6}
            ps = make_parts_for_ledger(idx, cs, auts, tw, pref)
            assert sum(p['w'] * sum(1 for r in range(h) if tuple(cs[r:] + cs[:r]) == p['slots']) for p in ps) == 6
            dst.extend(ps)

        add_choice(parts_canon, min(pool78, key=lambda e: (e['spoke'],)), 'T114C')
        add_choice(parts_b1, min(pool78, key=lambda e: (e['n5_first'], e['n5_vis'], e['deg'], e['spoke'])), 'T114B1')
        add_choice(parts_b2, min(pool78, key=lambda e: (e['exp_rsst'], e['n5_first'], e['deg'], e['spoke'])), 'T114B2')

        tw_u = {e['spoke']: 24 // len(elig) for e in elig}
        pu = make_parts_for_ledger(idx, cs, auts, tw_u, 'T114U')
        assert sum(p['w'] * sum(1 for r in range(h) if tuple(cs[r:] + cs[:r]) == p['slots']) for p in pu) == 24
        parts_u240.extend(pu)

    write_rules(os.path.join(RULE_DIR, 'rules_fwd_114_tight_canon_min_78.txt'), 60, parts_canon)
    write_rules(os.path.join(RULE_DIR, 'rules_fwd_114_tight_b1_78.txt'), 60, parts_b1)
    write_rules(os.path.join(RULE_DIR, 'rules_fwd_114_tight_b2_slack_78.txt'), 60, parts_b2)
    write_rules(os.path.join(RULE_DIR, 'rules_fwd_114_tight_uniform_240.txt'), 240, parts_u240)
    print('Wrote tight-hull 114 rules:', len(parts_canon), len(parts_b1), len(parts_b2), len(parts_u240))


if __name__ == '__main__':
    main()
