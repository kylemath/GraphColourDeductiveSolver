#!/usr/bin/env python3
"""Test deterministic constraint-first + receiver-signature load-balanced FORWARD rules (no LP)."""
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


def receiver_sig(cs, i):
    h = len(cs)
    p = cs[(i - 1) % h][0]
    n = cs[(i + 1) % h][0]
    a, b = min(p, n), max(p, n)
    # Also include hat/fan n5_vis? Just (a, d_i, b) + local n5_first captures 1-ring receiver neighborhood!
    return (cs[i][0], a, b)


def assign_balanced(items, rsst, rsst_s3, use_slack_cost=False):
    """Assign each canonical item (id, cs, auts, rm) deterministically, most-constrained first."""
    enriched = []
    for idx, cs, auts, rm in items:
        h = len(cs)
        elig = [spoke_stats(cs, i, rsst, rsst_s3, compute_slack=use_slack_cost) for i in range(h) if cs[i][0] >= 7]
        pool78 = [e for e in elig if e['deg'] in (7, 8)] or elig
        # deduplicate by reflection orbit if symmetric
        seen_o = set()
        orbs = []
        for e in pool78:
            sp = e['spoke']
            if sp in seen_o:
                continue
            if rm and rm[sp] != sp:
                seen_o.add(sp)
                seen_o.add(rm[sp])
            else:
                seen_o.add(sp)
            orbs.append(e)
        enriched.append((len(orbs), idx, cs, auts, rm, orbs))

    # Process most constrained (fewest distinct choices) first
    enriched.sort(key=lambda t: (t[0], t[1]))
    load = C.Counter()
    chosen_map = {}
    for _, idx, cs, auts, rm, orbs in enriched:
        if use_slack_cost:
            best = min(orbs, key=lambda e: (load[receiver_sig(cs, e['spoke'])], round(e['exp_rsst'], 2), e['n5_first'], e['deg'], e['spoke']))
        else:
            # Prefer fewer adjacent 5s and avoid heavy receiver triples; slightly prefer 7 over 8 and on-axis if sym
            best = min(orbs, key=lambda e: (load[receiver_sig(cs, e['spoke'])], e['n5_first'], e['n5_vis'], e['deg'], e['spoke']))
        sp = best['spoke']
        load[receiver_sig(cs, sp)] += 1
        if rm and rm[sp] != sp:
            # symmetric pair splits 3+3 across mirror twin
            load[receiver_sig(cs, rm[sp])] += 1
        chosen_map[idx] = sp
    return chosen_map


def main():
    _, P = parse(RULES_588)
    rsst = [p for p in P if p['pre'] == 'drule']
    st = [p for p in P if p['pre'].startswith('ST')]
    rsst_s3 = [to3(p['slots']) for p in rsst]

    # 1. Load 114 tight hulls
    leaves = [json.loads(l) for l in open(R1_LEAVES)]
    by_w = C.defaultdict(list)
    for lf in leaves:
        by_w[(lf['d'], lf['link'])].append(lf)

    canon_map = {}
    for (d, lstr), lfs in sorted(by_w.items()):
        lk = [int(c) for c in lstr]
        slots = []
        for j in range(d):
            vc_h = 100 + ((j - 1) % d)
            h_vals = set()
            for lf in lfs:
                vm = {vc: dgs for vc, dgs in lf['vars']}
                h_vals.update(vm.get(vc_h, [5, 6, 7, 8, 9]))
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
            fns = () if all(f == (5, 9) for f in fns) else tuple(fns)
            slots.append((lk[j], lk[j], min(h_vals), max(h_vals), fns))
        slots = tuple(slots)
        cp = canon_picture(slots)
        canon_map[cp] = cp[1]

    items_114 = []
    for idx, ((h, _), cs) in enumerate(sorted(canon_map.items())):
        auts = []
        for is_ref, T in [(0, cs), (1, tuple(refl_0(cs)))]:
            for r in range(h):
                if tuple(T[r:] + T[:r]) == cs:
                    auts.append((is_ref, r))
        refl_r = [r for ir, r in auts if ir == 1]
        rm = {i: (-(refl_r[0] + i)) % h for i in range(h)} if refl_r else None
        items_114.append((idx, cs, auts, rm))

    ch_114 = assign_balanced(items_114, rsst, rsst_s3, use_slack_cost=False)
    parts_114_bal = list(rsst) + list(st)
    for idx, cs, auts, rm in items_114:
        sp = ch_114[idx]
        tw = {sp: 3, rm[sp]: 3} if (rm and rm[sp] != sp) else {sp: 6}
        parts_114_bal.extend(make_parts_for_ledger(idx, cs, auts, tw, 'T114BAL'))
    write_rules(os.path.join(RULE_DIR, 'rules_fwd_114_tight_bal.txt'), 60, parts_114_bal)

    # 2. Same greedy receiver-balanced rule on the 174 LP ledgers
    meta = json.load(open(os.path.join(OUT_DIR, 'ledger_meta.json')))
    items_174 = []
    for m in meta:
        cs = tuple((s[0], s[1], s[2], s[3], tuple(tuple(f) for f in s[4])) for s in m['canon_slots'])
        auts = [(0, 0)]
        if m['is_sym']:
            r_ax = [r for r in range(m['hub']) if tuple(refl_0(cs)[r:] + refl_0(cs)[:r]) == cs][0]
            auts.append((1, r_ax))
        rm = {int(k): v for k, v in m['refl_map'].items()} if m['refl_map'] else None
        items_174.append((m['id'], cs, auts, rm))

    ch_174 = assign_balanced(items_174, rsst, rsst_s3, use_slack_cost=False)
    parts_174_bal = list(rsst) + list(st)
    for m, (idx, cs, auts, rm) in zip(meta, items_174):
        sp = ch_174[idx]
        W = m['W_total']
        tw = {sp: W // 2, rm[sp]: W // 2} if (rm and rm[sp] != sp) else {sp: W}
        parts_174_bal.extend(make_parts_for_ledger(idx, cs, auts, tw, 'SPBAL'))
    write_rules(os.path.join(RULE_DIR, 'rules_policy_bal.txt'), 60, parts_174_bal)
    print('Wrote balanced rules:', len(parts_114_bal), len(parts_174_bal))


if __name__ == '__main__':
    main()
