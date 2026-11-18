#!/usr/bin/env python3
"""Parse the 604 rules, inspect the 174 SP ledgers, and emit deterministic rule sets."""
import collections as C
import itertools
import json
import os
import sys

sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code/fable')
from parts import parse
from mir import mirror
from behav import W2B, to3, npriv

RULES_588 = '/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt'
OUT_DIR = '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow'
RULE_DIR = os.path.join(OUT_DIR, 'rules')
os.makedirs(RULE_DIR, exist_ok=True)
FULL = (5, 9)


def mirror_slots(slots):
    """Exact mirror involution matching verify_compact_4ct.py (target=2)."""
    n = len(slots)
    return tuple(
        (
            slots[(4 - k) % n][0],
            slots[(4 - k) % n][1],
            slots[(5 - k) % n][2],
            slots[(5 - k) % n][3],
            tuple(reversed(slots[(4 - k) % n][4])),
        )
        for k in range(n)
    )


def refl_0(slots):
    """Reflection about spoke 0 (equivalent to mirror(..., 0, 1, 'with_spoke'))."""
    return mirror(dict(hub=len(slots), slots=slots), 0, 1, 'with_spoke')


def canon_picture(slots):
    h = len(slots)
    best = None
    for T in (tuple(slots), tuple(refl_0(slots))):
        for r in range(h):
            x = T[r:] + T[:r]
            if best is None or x < best:
                best = x
    return (h, best)


def rotate_to_target(canon_slots, tgt_idx):
    """Rotate canon_slots so tgt_idx lands at slot 2."""
    h = len(canon_slots)
    r = (tgt_idx - 2) % h
    return tuple(canon_slots[r:] + canon_slots[:r])


def check_mirror_closed(parts):
    cnt = C.Counter((tuple(p['slots']), p['w']) for p in parts)
    mcnt = C.Counter((mirror_slots(p['slots']), p['w']) for p in parts)
    return cnt == mcnt


def format_part(tag, hub, w, slots):
    toks = [tag, str(hub), str(w)]
    for sp_lo, sp_hi, h_lo, h_hi, fans in slots:
        toks.extend([str(sp_lo), str(sp_hi), str(h_lo), str(h_hi), str(len(fans))])
        for flo, fhi in fans:
            toks.extend([str(flo), str(fhi)])
    return ' '.join(toks)


def write_rules(path, scale_M, parts):
    assert check_mirror_closed(parts), f'Mirror closure failed for {path}'
    with open(path, 'w') as f:
        f.write(f'SCALE {scale_M}\n')
        f.write(f'PARTS {len(parts)}\n')
        for p in parts:
            f.write(format_part(p['tag'], p['hub'], p['w'], p['slots']) + '\n')


def fit_part_prob_box(W, h, subs, anchor, var_box):
    """Exact probability that part fits when variables in var_box are uniform on [lo, hi]
    and variables outside var_box (3rd ring) are uniform on [5, 9] (upper-open fits with prob 1)."""
    S = W.rot_u if h == 0 else W.rot_w[h - 1]
    n = len(subs)
    if len(S) != n:
        return 0.0
    conds = {}

    def test_v(v, rng):
        if rng == FULL:
            return True
        kind, val = W.deg_info(v)
        if kind == 'dec':
            return rng[0] <= val <= rng[1]
        if kind == 'open':
            return True
        lo, hi = conds.get(val, var_box.get(val, (5, 9)))
        lo, hi = max(lo, rng[0]), min(hi, rng[1])
        if lo > hi:
            return False
        conds[val] = (lo, hi)
        return True

    for j in range(n):
        sp, hat, fans = subs[j]
        x = S[(anchor + j) % n]
        xp = S[(anchor + j - 1) % n]
        xn = S[(anchor + j + 1) % n]
        if not test_v(x, sp):
            return 0.0
        if hat != FULL and not test_v(W.succ(x, xp), hat):
            return 0.0
        if any(f != FULL for f in fans):
            if x == 0 or (1 <= x <= W.d):
                hv = W.succ(x, xp)
                hn = W.succ(xn, x)
                rr = W.rot_u if x == 0 else W.rot_w[x - 1]
                t = (rr.index(hv) + 1) % len(rr)
                fan_vs = []
                while rr[t] != hn:
                    fan_vs.append(rr[t])
                    t = (t + 1) % len(rr)
                    if len(fan_vs) > len(rr):
                        return 0.0
                if len(fan_vs) != len(fans):
                    return 0.0
                for fv, fr in zip(fan_vs, fans):
                    if not test_v(fv, fr):
                        return 0.0
    p = 1.0
    for val, (lo, hi) in conds.items():
        blo, bhi = var_box.get(val, (5, 9))
        p *= (hi - lo + 1) / (bhi - blo + 1)
    return p


def spoke_expected_rsst_charge(canon_slots, i, rsst_parts, rsst_s3, _cache={}):
    """Expected RSST post-charge (at SCALE 60) of spoke i inside canon_slots's box."""
    h = len(canon_slots)
    d_i = canon_slots[i][0]
    if d_i >= 9:
        return -180.0
    s_prev = canon_slots[(i - 1) % h]
    s_cur = canon_slots[i]
    s_next = canon_slots[(i + 1) % h]
    var_ranges = (
        (h, h),
        (s_prev[0], s_prev[1]),
        (s_cur[2], s_cur[3]),
        *list(s_cur[4]),
        (s_next[2], s_next[3]),
        (s_next[0], s_next[1]),
    )
    assert len(var_ranges) == d_i
    if var_ranges in _cache:
        return _cache[var_ranges]

    # Exact expectation via Monte Carlo? No, exact analytic / fast enumeration:
    # Only variables actually tested by RSST parts with hub==d_i or hub in link matter!
    # In fact, for each RSST part p and anchor a, its exact probability of matching is
    # simply the product of P(v in [lo, hi]) over the vertices in var_ranges (and 5..9 outside),
    # because within one RSST part at d_i in {7, 8}, all tested vertices of W are distinct!
    # Wait: let's verify distinctness of tested vertices in W2B(d_i, link) for each (p, h, a)!
    # Better yet: draw exact if len(combos) <= 64, else fast direct vertex-independent exact expectation
    # after verifying 0 vertex collisions, OR even simpler: pre-filter by link degrees + W2B once per unique link!
    byhub = C.defaultdict(list)
    for k, p in enumerate(rsst_parts):
        byhub[p['hub']].append((p, rsst_s3[k]))

    # Fast exact computation: collapse any var_range position that isn't constrained?
    # Even simpler: check which positions of var_ranges affect any RSST part's fit!
    # With sp pre-filter, evaluating 3125 combos takes 0.05s if W2B isn't rebuilt for dead links.
    # Let's build one template W2B(d_i, (5,)*d_i) — wait, W2B's rot_w depends only on link[j] when L<=8,
    # and for link[j] in var_ranges[j], j=0,1,d_i-1 are ALWAYS exact singletons (h, s_prev, s_next)!
    # The ONLY varying positions are j in 2..d_i-2 (hats and fans of spoke i)!
    # Let's pre-filter rsst_parts by exact slots j=0,1,d_i-1 first!
    combos = list(itertools.product(*[range(lo, hi + 1) for lo, hi in var_ranges]))
    # Sample at most 256 deterministic grid/stride points if combos > 256? Wait: let's check how fast exact is with prefilter!
    # Actually: if combos > 512, we can compute exact via 512 quasi-random or exact independent product?
    # Let's test exact with W2B cached by link! Notice W2B(d_i, link) only depends on npriv(link[j]), which is (L-5) for L<=8 else 3!
    # Even better: for outgoing from spoke i, only link degrees matter; for incoming from j, only link[j] and its neighbors matter!
    total_c = 0.0
    for link in combos:
        W = W2B(d_i, link)
        c = 60 * (6 - d_i)
        for p, s3 in byhub[d_i]:
            sp = [s[0:2] for s in p['slots']]
            for a in range(d_i):
                if any(not (sp[m][0] <= link[(a + m) % d_i] <= sp[m][1]) for m in range(d_i)):
                    continue
                c -= p['w'] * fit_part_prob_box(W, 0, s3, a, {})
        dd = min(d_i, 9)
        for j in range(d_i):
            L = link[j]
            if L > 8:
                continue
            for p, s3 in byhub[L]:
                s = p['slots']
                if not (s[2][0] <= dd <= s[2][1]):
                    continue
                if not (s[3 % L][0] <= link[(j - 1) % d_i] <= s[3 % L][1]):
                    continue
                if not (s[1][0] <= link[(j + 1) % d_i] <= s[1][1]):
                    continue
                c += p['w'] * fit_part_prob_box(W, 1 + j, s3, L - 2, {})
        total_c += c
    val = total_c / len(combos)
    _cache[var_ranges] = val
    return val


def make_parts_for_ledger(L_idx, canon_slots, auts, target_weights, prefix='SP'):
    """Emit mirror-closed 41-position parts for a ledger given {canon_spoke_idx: weight_on_that_spoke}.
    Carefully respects reflection automorphisms so net outgoing weight matches target_weights!"""
    h = len(canon_slots)
    # Check if ledger has a reflection automorphism
    refl_map = None
    for is_ref, r in auts:
        if is_ref == 1:
            refl_map = {i: (-(r + i)) % h for i in range(h)}
    seen_slots = set()
    out = []
    # Deduplicate by slot box so mirror pairs don't double-count!
    for tgt_idx, w in sorted(target_weights.items()):
        if w == 0:
            continue
        rot_s = rotate_to_target(canon_slots, tgt_idx)
        m_s = mirror_slots(rot_s)
        if rot_s in seen_slots:
            continue
        if refl_map is not None and refl_map[tgt_idx] != tgt_idx:
            # Self-mirror picture with off-axis target: BOTH rot_s and m_s match the same hub!
            # target_weights[tgt_idx] and target_weights[refl_map[tgt_idx]] must be equal!
            assert target_weights.get(refl_map[tgt_idx], 0) == w, (L_idx, target_weights)
        p1 = {'tag': f'{prefix}_{L_idx}_s{tgt_idx}', 'hub': h, 'w': w, 'slots': rot_s}
        out.append(p1)
        seen_slots.add(rot_s)
        if m_s != rot_s:
            p2 = {'tag': f'{prefix}_{L_idx}_s{tgt_idx}m', 'hub': h, 'w': w, 'slots': m_s}
            out.append(p2)
            seen_slots.add(m_s)
    return out


def main():
    sc, P = parse(RULES_588)
    assert sc == 60 and len(P) == 604
    rsst = [p for p in P if p['pre'] == 'drule']
    st = [p for p in P if p['pre'].startswith('ST')]
    sp = [p for p in P if p['pre'] == 'SP_']
    assert len(rsst) == 71 and len(st) == 40 and len(sp) == 493

    rsst_s3 = [to3(p['slots']) for p in rsst]

    # Write Round 1 baselines
    write_rules(os.path.join(RULE_DIR, 'rules_rsst71.txt'), 60, rsst)
    write_rules(os.path.join(RULE_DIR, 'rules_rsst71_st40.txt'), 60, rsst + st)

    # Group SP into 174 ledgers
    g = C.defaultdict(list)
    for p in sp:
        g[canon_picture(p['slots'])].append(p)
    ledgers = list(g.items())
    assert len(ledgers) == 174

    ledger_meta = []
    # Also rebuild original SP rules grouped by ledger to verify exact equivalence
    orig_sp_rebuilt = []

    for L_idx, ((h, canon_slots), plist) in enumerate(ledgers):
        auts = []
        for is_ref, T in [(0, canon_slots), (1, tuple(refl_0(canon_slots)))]:
            for r in range(h):
                if tuple(T[r:] + T[:r]) == canon_slots:
                    auts.append((is_ref, r))
        # Verify no nontrivial rotational symmetry
        assert all(is_ref == 1 or r == 0 for is_ref, r in auts), (L_idx, auts)

        # Map each part in plist to canon_slots spoke index (and check duplicates!)
        # Under orientation (0, r), canon_slots[j] == p['slots'][(r+j)%h], so p['slots'][2] is at j = (2-r)%h.
        # Under orientation (1, r), canon_slots[j] == refl_0(p['slots'])[(r+j)%h] = p['slots'][(-(r+j))%h],
        # wait: refl_0 mirrors fans with spoke, so for a given chiral orientation (is_ref=0), which spoke gets weight?
        # Let's compute net weight received by each spoke j of canon_slots when the hub is oriented as canon_slots!
        sp_weights = C.Counter()
        for p in plist:
            S = tuple(p['slots'])
            # check all r where S[r:] + S[:r] == canon_slots (i.e., fits in the unreflected orientation!)
            for r in range(h):
                if tuple(S[r:] + S[:r]) == canon_slots:
                    j = (2 - r) % h
                    sp_weights[j] += p['w']
        W_total = sum(sp_weights.values())
        orig_sp_rebuilt.extend(plist)

        elig = [i for i in range(h) if canon_slots[i][0] >= 7]
        assert len(elig) >= 1
        elig_info = []
        for i in elig:
            d_i = canon_slots[i][0]
            n5_first = int(canon_slots[(i - 1) % h][0] == 5) + int(canon_slots[(i + 1) % h][0] == 5)
            # count exact (5,5) visible vertices around spoke i: 2 first-ring nbrs + 2 hats + fans
            n5_vis = n5_first
            if canon_slots[i][2:4] == (5, 5):
                n5_vis += 1
            if canon_slots[(i + 1) % h][2:4] == (5, 5):
                n5_vis += 1
            for f in canon_slots[i][4]:
                if f == (5, 5):
                    n5_vis += 1
            exp_rsst = spoke_expected_rsst_charge(canon_slots, i, rsst, rsst_s3)
            elig_info.append({
                'spoke': i,
                'deg': d_i,
                'n5_first': n5_first,
                'n5_vis': n5_vis,
                'exp_rsst': round(exp_rsst, 3),
            })

        # Reflection map if self-mirror
        refl_map = None
        for is_ref, r in auts:
            if is_ref == 1:
                refl_map = {i: (-(r + i)) % h for i in range(h)}

        ledger_meta.append({
            'id': L_idx,
            'hub': h,
            'n_orig_parts': len(plist),
            'orig_tags': [p['tag'] for p in plist],
            'orig_weights': dict(sorted(sp_weights.items())),
            'W_total': W_total,
            'is_sym': refl_map is not None,
            'refl_map': refl_map,
            'elig': elig_info,
            'canon_slots': canon_slots,
        })

    print(f'Parsed {len(ledger_meta)} SP ledgers. W_total dist:',
          C.Counter(m['W_total'] for m in ledger_meta))
    print('Original target spoke degs:',
          C.Counter(m['canon_slots'][i][0] for m in ledger_meta for i in m['orig_weights']))

    # Save ledger metadata JSON (without tuple keys issue)
    json_meta = []
    for m in ledger_meta:
        jm = dict(m)
        jm['orig_weights'] = {str(k): v for k, v in m['orig_weights'].items()}
        if m['refl_map']:
            jm['refl_map'] = {str(k): v for k, v in m['refl_map'].items()}
        json_meta.append(jm)
    with open(os.path.join(OUT_DIR, 'ledger_meta.json'), 'w') as f:
        json.dump(json_meta, f, indent=2)

    # Helper to construct a single-choice target dict for a ledger preserving W_total and mirror symmetry
    def single_target_weights(m, chosen_i):
        W = m['W_total']
        if m['refl_map'] is not None and m['refl_map'][chosen_i] != chosen_i:
            assert W % 2 == 0
            return {chosen_i: W // 2, m['refl_map'][chosen_i]: W // 2}
        return {chosen_i: W}

    # Policy (a): canonical dihedral-minimum eligible >=7 spoke
    parts_a = list(rsst) + list(st)
    parts_a_max = list(rsst) + list(st)
    parts_b1 = list(rsst) + list(st)
    parts_b2 = list(rsst) + list(st)

    # Policy (c) at SCALE 240 (x4)
    rsst_240 = [dict(p, w=p['w'] * 4) for p in rsst]
    st_240 = [dict(p, w=p['w'] * 4) for p in st]
    parts_c_240 = list(rsst_240) + list(st_240)

    # Negative controls:
    # NC1: drop all SP (already rules_rsst71_st40.txt)
    # NC2: mis-target every SP ledger to a degree 5 or 6 spoke (first <7 spoke)
    parts_nc_bad56 = list(rsst) + list(st)
    # NC3: drop 1 SP ledger (ledger 0)
    parts_nc_drop1 = list(rsst) + list(st)

    for m in ledger_meta:
        elig = m['elig']
        # (a) canonical dihedral-minimum eligible >=7 spoke
        i_a = min(e['spoke'] for e in elig)
        parts_a.extend(make_parts_for_ledger(m['id'], m['canon_slots'],
                       [(0, 0)] + ([(1, [r for r in range(m['hub']) if tuple(refl_0(m['canon_slots'])[r:] + refl_0(m['canon_slots'])[:r]) == m['canon_slots']][0])] if m['is_sym'] else []),
                       single_target_weights(m, i_a), prefix='SPA'))

        auts_m = [(0, 0)]
        if m['is_sym']:
            r_ax = [r for r in range(m['hub']) if tuple(refl_0(m['canon_slots'])[r:] + refl_0(m['canon_slots'])[:r]) == m['canon_slots']][0]
            auts_m.append((1, r_ax))

        # (a_max) canonical dihedral-maximum eligible >=7 spoke
        i_amax = max(e['spoke'] for e in elig)
        parts_a_max.extend(make_parts_for_ledger(m['id'], m['canon_slots'], auts_m,
                           single_target_weights(m, i_amax), prefix='SPAMAX'))

        # (b1) fewest adjacent 5s (n5_first, then n5_vis, then -deg, then spoke)
        e_b1 = min(elig, key=lambda e: (e['n5_first'], e['n5_vis'], -e['deg'], e['spoke']))
        parts_b1.extend(make_parts_for_ledger(m['id'], m['canon_slots'], auts_m,
                        single_target_weights(m, e_b1['spoke']), prefix='SPB1'))

        # (b2) most local slack (lowest expected RSST charge)
        e_b2 = min(elig, key=lambda e: (e['exp_rsst'], e['n5_first'], e['spoke']))
        parts_b2.extend(make_parts_for_ledger(m['id'], m['canon_slots'], auts_m,
                        single_target_weights(m, e_b2['spoke']), prefix='SPB2'))

        # (c) uniform split across all eligible >=7 spokes at SCALE 240
        k = len(elig)
        W240 = m['W_total'] * 4
        assert W240 % k == 0, (m['id'], W240, k)
        tw_c = {e['spoke']: W240 // k for e in elig}
        parts_c_240.extend(make_parts_for_ledger(m['id'], m['canon_slots'], auts_m, tw_c, prefix='SPC'))

        # NC2: mis-target to a <=6 spoke
        non_elig = [i for i in range(m['hub']) if m['canon_slots'][i][0] <= 6]
        assert len(non_elig) >= 1, m['id']
        parts_nc_bad56.extend(make_parts_for_ledger(m['id'], m['canon_slots'], auts_m,
                              single_target_weights(m, non_elig[0]), prefix='SPBAD'))

        # NC3: keep all except ledger 0
        if m['id'] != 0:
            parts_nc_drop1.extend(make_parts_for_ledger(m['id'], m['canon_slots'], auts_m,
                                  m['orig_weights'], prefix='SPORIG'))

    write_rules(os.path.join(RULE_DIR, 'rules_policy_a_canon_min.txt'), 60, parts_a)
    write_rules(os.path.join(RULE_DIR, 'rules_policy_canon_max.txt'), 60, parts_a_max)
    write_rules(os.path.join(RULE_DIR, 'rules_policy_b1_fewest5s.txt'), 60, parts_b1)
    write_rules(os.path.join(RULE_DIR, 'rules_policy_b2_most_slack.txt'), 60, parts_b2)
    write_rules(os.path.join(RULE_DIR, 'rules_policy_c_uniform_240.txt'), 240, parts_c_240)
    write_rules(os.path.join(RULE_DIR, 'rules_nc_bad56.txt'), 60, parts_nc_bad56)
    write_rules(os.path.join(RULE_DIR, 'rules_nc_drop_ledger0.txt'), 60, parts_nc_drop1)

    # Also test exact regeneration of original 604 rules at SCALE 240
    parts_orig_240 = list(rsst_240) + list(st_240)
    for m in ledger_meta:
        auts_m = [(0, 0)]
        if m['is_sym']:
            r_ax = [r for r in range(m['hub']) if tuple(refl_0(m['canon_slots'])[r:] + refl_0(m['canon_slots'])[:r]) == m['canon_slots']][0]
            auts_m.append((1, r_ax))
        tw240 = {k: v * 4 for k, v in m['orig_weights'].items()}
        parts_orig_240.extend(make_parts_for_ledger(m['id'], m['canon_slots'], auts_m, tw240, prefix='SPORIG'))
    write_rules(os.path.join(RULE_DIR, 'rules_orig_240.txt'), 240, parts_orig_240)

    print('All deterministic rule files written cleanly to', RULE_DIR)
    for fn in sorted(os.listdir(RULE_DIR)):
        p = os.path.join(RULE_DIR, fn)
        n = int(open(p).readlines()[1].split()[1])
        print(f'  {fn:34s} parts={n}')


if __name__ == '__main__':
    main()
