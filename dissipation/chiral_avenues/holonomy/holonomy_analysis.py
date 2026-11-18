#!/usr/bin/env python3
"""
Avenue 1: Discrete Differential Geometry / Turning-Angle Holonomy
=================================================================
Reproducible analysis and fast_compress rule experiments testing whether discrete
geodesic turning curvature (kappa = d_right - d_left) and integrated turning number
sum(kappa) along 5->6->7->7 paths separate LL convex pockets (covered by reducible
configurations) from LR zero-holonomy inflection corridors (the 2,477 gap leaves,
the W16 5/6/7 obstructions, and the surviving SP_/ST_ rules across the Benders
Pareto frontier).
"""

import collections as C
import json
import math
import os
import pickle
import re
import subprocess
import sys

sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code/fable')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow')

from parts import parse
from behav import W2B
from prepare_ledgers import (
    canon_picture,
    check_mirror_closed,
    make_parts_for_ledger,
    mirror_slots,
    refl_0,
    rotate_to_target,
    write_rules,
)

# Paths
BASE_DIR = '/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/holonomy'
RULE_DIR = os.path.join(BASE_DIR, 'rules')
os.makedirs(RULE_DIR, exist_ok=True)

POOL_CONFIGS_JSON = '/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json'
POOL_INPUT_TXT = '/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt'
FAST_COMPRESS = '/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/bin/fast_compress'

ACTIVE_588_TXT = '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt'
GAP_588_JSONL = '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/gap_588_rsst71.jsonl'
STAGE1_EXT_JSONL = '/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/stage1_ext_profile.jsonl'
SYNTH_RULES_588 = '/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt'
PARETO_DIR = '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/pareto_points'
W16_WORLD_PKL = '/Users/fulkanjou/GraphColour/dissipation/w16/data/world_567_7_std.pkl'
LEDGER_META_JSON = '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/ledger_meta.json'


def mid_deg(rng):
    return 0.5 * (rng[0] + rng[1])


def get_transverse_kappas(slots):
    """
    Compute transverse degree-gradient curvatures kappa_deg = d_right - d_left
    across the target directed spoke e = (hub -> s_2):
      - kappa_sp  = deg(s_1) - deg(s_3)         [1-ring flanking spokes]
      - kappa_hat = deg(s_2.hat) - deg(s_3.hat) [2-ring flanking hats]
      - kappa_fan = deg(s_2.fans[0]) - deg(s_2.fans[-1]) [target fan gradient]
    Under mirror_slots(slots), (kappa_sp, kappa_hat, kappa_fan) -> (-kappa_sp, -kappa_hat, -kappa_fan).
    """
    s1, s2, s3 = slots[1], slots[2], slots[3]
    k_sp = mid_deg(s1[0:2]) - mid_deg(s3[0:2])
    k_hat = mid_deg(s2[2:4]) - mid_deg(s3[2:4])
    fans = s2[4]
    k_fan = (mid_deg(fans[0]) - mid_deg(fans[-1])) if len(fans) >= 2 else 0.0
    return k_sp, k_hat, k_fan


def classify_turn_pair(k1, k2):
    if k1 * k2 > 0:
        return 'LL_RR_cis_pocket'
    elif k1 * k2 < 0:
        return 'LR_RL_trans_corridor'
    else:
        return 'Zero_straight'


def analyze_pool_configs():
    """
    Section 1: Quantify combinatorial turning curvature kappa_turn = 2*step - deg
    along interior 4-vertex paths v0(5) -> v1(6) -> v2(7) -> v3(7) in pool_configs.json.
    """
    with open(POOL_CONFIGS_JSON) as f:
        pool = json.load(f)['configs']
    with open(ACTIVE_588_TXT) as f:
        active_588 = {int(line.strip()) for line in f if line.strip()}
    rsst_45 = set(range(633)) - active_588

    groups = {
        'RSST_633': [c for c in pool if c['id'] < 633],
        'Active_588': [c for c in pool if c['id'] in active_588],
        'RSST_45_dropped': [c for c in pool if c['id'] in rsst_45],
        'External_3462': [c for c in pool if c['id'] >= 633],
    }

    out = {}
    for gname, cfgs in groups.items():
        all_paths = C.Counter()
        geod_paths = C.Counter()
        geod_by_sum = C.Counter()
        all_deg_geod = C.Counter()
        int_deg_geod = C.Counter()

        for cfg in cfgs:
            m_int = cfg['m']
            deg = cfg['deg']
            rot = [[(t, idx) for t, idx in nbrs] for nbrs in cfg['rot']]

            for v1 in range(m_int):
                d1 = deg[v1]
                adj1 = rot[v1]
                for i2, (t2, v2) in enumerate(adj1):
                    if t2 != 'I':
                        continue
                    d2 = deg[v2]
                    adj2 = rot[v2]
                    j1 = adj2.index(('I', v1))
                    for i0, (t0, v0) in enumerate(adj1):
                        if i0 == i2:
                            continue
                        s1 = (i2 - i0) % d1
                        k1 = 2 * s1 - d1
                        for j3, (t3, v3) in enumerate(adj2):
                            if j3 == j1 or (t3 == t0 and v3 == v0):
                                continue
                            s2 = (j3 - j1) % d2
                            k2 = 2 * s2 - d2
                            cls = classify_turn_pair(k1, k2)
                            is_geod = (1 < s1 < d1 - 1) and (1 < s2 < d2 - 1)
                            if is_geod:
                                all_deg_geod[cls] += 1
                                if t0 == 'I' and t3 == 'I':
                                    int_deg_geod[cls] += 1

                            if (
                                t0 == 'I'
                                and t3 == 'I'
                                and deg[v0] == 5
                                and d1 == 6
                                and d2 == 7
                                and deg[v3] == 7
                            ):
                                all_paths[cls] += 1
                                if is_geod:
                                    geod_paths[cls] += 1
                                    geod_by_sum[f'{cls}_absSum_{abs(k1 + k2)}'] += 1

        tot_geod = sum(geod_paths.values())
        tot_all = sum(all_paths.values())
        tot_any = sum(all_deg_geod.values())
        tot_int = sum(int_deg_geod.values())
        ll_g = geod_paths['LL_RR_cis_pocket']
        lr_g = geod_paths['LR_RL_trans_corridor']
        z_g = geod_paths['Zero_straight']
        out[gname] = {
            'n_configs': len(cfgs),
            'geodesic_5677': {
                'total': tot_geod,
                'LL_RR_cis_pocket': ll_g,
                'LR_RL_trans_corridor': lr_g,
                'Zero_straight': z_g,
                'LL_RR_pct': round(100.0 * ll_g / tot_geod, 2) if tot_geod else 0.0,
                'LR_RL_pct': round(100.0 * lr_g / tot_geod, 2) if tot_geod else 0.0,
                'Zero_pct': round(100.0 * z_g / tot_geod, 2) if tot_geod else 0.0,
                'LL_to_LR_ratio': round(ll_g / lr_g, 3) if lr_g else None,
                'by_abs_sum': dict(geod_by_sum),
            },
            'all_5677': {
                'total': tot_all,
                'LL_RR_cis_pocket': all_paths['LL_RR_cis_pocket'],
                'LR_RL_trans_corridor': all_paths['LR_RL_trans_corridor'],
                'Zero_straight': all_paths['Zero_straight'],
            },
            'interior_all_degrees_geodesic_4paths': {
                'total': tot_int,
                'LL_RR_cis_pocket': int_deg_geod['LL_RR_cis_pocket'],
                'LR_RL_trans_corridor': int_deg_geod['LR_RL_trans_corridor'],
                'Zero_straight': int_deg_geod['Zero_straight'],
                'LL_to_LR_ratio': round(
                    int_deg_geod['LL_RR_cis_pocket'] / int_deg_geod['LR_RL_trans_corridor'], 3
                ),
            },
            'null_control_I_plus_R_geodesic_4paths': {
                'total': tot_any,
                'LL_RR_cis_pocket': all_deg_geod['LL_RR_cis_pocket'],
                'LR_RL_trans_corridor': all_deg_geod['LR_RL_trans_corridor'],
                'Zero_straight': all_deg_geod['Zero_straight'],
                'LL_to_LR_ratio': round(
                    all_deg_geod['LL_RR_cis_pocket'] / all_deg_geod['LR_RL_trans_corridor'], 3
                ),
            },
        }
    return out


def analyze_w16_obstructions():
    """
    Section 2: Analyze turning-angle and transverse degree holonomy on the W16
    5/6/7-world obstruction receivers in world_567_7_std.pkl.
    """
    with open(W16_WORLD_PKL, 'rb') as f:
        world = pickle.load(f)

    # Top core obstruction receiver hubs from w16/REPORT.md & xcheck_teamC_v2.txt
    core_receivers = [
        ('r6b', (5, 5, 5, 6, 6, 6, 7), (7, 5, 7, 6, 6, 7, 7)),
        ('r4b', (5, 5, 5, 6, 6, 7, 7), (7, 5, 7, 6, 7, 5, 7)),
        ('r5', (5, 5, 5, 6, 6, 7, 7), (6, 7, 6, 7, 6, 5, 7)),
        ('r3b', (5, 5, 5, 6, 7, 6, 7), (7, 5, 7, 7, 5, 7, 6)),
        ('r7a', (5, 7, 5, 7, 6, 7, 7), (5, 5, 5, 6, 6, 5, 7)),
        ('r7b', (5, 5, 6, 7, 5, 7, 7), (7, 6, 7, 5, 7, 7, 6)),
        ('r6d', (5, 5, 6, 6, 7, 6, 7), (7, 5, 7, 7, 5, 7, 7)),
    ]

    receiver_details = []
    explicit_paths = []
    for name, w, s in core_receivers:
        W = W2B(7, w)
        hat_vs = [W.succ(i + 1, 1 + ((i - 1) % 7)) for i in range(7)]
        vdeg = {0: 7}
        for i in range(7):
            vdeg[i + 1] = w[i]
            vdeg[hat_vs[i]] = s[i]
        adj = {0: list(W.rot_u)}
        for i in range(7):
            adj[i + 1] = list(W.rot_w[i])

        paths_here = []
        for i in range(7):
            v1 = i + 1
            if vdeg[v1] != 6:
                continue
            for v0 in adj[v1]:
                if v0 == 0 or vdeg.get(v0) != 5:
                    continue
                s1 = (adj[v1].index(0) - adj[v1].index(v0)) % 6
                k1 = 2 * s1 - 6
                # transverse degree difference across e1 = (v0 -> v1) and e2 = (v1 -> 0)
                idx0_at_1 = adj[v1].index(v0)
                idxC_at_1 = adj[v1].index(0)
                e2_right = adj[v1][(idxC_at_1 + 1) % 6]
                e2_left = adj[v1][(idxC_at_1 - 1) % 6]
                k_deg_e2 = (
                    (vdeg[e2_right] - vdeg[e2_left])
                    if (e2_right in vdeg and e2_left in vdeg)
                    else None
                )
                for j in range(7):
                    v3 = j + 1
                    if v3 == v1 or vdeg[v3] != 7:
                        continue
                    s2 = (j - i) % 7
                    if s2 in (1, 6):
                        continue  # skip shared-triangle step at center
                    k2 = 2 * s2 - 7
                    e3_right = adj[0][(j + 1) % 7]
                    e3_left = adj[0][(j - 1) % 7]
                    k_deg_e3 = vdeg[e3_right] - vdeg[e3_left]

                    # Also check e1 = (v0 -> v1) if v0 in 1..7
                    k_deg_e1 = None
                    if 1 <= v0 <= 7:
                        idx1_at_0 = adj[v0].index(v1)
                        r1 = adj[v0][(idx1_at_0 + 1) % 5]
                        l1 = adj[v0][(idx1_at_0 - 1) % 5]
                        if r1 in vdeg and l1 in vdeg:
                            k_deg_e1 = vdeg[r1] - vdeg[l1]

                    v0_lbl = f'w[{v0-1}](5)' if 1 <= v0 <= 7 else f'hat[{hat_vs.index(v0)}](5)'
                    pinfo = {
                        'receiver': name,
                        'is_1ring_v0': (1 <= v0 <= 7),
                        'path': f'{v0_lbl}->w[{i}](6)->center(7)->w[{j}](7)',
                        'k1_turn': k1,
                        'k2_turn': k2,
                        'turn_sum': k1 + k2,
                        'class': classify_turn_pair(k1, k2),
                        'k_deg_e1': k_deg_e1,
                        'k_deg_e2': k_deg_e2,
                        'k_deg_e3': k_deg_e3,
                        'sum_k_deg': (
                            (k_deg_e1 + k_deg_e2 + k_deg_e3)
                            if all(x is not None for x in (k_deg_e1, k_deg_e2, k_deg_e3))
                            else None
                        ),
                    }
                    paths_here.append(pinfo)
                    explicit_paths.append(pinfo)
        receiver_details.append({'name': name, 'w': w, 's': s, 'explicit_5677_paths': paths_here})

    paths_1ring = [p for p in explicit_paths if p['is_1ring_v0']]
    return {
        'n_core_receivers': len(core_receivers),
        'n_1ring_geodesic_5677_paths': len(paths_1ring),
        'n_1ring_LR_RL_trans': sum(1 for p in paths_1ring if p['class'] == 'LR_RL_trans_corridor'),
        'n_1ring_LL_RR_cis': sum(1 for p in paths_1ring if p['class'] == 'LL_RR_cis_pocket'),
        'n_all_explicit_geodesic_5677_paths': len(explicit_paths),
        'n_all_LR_RL_trans': sum(1 for p in explicit_paths if p['class'] == 'LR_RL_trans_corridor'),
        'n_all_LL_RR_cis': sum(1 for p in explicit_paths if p['class'] == 'LL_RR_cis_pocket'),
        'n_all_Zero_straight': sum(1 for p in explicit_paths if p['class'] == 'Zero_straight'),
        'paths_1ring': paths_1ring,
        'explicit_paths': explicit_paths,
        'receiver_details': receiver_details,
    }


def analyze_leaves_and_control():
    """
    Section 3: Analyze 2-ball 5->6->7->7 paths in the 2,477 gap leaves (gap_588_rsst71.jsonl)
    and compare against a strict negative control: the 19,585 active_588-covered leaves
    within the exact same 120 (d, link) words in stage1_ext_profile.jsonl.
    """
    with open(ACTIVE_588_TXT) as f:
        active_588 = {int(line.strip()) for line in f if line.strip()}

    def eval_leaf_paths(rec, W_cache):
        d = rec['d']
        link = tuple(int(c) for c in rec['link'])
        if (d, link) not in W_cache:
            W_cache[(d, link)] = W2B(d, link)
        W = W_cache[(d, link)]
        vdeg_pinned = {0: [d]}
        for i in range(d):
            vdeg_pinned[i + 1] = [link[i]]
        for k_id, deg_list in rec['vars']:
            vdeg_pinned[int(k_id)] = deg_list
        adj = {0: list(W.rot_u)}
        for i in range(d):
            adj[i + 1] = list(W.rot_w[i])

        all_c = C.Counter()
        geod_c = C.Counter()
        exact_pin_c = C.Counter()
        for v1 in range(d + 1):
            if 6 not in vdeg_pinned.get(v1, []):
                continue
            for v2 in adj[v1]:
                if v2 not in adj or 7 not in vdeg_pinned.get(v2, []):
                    continue
                for v0 in adj[v1]:
                    if v0 == v2 or 5 not in vdeg_pinned.get(v0, [5]):
                        continue
                    s1 = (adj[v1].index(v2) - adj[v1].index(v0)) % 6
                    k1 = 2 * s1 - 6
                    for v3 in adj[v2]:
                        if v3 in (v1, v0) or 7 not in vdeg_pinned.get(v3, [7]):
                            continue
                        s2 = (adj[v2].index(v3) - adj[v2].index(v1)) % 7
                        k2 = 2 * s2 - 7
                        cls = classify_turn_pair(k1, k2)
                        all_c[cls] += 1
                        if (1 < s1 < 5) and (1 < s2 < 6):
                            geod_c[cls] += 1
                        if (
                            vdeg_pinned.get(v0) == [5]
                            and vdeg_pinned.get(v1) == [6]
                            and vdeg_pinned.get(v2) == [7]
                            and vdeg_pinned.get(v3) == [7]
                        ):
                            exact_pin_c[cls] += 1
        return all_c, geod_c, exact_pin_c

    W_cache = {}
    gap_all = C.Counter()
    gap_geod = C.Counter()
    gap_exact = C.Counter()
    gap_words = set()
    n_gap = 0
    with open(GAP_588_JSONL) as f:
        for line in f:
            rec = json.loads(line)
            n_gap += 1
            gap_words.add((rec['d'], rec['link']))
            ac, gc, ec = eval_leaf_paths(rec, W_cache)
            gap_all.update(ac)
            gap_geod.update(gc)
            gap_exact.update(ec)

    cov_same_all = C.Counter()
    cov_same_geod = C.Counter()
    cov_same_exact = C.Counter()
    n_cov_same = 0
    with open(STAGE1_EXT_JSONL) as f:
        for line in f:
            rec = json.loads(line)
            if (rec['d'], rec['link']) not in gap_words:
                continue
            # Covered by active_588 iff any id in kS or kU is in active_588
            is_cov_588 = any(cid in active_588 for cid in rec.get('kS', [])) or any(
                cid in active_588 for cid in rec.get('kU', [])
            )
            if is_cov_588:
                n_cov_same += 1
                ac, gc, ec = eval_leaf_paths(rec, W_cache)
                cov_same_all.update(ac)
                cov_same_geod.update(gc)
                cov_same_exact.update(ec)

    def summarize(cnt):
        tot = sum(cnt.values())
        ll = cnt['LL_RR_cis_pocket']
        lr = cnt['LR_RL_trans_corridor']
        z = cnt['Zero_straight']
        return {
            'total': tot,
            'LL_RR_cis_pocket': ll,
            'LR_RL_trans_corridor': lr,
            'Zero_straight': z,
            'LL_RR_pct': round(100.0 * ll / tot, 2) if tot else 0.0,
            'LR_RL_pct': round(100.0 * lr / tot, 2) if tot else 0.0,
            'Zero_pct': round(100.0 * z / tot, 2) if tot else 0.0,
            'LR_over_LL_plus_LR_pct': round(100.0 * lr / (ll + lr), 2) if (ll + lr) else 0.0,
        }

    return {
        'gap_2477_leaves': {
            'n_leaves': n_gap,
            'n_distinct_words': len(gap_words),
            'all_5677': summarize(gap_all),
            'geodesic_5677': summarize(gap_geod),
            'exact_pinned_5677': summarize(gap_exact),
        },
        'same_word_covered_control_leaves': {
            'n_leaves': n_cov_same,
            'all_5677': summarize(cov_same_all),
            'geodesic_5677': summarize(cov_same_geod),
            'exact_pinned_5677': summarize(cov_same_exact),
        },
    }


def analyze_st_tunnels_and_pareto():
    """
    Section 4: Quantify transverse curvature and redirect holonomy on the 40 ST_
    tunnel parts and 493 SP_ parts in synth_rules_588.txt, and across the Benders
    Pareto frontier (rsst_k0..rsst_k35).
    """
    sc, P = parse(SYNTH_RULES_588)
    rsst = [p for p in P if p['pre'] == 'drule']
    st = [p for p in P if p['pre'].startswith('ST')]
    sp = [p for p in P if p['pre'] == 'SP_']

    def family_summary(parts_list):
        n = len(parts_list)
        n_sp = sum(1 for p in parts_list if get_transverse_kappas(p['slots'])[0] != 0)
        n_hat = sum(1 for p in parts_list if get_transverse_kappas(p['slots'])[1] != 0)
        n_fan = sum(1 for p in parts_list if get_transverse_kappas(p['slots'])[2] != 0)
        n_pin_fan = sum(
            1
            for p in parts_list
            if len(p['slots'][2][4]) >= 2
            and any(f != (5, 9) for f in (p['slots'][2][4][0], p['slots'][2][4][-1]))
        )
        return {
            'n_parts': n,
            'k_sp_nonzero': n_sp,
            'k_sp_nonzero_pct': round(100.0 * n_sp / n, 2),
            'k_hat_nonzero': n_hat,
            'k_hat_nonzero_pct': round(100.0 * n_hat / n, 2),
            'k_fan_nonzero': n_fan,
            'k_fan_nonzero_pct': round(100.0 * n_fan / n, 2),
            'n_pinned_fan_endpoints': n_pin_fan,
            'k_fan_nonzero_of_pinned_pct': round(100.0 * n_fan / n_pin_fan, 2) if n_pin_fan else 0.0,
        }

    # ST tunnel pair analysis: match each unmirrored STm_ part to its rotated STp_ partner
    st_neg_primary = [p for p in st if p['w'] < 0 and not p['tag'].endswith('m')]
    st_pos_all = [p for p in st if p['w'] > 0]

    st_tunnels = []
    for p_neg in st_neg_primary:
        h = p_neg['hub']
        s_neg = p_neg['slots']
        p_pos_match = None
        rot_r = None
        for p_pos in st_pos_all:
            if p_pos['hub'] != h:
                continue
            s_pos = p_pos['slots']
            for r in range(h):
                if tuple(s_neg[r:] + s_neg[:r]) == tuple(s_pos):
                    p_pos_match = p_pos
                    rot_r = r
                    break
            if p_pos_match:
                break
        assert p_pos_match is not None, p_neg['tag']
        step = rot_r % h
        k_turn = 2 * step - h
        k_sp_old, k_hat_old, k_fan_old = get_transverse_kappas(p_neg['slots'])
        k_sp_new, k_hat_new, k_fan_new = get_transverse_kappas(p_pos_match['slots'])
        st_tunnels.append({
            'neg_tag': p_neg['tag'],
            'pos_tag': p_pos_match['tag'],
            'hub': h,
            'weight': abs(p_neg['w']),
            'redirect_step': step,
            'k_turn': k_turn,
            'old_target_kappas': [k_sp_old, k_hat_old, k_fan_old],
            'new_target_kappas': [k_sp_new, k_hat_new, k_fan_new],
            'k_turn_times_k_fan_old': k_turn * k_fan_old,
            'is_opposite_sign_inflection': (k_turn * k_fan_old < 0) if k_fan_old != 0 else None,
            'net_holonomy_sum': k_turn + k_hat_old + k_fan_old,
        })

    # Pareto frontier k=0..35
    pareto_progression = []
    for k in [0, 5, 10, 15, 20, 25, 30, 35]:
        rfile = os.path.join(PARETO_DIR, f'rsst_k{k}_rules.txt')
        _, pk = parse(rfile)
        spk = [p for p in pk if p['pre'] == 'SP_']
        stk = [p for p in pk if p['pre'].startswith('ST')]
        n_zero = sum(1 for p in spk if sum(get_transverse_kappas(p['slots'])) == 0)
        pareto_progression.append({
            'k': k,
            'n_ST': len(stk),
            'n_SP': len(spk),
            'n_SP_zero_trans_holonomy': n_zero,
            'n_SP_nonzero_trans_holonomy': len(spk) - n_zero,
            'zero_trans_holonomy_pct': round(100.0 * n_zero / len(spk), 2) if spk else 0.0,
        })

    # Exact hypergeometric p-value for k=0 -> k=5 survival of 41/41 zero-transverse-holonomy SP parts
    _, pk0 = parse(os.path.join(PARETO_DIR, 'rsst_k0_rules.txt'))
    _, pk5 = parse(os.path.join(PARETO_DIR, 'rsst_k5_rules.txt'))
    spk0 = [p for p in pk0 if p['pre'] == 'SP_']
    spk5 = [p for p in pk5 if p['pre'] == 'SP_']

    N_parts = len(spk0)
    K_parts = sum(1 for p in spk0 if sum(get_transverse_kappas(p['slots'])) == 0)
    n_parts = len(spk5)
    k_surv_parts = sum(1 for p in spk5 if sum(get_transverse_kappas(p['slots'])) == 0)
    p_hyper_parts = math.comb(N_parts - K_parts, n_parts - k_surv_parts) / math.comb(
        N_parts, n_parts
    )

    # Dynamic mirror-pair unit counts using canonical slot representative under mirror_slots
    def unit_key(p):
        s = tuple(p['slots'])
        ms = mirror_slots(s)
        return (min(s, ms), p['w'])

    units_k0 = {unit_key(p): (sum(get_transverse_kappas(p['slots'])) == 0) for p in spk0}
    units_k5 = {unit_key(p): (sum(get_transverse_kappas(p['slots'])) == 0) for p in spk5}
    N_u = len(units_k0)
    K_u = sum(1 for is_z in units_k0.values() if is_z)
    n_u = len(units_k5)
    k_surv_u = sum(1 for is_z in units_k5.values() if is_z)
    p_hyper_units = math.comb(N_u - K_u, n_u - k_surv_u) / math.comb(N_u, n_u)

    return {
        'family_summaries_588': {
            'drule_71': family_summary(rsst),
            'ST_40': family_summary(st),
            'SP_493': family_summary(sp),
        },
        'st_tunnels': st_tunnels,
        'pareto_progression': pareto_progression,
        'pareto_k0_to_k5_hypergeometric': {
            'k0_total_SP_parts': N_parts,
            'k0_zero_holonomy_SP_parts': K_parts,
            'k5_surviving_SP_parts': n_parts,
            'k5_surviving_zero_holonomy_SP_parts': k_surv_parts,
            'eliminated_nonzero_holonomy_SP_parts': (N_parts - K_parts) - (n_parts - k_surv_parts),
            'eliminated_zero_holonomy_SP_parts': K_parts - k_surv_parts,
            'k0_total_SP_mirror_units': N_u,
            'k0_zero_holonomy_SP_mirror_units': K_u,
            'k5_surviving_SP_mirror_units': n_u,
            'k5_surviving_zero_holonomy_SP_mirror_units': k_surv_u,
            'p_value_parts': p_hyper_parts,
            'p_value_mirror_units': p_hyper_units,
        },
    }


def run_fast_compress(rule_path, active_path=ACTIVE_588_TXT, mode='degs', degs='5,6,7,8,9,10,11'):
    cmd = [
        FAST_COMPRESS,
        '--pool',
        POOL_INPUT_TXT,
        '--active',
        active_path,
        '--rules',
        rule_path,
        '--mode',
        mode,
        '--degs',
        degs,
        '--threads',
        '4',
    ]
    res = subprocess.run(cmd, capture_output=True, text=True)
    viol_by_d = {}
    tail_d0 = None
    for line in res.stdout.splitlines():
        m = re.search(r'd=\s*(\d+).*?violated=\s*(\d+)', line)
        if m:
            viol_by_d[int(m.group(1))] = int(m.group(2))
        m_tail = re.search(r'tail_d0=(\d+)', line)
        if m_tail:
            tail_d0 = int(m_tail.group(1))
    return {
        'rc': res.returncode,
        'total_violated': sum(viol_by_d.values()),
        'violated_by_d': viol_by_d,
        'tail_d0': tail_d0,
    }


def run_rule_experiments():
    """
    Section 5: Test holonomy-indexed ST_/SP_ rules and negative controls on fast_compress.
    """
    sc, P = parse(SYNTH_RULES_588)
    rsst = [p for p in P if p['pre'] == 'drule']
    st = [p for p in P if p['pre'].startswith('ST')]
    sp = [p for p in P if p['pre'] == 'SP_']

    results = {}

    # Exp 1: Baseline synth_rules_588.txt (sep mode, d=5..17)
    results['baseline_synth_588_sep'] = run_fast_compress(
        SYNTH_RULES_588, ACTIVE_588_TXT, mode='sep', degs='5,6,7,8,9,10,11,12,13,14,15,16,17'
    )

    # Exp 2: Holonomy-Corridor Slot Coarsening (Relaxation) on ST_ + SP_
    # Keep ONLY slots in the holonomy corridor around target spoke 2:
    #   - 1-ring spoke degrees (slots[k][0:2] for all k)
    #   - flanking hats slots[2][2:4] and slots[3][2:4]
    #   - target fan endpoints slots[2][4][0] and slots[2][4][-1]
    # Test relaxing off-corridor interior fan slots (middle fan vertices slots[k][4][1:-1])
    # vs Negative Control: relaxing the holonomy-defining target fan endpoints slots[2][4][0,-1]
    # or flanking hats slots[2,3][2:4].
    def relax_interior_fans(parts_list):
        out = []
        n_relaxed = 0
        for p in parts_list:
            if p['pre'] == 'drule':
                out.append(p)
                continue
            new_slots = []
            for k, (s_lo, s_hi, h_lo, h_hi, fans) in enumerate(p['slots']):
                if len(fans) >= 3:
                    # Keep endpoints fans[0] and fans[-1] (which define kappa_fan = d_right - d_left),
                    # relax middle fan vertices fans[1:-1] to (5,9)
                    new_fans = [fans[0]] + [(5, 9)] * (len(fans) - 2) + [fans[-1]]
                    for f in fans[1:-1]:
                        if f != (5, 9):
                            n_relaxed += 1
                else:
                    new_fans = list(fans)
                new_slots.append((s_lo, s_hi, h_lo, h_hi, tuple(new_fans)))
            out.append(dict(p, slots=tuple(new_slots)))
        return out, n_relaxed

    def relax_holonomy_fan_endpoints_nc(parts_list):
        """Negative control: relax the holonomy-defining fan endpoints fans[0] and fans[-1] on target slot 2."""
        out = []
        n_relaxed = 0
        for p in parts_list:
            if p['pre'] == 'drule':
                out.append(p)
                continue
            new_slots = []
            for k, (s_lo, s_hi, h_lo, h_hi, fans) in enumerate(p['slots']):
                if k == 2 and len(fans) >= 2:
                    new_fans = [(5, 9)] + list(fans[1:-1]) + [(5, 9)]
                    if fans[0] != (5, 9):
                        n_relaxed += 1
                    if fans[-1] != (5, 9):
                        n_relaxed += 1
                else:
                    new_fans = list(fans)
                new_slots.append((s_lo, s_hi, h_lo, h_hi, tuple(new_fans)))
            out.append(dict(p, slots=tuple(new_slots)))
        return out, n_relaxed

    def relax_holonomy_hats_nc(parts_list):
        """Negative control: relax the flanking hats slots[2][2:4] and slots[3][2:4] (which define kappa_hat)."""
        out = []
        n_relaxed = 0
        for p in parts_list:
            if p['pre'] == 'drule':
                out.append(p)
                continue
            new_slots = []
            for k, (s_lo, s_hi, h_lo, h_hi, fans) in enumerate(p['slots']):
                if k in (2, 3):
                    if (h_lo, h_hi) != (5, 9):
                        n_relaxed += 1
                    new_slots.append((s_lo, s_hi, 5, 9, fans))
                else:
                    new_slots.append((s_lo, s_hi, h_lo, h_hi, fans))
            out.append(dict(p, slots=tuple(new_slots)))
        return out, n_relaxed

    # Exp 2: Holonomy-Preserving Slot Relaxation on ST_ Tunnel Pairs vs Negative Controls
    def strip_st_all_fans(parts_list):
        """Strip all 128 fan pins on ST_ tunnel rules while preserving 1-ring spokes and 2-ring hats."""
        out = []
        n_relaxed = 0
        for p in parts_list:
            if not p['pre'].startswith('ST'):
                out.append(p)
                continue
            new_slots = []
            for s_lo, s_hi, h_lo, h_hi, fans in p['slots']:
                for f in fans:
                    if f != (5, 9):
                        n_relaxed += 1
                new_slots.append((s_lo, s_hi, h_lo, h_hi, ((5, 9),) * len(fans)))
            out.append(dict(p, slots=tuple(new_slots)))
        return out, n_relaxed

    def strip_st_hats_nc(parts_list):
        """Negative control: strip 2-ring hat pins (which carry kappa_hat) on ST_ tunnel rules."""
        out = []
        n_relaxed = 0
        for p in parts_list:
            if not p['pre'].startswith('ST'):
                out.append(p)
                continue
            new_slots = []
            for s_lo, s_hi, h_lo, h_hi, fans in p['slots']:
                if (h_lo, h_hi) != (5, 9):
                    n_relaxed += 1
                new_slots.append((s_lo, s_hi, 5, 9, fans))
            out.append(dict(p, slots=tuple(new_slots)))
        return out, n_relaxed

    p_st_nofans, n_rel_st_fans = strip_st_all_fans(P)
    f_st_nofans = os.path.join(RULE_DIR, 'rules_st_strip_all_fans.txt')
    write_rules(f_st_nofans, 60, p_st_nofans)
    results['st_strip_all_128_fans_sep'] = {
        'n_pins_relaxed': n_rel_st_fans,
        **run_fast_compress(
            f_st_nofans, ACTIVE_588_TXT, mode='sep', degs='5,6,7,8,9,10,11,12,13,14,15,16,17'
        ),
    }

    p_st_nohats, n_rel_st_hats = strip_st_hats_nc(P)
    f_st_nohats = os.path.join(RULE_DIR, 'rules_nc_st_strip_hats.txt')
    write_rules(f_st_nohats, 60, p_st_nohats)
    results['nc_st_strip_hats'] = {
        'n_pins_relaxed': n_rel_st_hats,
        **run_fast_compress(f_st_nohats, ACTIVE_588_TXT, mode='degs', degs='5,6,7,8,9,10,11'),
    }

    p_keep_hol, n_rel_int = relax_interior_fans(P)
    f_keep_hol = os.path.join(RULE_DIR, 'rules_keep_holonomy_endpoints_relax_midfans.txt')
    write_rules(f_keep_hol, 60, p_keep_hol)
    results['nc_sp_relax_midfans_sender_broadening'] = {
        'n_pins_relaxed': n_rel_int,
        **run_fast_compress(f_keep_hol, ACTIVE_588_TXT, mode='degs', degs='5,6,7,8,9,10,11'),
    }

    p_nc_fan, n_rel_fan = relax_holonomy_fan_endpoints_nc(P)
    f_nc_fan = os.path.join(RULE_DIR, 'rules_nc_relax_holonomy_fan_endpoints.txt')
    write_rules(f_nc_fan, 60, p_nc_fan)
    results['nc_relax_holonomy_fan_endpoints'] = {
        'n_pins_relaxed': n_rel_fan,
        **run_fast_compress(f_nc_fan, ACTIVE_588_TXT, mode='degs', degs='5,6,7,8,9,10,11'),
    }

    p_nc_hat, n_rel_hat = relax_holonomy_hats_nc(P)
    f_nc_hat = os.path.join(RULE_DIR, 'rules_nc_relax_holonomy_flanking_hats.txt')
    write_rules(f_nc_hat, 60, p_nc_hat)
    results['nc_relax_holonomy_flanking_hats'] = {
        'n_pins_relaxed': n_rel_hat,
        **run_fast_compress(f_nc_hat, ACTIVE_588_TXT, mode='degs', degs='5,6,7,8,9,10,11'),
    }

    # Exp 3: Ablation of Zero-Transverse-Holonomy SP parts & ST zero-holonomy tunnels
    sp_nonzero_588 = [p for p in sp if sum(get_transverse_kappas(p['slots'])) != 0]
    f_drop_zero_sp = os.path.join(RULE_DIR, 'rules_drop_43_zerohol_sp.txt')
    write_rules(f_drop_zero_sp, 60, rsst + st + sp_nonzero_588)
    results['ablate_zero_holonomy_sp_on_active588'] = {
        'n_dropped_parts': len(sp) - len(sp_nonzero_588),
        **run_fast_compress(f_drop_zero_sp, ACTIVE_588_TXT, mode='degs', degs='5,6,7,8,9,10,11'),
    }

    # Ablate just SP_9690 and SPm_9690 (the 2 non-trivial cancellation parts: +2 - 3 + 1 = 0)
    sp_no_9690 = [p for p in sp if '9690' not in p['tag']]
    f_drop_9690 = os.path.join(RULE_DIR, 'rules_drop_sp9690.txt')
    write_rules(f_drop_9690, 60, rsst + st + sp_no_9690)
    results['ablate_sp9690_nontrivial_cancellation'] = {
        'n_dropped_parts': len(sp) - len(sp_no_9690),
        **run_fast_compress(f_drop_9690, ACTIVE_588_TXT, mode='degs', degs='5,6,7,8,9,10,11'),
    }

    # Ablate the 41 zero-transverse-holonomy SP parts on rsst_k5_rules.txt / rsst_k5_active.txt
    Rules_k5 = os.path.join(PARETO_DIR, 'rsst_k5_rules.txt')
    Active_k5 = os.path.join(PARETO_DIR, 'rsst_k5_active.txt')
    _, P_k5 = parse(Rules_k5)
    p_k5_no_zerohol = [
        p for p in P_k5 if not (p['pre'] == 'SP_' and sum(get_transverse_kappas(p['slots'])) == 0)
    ]
    f_k5_drop_zero_sp = os.path.join(RULE_DIR, 'rsst_k5_drop_41_zerohol_sp.txt')
    write_rules(f_k5_drop_zero_sp, 60, p_k5_no_zerohol)
    results['ablate_zero_holonomy_sp_on_rsst_k5'] = {
        'n_dropped_parts': len(P_k5) - len(p_k5_no_zerohol),
        **run_fast_compress(f_k5_drop_zero_sp, Active_k5, mode='degs', degs='5,6,7,8,9,10,11'),
    }

    # Ablate the exact zero-net-holonomy ST tunnel pairs (net_holonomy_sum == 0.0: STm_9301/9302, STm_11505/11506 = 8 parts)
    st_neg_primary = [p for p in st if p['w'] < 0 and not p['tag'].endswith('m')]
    st_pos_all = [p for p in st if p['w'] > 0]
    zero_st_ids = set()
    nonzero_st_ids = []
    for p_neg in st_neg_primary:
        h = p_neg['hub']
        s_neg = p_neg['slots']
        p_pos_match = None
        rot_r = None
        for p_pos in st_pos_all:
            if p_pos['hub'] != h:
                continue
            s_pos = p_pos['slots']
            for r in range(h):
                if tuple(s_neg[r:] + s_neg[:r]) == tuple(s_pos):
                    p_pos_match = p_pos
                    rot_r = r
                    break
            if p_pos_match:
                break
        step = rot_r % h
        k_turn = 2 * step - h
        _, k_hat_old, k_fan_old = get_transverse_kappas(p_neg['slots'])
        neg_id = p_neg['tag'].split('_')[1].rstrip('m')
        pos_id = p_pos_match['tag'].split('_')[1].rstrip('m')
        if k_turn + k_hat_old + k_fan_old == 0:
            zero_st_ids.update([neg_id, pos_id])
        else:
            nonzero_st_ids.append((neg_id, pos_id))

    st_keep_nonzero = [p for p in st if p['tag'].split('_')[1].rstrip('m') not in zero_st_ids]
    f_drop_zero_st = os.path.join(RULE_DIR, 'rules_drop_8_zerohol_st.txt')
    write_rules(f_drop_zero_st, 60, rsst + st_keep_nonzero + sp)
    results['ablate_zero_holonomy_st_tunnels'] = {
        'n_dropped_parts': len(st) - len(st_keep_nonzero),
        'dropped_ids': sorted(zero_st_ids),
        **run_fast_compress(f_drop_zero_st, ACTIVE_588_TXT, mode='degs', degs='5,6,7,8,9,10,11'),
    }

    # Equal-size control: drop first 2 non-zero-holonomy ST tunnel pairs (STm_6639/6640, STm_6661/6662 = 8 parts)
    ctrl_nonzero_ids = {x for pair in nonzero_st_ids[:2] for x in pair}
    st_keep_ctrl = [p for p in st if p['tag'].split('_')[1].rstrip('m') not in ctrl_nonzero_ids]
    f_drop_nonzero_st = os.path.join(RULE_DIR, 'rules_nc_drop_8_nonzerohol_st.txt')
    write_rules(f_drop_nonzero_st, 60, rsst + st_keep_ctrl + sp)
    results['nc_ablate_equal_size_nonzero_st_tunnels'] = {
        'n_dropped_parts': len(st) - len(st_keep_ctrl),
        'dropped_ids': sorted(ctrl_nonzero_ids),
        **run_fast_compress(
            f_drop_nonzero_st, ACTIVE_588_TXT, mode='degs', degs='5,6,7,8,9,10,11'
        ),
    }

    # Exp 4: Holonomy-Indexed Target Selection across the 174 SP Hub Ledgers
    with open(LEDGER_META_JSON) as f:
        ledger_meta = json.load(f)

    # Policy H1: Prefer candidate spokes in {7,8} with fewest adjacent 5s, breaking ties by
    # maximum transverse curvature cancellation / minimum |k_sp + k_hat + k_fan| (zero-holonomy target preference)
    # Policy H2 (Clean Isolated Negative Control): Hold (int(deg>=9), n5_first, n5_vis) fixed and reverse
    # ONLY the holonomy tie-breaker (prefer no sign cancellation and maximum |k_sp + k_hat + k_fan|)
    parts_h1 = list(rsst) + list(st)
    parts_h2_nc = list(rsst) + list(st)
    agree_h1 = 0
    agree_b1_78 = 0
    agree_h2_nc = 0
    changed_h1_vs_b1 = 0
    changed_h2_vs_b1 = 0
    n_multi = 0

    for m in ledger_meta:
        canon_slots = [
            (s[0], s[1], s[2], s[3], tuple(tuple(f) for f in s[4])) for s in m['canon_slots']
        ]
        canon_slots = tuple(canon_slots)
        h = m['hub']
        refl_map = {int(k): v for k, v in m['refl_map'].items()} if m['refl_map'] else None
        orig_w = {int(k): v for k, v in m['orig_weights'].items()}
        auts_m = [(0, 0)]
        if m['is_sym']:
            r_ax = [
                r
                for r in range(h)
                if tuple(refl_0(canon_slots)[r:] + refl_0(canon_slots)[:r]) == canon_slots
            ][0]
            auts_m.append((1, r_ax))

        elig = m['elig']
        if len(elig) >= 2:
            n_multi += 1

        def score_h1(e):
            i = e['spoke']
            rot_s = rotate_to_target(canon_slots, i)
            ksp, khat, kfan = get_trans_kappas_local(rot_s)
            sign_cancel = int((ksp * khat < 0) or (khat * kfan < 0) or (ksp * kfan < 0))
            return (
                int(e['deg'] >= 9),
                e['n5_first'],
                e['n5_vis'],
                -sign_cancel,
                abs(ksp + khat + kfan),
                -e['deg'],
                i,
            )

        def score_h2_nc(e):
            i = e['spoke']
            rot_s = rotate_to_target(canon_slots, i)
            ksp, khat, kfan = get_trans_kappas_local(rot_s)
            sign_cancel = int((ksp * khat < 0) or (khat * kfan < 0) or (ksp * kfan < 0))
            # Clean isolated negative control: keep (int(deg>=9), n5_first, n5_vis) fixed
            # and reverse ONLY the holonomy tie-breaking terms!
            return (
                int(e['deg'] >= 9),
                e['n5_first'],
                e['n5_vis'],
                sign_cancel,
                -abs(ksp + khat + kfan),
                -e['deg'],
                i,
            )

        def score_b1_78(e):
            return (
                int(e['deg'] >= 9),
                e['n5_first'],
                e['n5_vis'],
                -e['deg'],
                e['spoke'],
            )

        def get_trans_kappas_local(slots):
            return get_transverse_kappas(slots)

        def single_tw(chosen_i):
            W = m['W_total']
            if refl_map is not None and refl_map[chosen_i] != chosen_i:
                return {chosen_i: W // 2, refl_map[chosen_i]: W // 2}
            return {chosen_i: W}

        e_h1 = min(elig, key=score_h1)
        e_b1_78 = min(elig, key=score_b1_78)
        e_h2_nc = min(elig, key=score_h2_nc)

        if len(elig) >= 2:
            if e_h1['spoke'] in orig_w:
                agree_h1 += 1
            if e_b1_78['spoke'] in orig_w:
                agree_b1_78 += 1
            if e_h2_nc['spoke'] in orig_w:
                agree_h2_nc += 1
            if e_h1['spoke'] != e_b1_78['spoke']:
                changed_h1_vs_b1 += 1
            if e_h2_nc['spoke'] != e_b1_78['spoke']:
                changed_h2_vs_b1 += 1

        parts_h1.extend(
            make_parts_for_ledger(m['id'], canon_slots, auts_m, single_tw(e_h1['spoke']), prefix='SPH1')
        )
        parts_h2_nc.extend(
            make_parts_for_ledger(
                m['id'], canon_slots, auts_m, single_tw(e_h2_nc['spoke']), prefix='SPH2NC'
            )
        )

    f_h1 = os.path.join(RULE_DIR, 'rules_policy_h1_holonomy_target.txt')
    f_h2_nc = os.path.join(RULE_DIR, 'rules_nc_policy_h2_antiholonomy.txt')
    write_rules(f_h1, 60, parts_h1)
    write_rules(f_h2_nc, 60, parts_h2_nc)

    results['ledger_target_policy_h1'] = {
        'multi_candidate_ledgers': n_multi,
        'agree_with_lp_h1': agree_h1,
        'agree_with_lp_b1_78': agree_b1_78,
        'changed_ledgers_vs_b1_78': changed_h1_vs_b1,
        **run_fast_compress(f_h1, ACTIVE_588_TXT, mode='degs', degs='5,6,7,8,9,10,11'),
    }
    results['ledger_target_policy_h2_nc'] = {
        'multi_candidate_ledgers': n_multi,
        'agree_with_lp_h2_nc': agree_h2_nc,
        'agree_with_lp_b1_78': agree_b1_78,
        'changed_ledgers_vs_b1_78': changed_h2_vs_b1,
        **run_fast_compress(f_h2_nc, ACTIVE_588_TXT, mode='degs', degs='5,6,7,8,9,10,11'),
    }

    return results


def main():
    print('1. Analyzing pool_configs.json...')
    res_pool = analyze_pool_configs()
    print('   RSST_633 geodesic 5->6->7->7:', res_pool['RSST_633']['geodesic_5677'])

    print('2. Analyzing W16 5/6/7-world obstruction receivers...')
    res_w16 = analyze_w16_obstructions()
    print(
        f"   W16 1-ring 5->6->7->7 paths: {res_w16['n_1ring_LR_RL_trans']}/{res_w16['n_1ring_geodesic_5677_paths']} LR/RL"
    )

    print('3. Analyzing 2,477 gap leaves vs 19,598 same-word covered leaves...')
    res_leaves = analyze_leaves_and_control()
    print('   Gap 2477 geodesic:', res_leaves['gap_2477_leaves']['geodesic_5677'])
    print('   Covered control geodesic:', res_leaves['same_word_covered_control_leaves']['geodesic_5677'])

    print('4. Analyzing ST_ tunnels, SP_ rules, and Pareto frontier...')
    res_rules = analyze_st_tunnels_and_pareto()
    print('   Pareto k0->k5:', res_rules['pareto_k0_to_k5_hypergeometric'])

    print('5. Running fast_compress experiments and negative controls...')
    res_fc = run_rule_experiments()
    for k, v in res_fc.items():
        print(f'   {k}: rc={v["rc"]}, total_violated={v["total_violated"]}, by_d={v["violated_by_d"]}')

    full_results = {
        'section1_pool_configs': res_pool,
        'section2_w16_obstructions': res_w16,
        'section3_leaves_and_same_word_control': res_leaves,
        'section4_st_sp_and_pareto': res_rules,
        'section5_fast_compress_experiments': res_fc,
    }
    out_json = os.path.join(BASE_DIR, 'holonomy_results.json')
    with open(out_json, 'w') as f:
        json.dump(full_results, f, indent=2)
    print('Saved complete results to', out_json)


if __name__ == '__main__':
    main()
