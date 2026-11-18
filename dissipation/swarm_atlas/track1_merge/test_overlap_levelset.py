#!/usr/bin/env python3
"""Step 3(a): Exact overlapping level-set box covering ({F >= 3k}) via MDD counterexample-guided MILP & bridge-merging."""
import sys, os, time, random, collections as C
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code/fable')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge')

os.environ['RULES'] = '/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt'
import common, merge
import rules_io
import explore_levelset as el
import explore_levelset2 as el2

FULL = (5, 9)


def point_in_box(slots, pt_dict):
    """Check if concrete variable assignment dict {(j, 'sp'|'hat'|'fan', k): deg} is in slots."""
    for j, (sp, hat, fans) in enumerate(slots):
        v_sp = pt_dict[(j, 'sp', 0)]
        if not (sp[0] <= v_sp <= sp[1]):
            return False
        v_hat = pt_dict[(j, 'hat', 0)]
        if not (hat[0] <= v_hat <= hat[1]):
            return False
        if fans:
            for k, (lo, hi) in enumerate(fans):
                v_f = pt_dict[(j, 'fan', k)]
                if not (lo <= v_f <= hi):
                    return False
    return True


def _advance_stage(j, stage, spv, nj, nstage, assign, fill_fn):
    """Advance (j, stage) cleanly to target (nj, nstage) on a level-tagged MDD."""
    while (j, stage) < (nj, nstage):
        if stage == 0:
            v = fill_fn((j, 'sp', 0))
            assign[(j, 'sp', 0)] = v
            stage = 1
            spv = v
        elif stage == 1:
            v = fill_fn((j, 'hat', 0))
            assign[(j, 'hat', 0)] = v
            nf = spv - 5 if 6 <= spv <= 8 else 0
            if nf > 0:
                stage = 2
            else:
                j += 1; stage = 0; spv = 0
        else:
            k = stage - 2
            nf = spv - 5
            v = fill_fn((j, 'fan', k))
            assign[(j, 'fan', k)] = v
            if k + 1 < nf:
                stage += 1
            else:
                j += 1; stage = 0; spv = 0
    return j, stage, spv


def _finish_assign(assign, h, rng):
    fa = dict(assign)
    for jj in range(h):
        if (jj, 'sp', 0) not in fa:
            fa[(jj, 'sp', 0)] = rng.randint(5, 9)
        if (jj, 'hat', 0) not in fa:
            fa[(jj, 'hat', 0)] = rng.randint(5, 9)
        sd = fa[(jj, 'sp', 0)]
        if 6 <= sd <= 8:
            for kk in range(sd - 5):
                if (jj, 'fan', kk) not in fa:
                    fa[(jj, 'fan', kk)] = rng.randint(5, 9)
    return fa


def mdd_diff_witnesses(boxes_a, boxes_b, h, limit=40, seed=123):
    """Build level-tagged MDD of (A - B) and return up to `limit` diverse witness dicts where A(x) != B(x), or [] if exact equal."""
    combined = [(w, el.norm_slots_full(s)) for w, s in boxes_a] + [(-w, el.norm_slots_full(s)) for w, s in boxes_b]
    root, nodes = el.build_level_mdd(combined, h)
    if nodes[root][0] == 't':
        if nodes[root][1] == 0:
            return []

    rng = random.Random(seed)
    witnesses = []
    seen_pts = set()

    def dfs(u, j, stage, spv, assign, budget):
        if len(witnesses) >= limit or budget <= 0:
            return
        nd = nodes[u]
        if nd[0] == 't':
            if nd[1] != 0:
                for fill_mode in (0, 1):
                    fa = _finish_assign(assign, h, rng) if fill_mode == 0 else _finish_assign(assign, h, random.Random(rng.randint(0, 10**6)))
                    sig = tuple(sorted(fa.items()))
                    if sig not in seen_pts:
                        seen_pts.add(sig)
                        witnesses.append(fa)
            return
        _, nj, nstage, ch = nd
        saved = dict(assign)
        j, stage, spv = _advance_stage(j, stage, spv, nj, nstage, assign, lambda _: rng.randint(5, 9))
        # Deduplicate equivalent children, shuffle order
        order = list(range(5))
        rng.shuffle(order)
        by_child = C.defaultdict(list)
        for idx_v in order:
            by_child[ch[idx_v]].append(idx_v)
        children = list(by_child.items())
        sub_b = max(1, budget // max(1, len(children)))
        for c_node, idx_list in children:
            if nodes[c_node][0] == 't' and nodes[c_node][1] == 0:
                continue
            for idx_v in idx_list[:2]:
                v = 5 + idx_v
                if stage == 0:
                    assign[(j, 'sp', 0)] = v
                    dfs(c_node, j, 1, v, assign, sub_b)
                    del assign[(j, 'sp', 0)]
                elif stage == 1:
                    assign[(j, 'hat', 0)] = v
                    nf = spv - 5 if 6 <= spv <= 8 else 0
                    if nf:
                        dfs(c_node, j, 2, spv, assign, sub_b)
                    else:
                        dfs(c_node, j + 1, 0, 0, assign, sub_b)
                    del assign[(j, 'hat', 0)]
                else:
                    k = stage - 2
                    nf = spv - 5
                    assign[(j, 'fan', k)] = v
                    if k + 1 < nf:
                        dfs(c_node, j, stage + 1, spv, assign, sub_b)
                    else:
                        dfs(c_node, j + 1, 0, 0, assign, sub_b)
                    del assign[(j, 'fan', k)]
                if len(witnesses) >= limit:
                    break
            if len(witnesses) >= limit:
                break
        assign.clear()
        assign.update(saved)

    dfs(root, 0, 0, 0, {}, limit * 8)
    return witnesses


def sample_mdd_leaf_points(r_lvl, n_lvl, h, max_pts=400, seed=0):
    """Sample diverse representative concrete points from level-tagged MDD."""
    rng = random.Random(seed)
    pts = []
    seen = set()

    def walk(u, j, stage, spv, assign, budget):
        if len(pts) >= max_pts or budget <= 0:
            return
        nd = n_lvl[u]
        if nd[0] == 't':
            fa = _finish_assign(assign, h, rng)
            sig = tuple(sorted(fa.items()))
            if sig not in seen:
                seen.add(sig)
                pts.append(fa)
            return
        _, nj, nstage, ch = nd
        saved = dict(assign)
        j, stage, spv = _advance_stage(j, stage, spv, nj, nstage, assign, lambda _: rng.randint(5, 9))
        order = list(range(5))
        rng.shuffle(order)
        seen_ch = set()
        distinct = []
        for idx_v in order:
            c_node = ch[idx_v]
            if c_node not in seen_ch:
                seen_ch.add(c_node)
                distinct.append(idx_v)
        sub_b = max(1, budget // max(1, len(distinct)))
        for idx_v in distinct:
            v = 5 + idx_v
            c_node = ch[idx_v]
            if n_lvl[c_node][0] == 't' and n_lvl[c_node][1] == 0 and len(distinct) > 1:
                if rng.random() > 0.15:
                    continue
            if stage == 0:
                assign[(j, 'sp', 0)] = v
                walk(c_node, j, 1, v, assign, sub_b)
                del assign[(j, 'sp', 0)]
            elif stage == 1:
                assign[(j, 'hat', 0)] = v
                nf = spv - 5 if 6 <= spv <= 8 else 0
                if nf:
                    walk(c_node, j, 2, spv, assign, sub_b)
                else:
                    walk(c_node, j + 1, 0, 0, assign, sub_b)
                del assign[(j, 'hat', 0)]
            else:
                k = stage - 2
                nf = spv - 5
                assign[(j, 'fan', k)] = v
                if k + 1 < nf:
                    walk(c_node, j, stage + 1, spv, assign, sub_b)
                else:
                    walk(c_node, j + 1, 0, 0, assign, sub_b)
                del assign[(j, 'fan', k)]
        assign.clear()
        assign.update(saved)

    walk(r_lvl, 0, 0, 0, {}, max_pts * 6)
    return pts


def box_bbox(s1, s2):
    """Interval bounding box of two slots (clean_slots format -> norm_slots_full)."""
    n1 = el.norm_slots_full(s1)
    n2 = el.norm_slots_full(s2)
    out = []
    for (sp1, h1, f1), (sp2, h2, f2) in zip(n1, n2):
        sp = (min(sp1[0], sp2[0]), max(sp1[1], sp2[1]))
        ht = (min(h1[0], h2[0]), max(h1[1], h2[1]))
        if sp[0] == sp[1] and 6 <= sp[0] <= 8:
            fans = tuple((min(a[0], b[0]), max(a[1], b[1])) for a, b in zip(f1, f2))
        else:
            fans = ()
        out.append((sp, ht, fans))
    return el.clean_slots(out)


def point_dict_to_box(pt, h):
    out = []
    for j in range(h):
        spv = pt[(j, 'sp', 0)]
        hatv = pt[(j, 'hat', 0)]
        if 6 <= spv <= 8:
            fans = tuple((pt[(j, 'fan', k)], pt[(j, 'fan', k)]) for k in range(spv - 5))
        else:
            fans = ()
        out.append(((spv, spv), (hatv, hatv), fans))
    return el.clean_slots(out)


def expand_max(r_lvl, n_lvl, slots, min_val=3, rng=None):
    cur = el.clean_slots(slots)
    for _ in range(2):
        nxt = el2.expand_box_greedy(r_lvl, n_lvl, cur, min_val=min_val, rng=rng)
        if nxt == cur:
            break
        cur = el.clean_slots(nxt)
    return el.clean_slots(cur)


def generate_candidate_boxes(orig_h, m497_h, r_lvl, n_lvl, h, include_negative=False):
    """Generate candidate 41-position boxes valid for level sets {F >= 3k} (plus optional -6 anti-boxes)."""
    rng = random.Random(42 + h)
    cands = {}  # clean_slots -> allowed_weights set

    def add_cand(s, allowed_ws):
        cs = el.clean_slots(el.norm_slots_full(s))
        if cs not in cands:
            cands[cs] = set()
        cands[cs].update(allowed_ws)

    # 1. All orig and multi-seed merge.py boxes
    P = common.load()
    P_h = [p for p in P if p['hub'] == h]
    for w, s in orig_h:
        add_cand(s, [w] if w < 0 else [3, 6] + ([w] if w > 6 else []))
    for s, w in m497_h:
        add_cand(s, [w] if w < 0 else [3, 6] + ([w] if w > 6 else []))
    for seed in range(12):
        _, Wm = merge.reduce(P_h, seed)
        for (hub, s), w in Wm.items():
            add_cand(s, [w] if w < 0 else [3, 6] + ([w] if w > 6 else []))

    # 1b. Subtract negative STm_ holes from enclosing positive boxes to seed clean positive pieces
    neg_boxes = [el.norm_slots_full(s) for w, s in orig_h if w < 0]
    pos_orig = [(w, el.norm_slots_full(s)) for w, s in orig_h if w > 0]
    for nw_s in neg_boxes:
        for pw, pw_s in pos_orig:
            disj = False
            for (sa, ha, fa), (sb, hb, fb) in zip(pw_s, nw_s):
                si = (max(sa[0], sb[0]), min(sa[1], sb[1]))
                hi = (max(ha[0], hb[0]), min(ha[1], hb[1]))
                if si[0] > si[1] or hi[0] > hi[1]:
                    disj = True; break
            if disj:
                continue
            for j in range(h):
                sa, ha, fa = pw_s[j]
                sb, hb, fb = nw_s[j]
                for sub_iv in ((sa[0], sb[0] - 1), (sb[1] + 1, sa[1])):
                    if sub_iv[0] <= sub_iv[1]:
                        tmp = list(pw_s)
                        nf = () if not (sub_iv[0] == sub_iv[1] and 6 <= sub_iv[0] <= 8) else tmp[j][2]
                        tmp[j] = (sub_iv, ha, nf)
                        ct = el.clean_slots(tmp)
                        mn_sub = el2.box_min_on_mdd(r_lvl, n_lvl, el.norm_slots_full(ct))
                        if mn_sub >= 3:
                            es = expand_max(r_lvl, n_lvl, ct, min_val=mn_sub, rng=rng)
                            add_cand(es, [3, 6, mn_sub] if mn_sub >= 6 else [3])
                for sub_iv in ((ha[0], hb[0] - 1), (hb[1] + 1, ha[1])):
                    if sub_iv[0] <= sub_iv[1]:
                        tmp = list(pw_s)
                        tmp[j] = (sa, sub_iv, fa)
                        ct = el.clean_slots(tmp)
                        mn_sub = el2.box_min_on_mdd(r_lvl, n_lvl, el.norm_slots_full(ct))
                        if mn_sub >= 3:
                            es = expand_max(r_lvl, n_lvl, ct, min_val=mn_sub, rng=rng)
                            add_cand(es, [3, 6, mn_sub] if mn_sub >= 6 else [3])
                if fa and fb:
                    for k in range(len(fa)):
                        for sub_iv in ((fa[k][0], fb[k][0] - 1), (fb[k][1] + 1, fa[k][1])):
                            if sub_iv[0] <= sub_iv[1]:
                                tmp = list(pw_s)
                                nf = fa[:k] + (sub_iv,) + fa[k+1:]
                                tmp[j] = (sa, ha, nf)
                                ct = el.clean_slots(tmp)
                                mn_sub = el2.box_min_on_mdd(r_lvl, n_lvl, el.norm_slots_full(ct))
                                if mn_sub >= 3:
                                    es = expand_max(r_lvl, n_lvl, ct, min_val=mn_sub, rng=rng)
                                    add_cand(es, [3, 6, mn_sub] if mn_sub >= 6 else [3])

    # 2. Maximal expansions inside {F >= 3}, {F >= 6}, {F >= 9}, {F >= 12}
    seeds_boxes = [s for s, w in m497_h if w > 0] + [s for w, s in orig_h if w > 0]
    seen_seeds = set()
    for s in seeds_boxes:
        cs = el.clean_slots(s)
        if cs in seen_seeds:
            continue
        seen_seeds.add(cs)
        mn = el2.box_min_on_mdd(r_lvl, n_lvl, el.norm_slots_full(cs))
        for lvl in (3, 6, 9, 12):
            if mn >= lvl:
                for trial in range(2):
                    es = expand_max(r_lvl, n_lvl, cs, min_val=lvl, rng=random.Random(1000 * h + trial))
                    add_cand(es, [3, 6] if lvl >= 6 else [3])

    # 3. Pairwise bounding boxes inside {F >= 3} or {F >= 6}
    pos_list = list({el.clean_slots(s) for s, w in m497_h if w > 0})
    for i in range(len(pos_list)):
        for j in range(i + 1, len(pos_list)):
            diff_pos = sum(1 for a, b in zip(pos_list[i], pos_list[j]) if a != b)
            if diff_pos <= 3:
                bb = box_bbox(pos_list[i], pos_list[j])
                mn = el2.box_min_on_mdd(r_lvl, n_lvl, el.norm_slots_full(bb))
                if mn >= 3:
                    add_cand(bb, [3, 6] if mn >= 6 else [3])
                    es = expand_max(r_lvl, n_lvl, bb, min_val=3, rng=rng)
                    add_cand(es, [3])

    # Filter weights by exact MDD minimum (for positive boxes), keeping original/merge weights when include_negative=True
    filtered = []
    for cs, ws in cands.items():
        mn = el2.box_min_on_mdd(r_lvl, n_lvl, el.norm_slots_full(cs))
        pos_ws = set()
        if include_negative:
            pos_ws.update(ws)
            for lvl in (3, 6, 9, 12):
                if mn >= lvl and (lvl in (3, 6) or h in (5, 6)):
                    pos_ws.add(lvl)
        else:
            for lvl in range(3, mn + 1, 3):
                if lvl in (3, 6) or lvl in ws or (h in (5, 6) and lvl % 6 == 0):
                    pos_ws.add(lvl)
            if mn >= 6 and 6 not in pos_ws:
                pos_ws.add(6)
            if mn >= 3 and 3 not in pos_ws:
                pos_ws.add(3)
        if pos_ws:
            filtered.append((cs, sorted(pos_ws)))
    return filtered


def solve_exact_box_cover_milp(orig_h, cands_with_ws, h, baseline_count=None, time_limit=30.0, allow_colgen=True):
    """Cutting-plane + column-generation exact additive box cover using scipy.optimize.milp."""
    t0 = time.time()
    r_lvl, n_lvl = el.build_level_mdd(orig_h, h)
    cand_map = {cs: set(ws) for cs, ws in cands_with_ws}
    rng = random.Random(99 + h)

    pts = sample_mdd_leaf_points(r_lvl, n_lvl, h, max_pts=400, seed=7)
    orig_norm = [(w, el.norm_slots_full(s)) for w, s in orig_h]

    def eval_boxes_pt(boxes, pt):
        return sum(w for w, s in boxes if point_in_box(s, pt))

    it = 0
    while time.time() - t0 < time_limit:
        it += 1
        vars_list = []
        box_to_vars = C.defaultdict(list)
        sorted_cands = sorted(cand_map.items())
        for ci, (cs, ws) in enumerate(sorted_cands):
            ncs = el.norm_slots_full(cs)
            for w in sorted(ws):
                vid = len(vars_list)
                vars_list.append((ci, cs, ncs, w))
                box_to_vars[ci].append(vid)
        n_vars = len(vars_list)
        if n_vars == 0:
            return None

        excl_rows = []
        for ci, vids in box_to_vars.items():
            if len(vids) > 1:
                row = np.zeros(n_vars)
                for v in vids:
                    row[v] = 1.0
                excl_rows.append(row)

        n_pts = len(pts)
        A_eq = np.zeros((n_pts, n_vars))
        b_eq = np.zeros(n_pts)
        for pi, pt in enumerate(pts):
            b_eq[pi] = eval_boxes_pt(orig_norm, pt)
            for vi, (_, _, ncs, w) in enumerate(vars_list):
                if point_in_box(ncs, pt):
                    A_eq[pi, vi] = w

        constraints = [LinearConstraint(A_eq, b_eq, b_eq)]
        if excl_rows:
            A_ex = np.vstack(excl_rows)
            constraints.append(LinearConstraint(A_ex, -np.inf, np.ones(len(excl_rows))))

        c = np.ones(n_vars)
        for vi, (_, cs, _, w) in enumerate(vars_list):
            nl = sum(1 for sp, ht, fs in cs for x in (sp, ht) + fs if x != FULL)
            c[vi] = 1.0 + 1e-5 * nl

        res = milp(
            c=c,
            integrality=np.ones(n_vars),
            bounds=Bounds(0, 1),
            constraints=constraints,
            options={'time_limit': max(5.0, time_limit - (time.time() - t0))},
        )
        if not res.success:
            if allow_colgen:
                added = 0
                for pi, pt in enumerate(pts):
                    fv = int(b_eq[pi])
                    if fv >= 3:
                        pb = point_dict_to_box(pt, h)
                        lvls = [fv] if fv in (3, 6, 9, 12, 18) else []
                        for l0 in (3, 6, 9, 12):
                            if fv >= l0 and l0 not in lvls:
                                lvls.append(l0)
                        for lvl in lvls:
                            for _ in range(2):
                                es = expand_max(r_lvl, n_lvl, pb, min_val=lvl, rng=rng)
                                if es not in cand_map or lvl not in cand_map[es]:
                                    cand_map.setdefault(es, set()).add(lvl)
                                    added += 1
                if added > 0:
                    continue
            return {'status': f'milp_fail:{res.message}', 'iters': it, 'pts': n_pts, 'cands': len(cand_map)}

        chosen = [(vars_list[vi][3], vars_list[vi][1]) for vi in range(n_vars) if res.x[vi] > 0.5]
        wits = mdd_diff_witnesses(orig_h, chosen, h, limit=40, seed=100 + it)
        if not wits:
            return {'status': 'EXACT', 'boxes': chosen, 'iters': it, 'pts': n_pts, 'n_cands': len(cand_map)}
        if baseline_count is not None and not allow_colgen and len(chosen) >= baseline_count:
            return {'status': 'LB_PROVED>=baseline', 'lb': len(chosen), 'iters': it, 'pts': n_pts, 'n_cands': len(cand_map)}
        pts.extend(wits)
        if allow_colgen:
            for wpt in wits[:10]:
                fv = eval_boxes_pt(orig_norm, wpt)
                if fv >= 3:
                    pb = point_dict_to_box(wpt, h)
                    lvls = [3] + ([6] if fv >= 6 else []) + ([12] if fv >= 12 else [])
                    for lvl in lvls:
                        es = expand_max(r_lvl, n_lvl, pb, min_val=lvl, rng=rng)
                        cand_map.setdefault(es, set()).add(lvl)

    return {'status': 'timeout', 'iters': it, 'pts': len(pts), 'cands': len(cand_map)}


def main():
    P = common.load()
    scale_M, orig_parts = rules_io.load_rules_txt('/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt')
    _, m497_parts = rules_io.load_rules_txt('/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/rules_fable_merge_497.txt')

    print('=== Testing Exact Overlapping Level-Set Box Covering (Hubs 5, 6, 8, 7) ===')
    all_signed = []
    all_pos = []
    for h in (5, 6, 8, 7):
        t_h = time.time()
        orig_h = [(w, s) for _, hub, w, s in orig_parts if hub == h]
        m497_h = [(s, w) for _, hub, w, s in m497_parts if hub == h]
        r_lvl, n_lvl = el.build_level_mdd(orig_h, h)

        cands_signed = generate_candidate_boxes(orig_h, m497_h, r_lvl, n_lvl, h, include_negative=True)
        cands_pos = generate_candidate_boxes(orig_h, m497_h, r_lvl, n_lvl, h, include_negative=False)
        print(f'\nHub {h}: orig={len(orig_h)}, m497={len(m497_h)}, cands_signed={len(cands_signed)}, cands_pos={len(cands_pos)}', flush=True)

        res_s = solve_exact_box_cover_milp(orig_h, cands_signed, h, baseline_count=len(m497_h), time_limit=20.0 if h < 7 else 45.0, allow_colgen=False)
        if res_s and res_s.get('status') == 'EXACT':
            w_cnt = C.Counter(w for w, _ in res_s['boxes'])
            print(f'  [SIGNED MILP] EXACT count={len(res_s["boxes"])} (vs m497={len(m497_h)}), weights={dict(sorted(w_cnt.items()))}, iters={res_s["iters"]}, pts={res_s["pts"]}, {time.time()-t_h:.2f}s', flush=True)
            for idx, (w, s) in enumerate(res_s['boxes']):
                all_signed.append((f'LS_S_h{h}_{idx:04d}', h, w, s))
        else:
            print(f'  [SIGNED MILP] {res_s} ({time.time()-t_h:.2f}s)', flush=True)

        t_p = time.time()
        res_p = solve_exact_box_cover_milp(orig_h, cands_pos, h, baseline_count=None, time_limit=20.0 if h < 7 else 45.0, allow_colgen=True)
        if res_p and res_p.get('status') == 'EXACT':
            w_cnt = C.Counter(w for w, _ in res_p['boxes'])
            print(f'  [POS-ONLY MILP] EXACT count={len(res_p["boxes"])} (vs m497={len(m497_h)}), weights={dict(sorted(w_cnt.items()))}, iters={res_p["iters"]}, pts={res_p["pts"]}, {time.time()-t_p:.2f}s', flush=True)
            for idx, (w, s) in enumerate(res_p['boxes']):
                all_pos.append((f'LS_P_h{h}_{idx:04d}', h, w, s))
        else:
            print(f'  [POS-ONLY MILP] {res_p}', flush=True)

    if len([p for p in all_signed]) > 0 and set(p[1] for p in all_signed) == {5, 6, 7, 8}:
        out_s = f'/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/rules_levelset_signed_{len(all_signed)}.txt'
        rules_io.export_txt(all_signed, scale_M, out_s)
        print('Exported signed levelset:', out_s, rules_io.rule_stats(all_signed))
    if len([p for p in all_pos]) > 0 and set(p[1] for p in all_pos) == {5, 6, 7, 8}:
        out_p = f'/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/rules_levelset_pos_{len(all_pos)}.txt'
        rules_io.export_txt(all_pos, scale_M, out_p)
        print('Exported positive-only levelset:', out_p, rules_io.rule_stats(all_pos))


if __name__ == '__main__':
    main()
