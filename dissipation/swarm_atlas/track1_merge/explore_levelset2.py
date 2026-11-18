#!/usr/bin/env python3
"""Test level-set box covering and overlap-aware box compaction on F_h (h=5..8)."""
import sys, os, collections as C, time, random
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code/fable')
os.environ['RULES'] = '/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt'
import common, merge
from explore_levelset import build_level_mdd, check_exact_equal, norm_slots_full, clean_slots, mirror_slots, FULL

def mdd_eval(root, nodes, assign_fn):
    """Evaluate MDD on a concrete neighborhood."""
    pass

def subtract_mdd(orig_boxes, neg_boxes, h):
    """Build MDD for orig_boxes - neg_boxes."""
    comb = [(w, norm_slots_full(s)) for w, s in orig_boxes] + [(-w, norm_slots_full(s)) for w, s in neg_boxes]
    return build_level_mdd(comb, h)

def mdd_minmax(u, nodes):
    memo = {}
    def rec(x):
        if x in memo: return memo[x]
        nd = nodes[x]
        if nd[0] == 't':
            memo[x] = (nd[1], nd[1])
            return nd[1], nd[1]
        mn, mx = 10**9, -10**9
        for c in nd[3]:
            a, b = rec(c)
            if a < mn: mn = a
            if b > mx: mx = b
        memo[x] = (mn, mx)
        return mn, mx
    return rec(u)

def box_min_on_mdd(root, nodes, slots):
    """Minimum value of MDD on box `slots`."""
    h = len(slots)
    memo = {}
    def rec(u, j, stage, spv):
        nd = nodes[u]
        if nd[0] == 't':
            return nd[1]
        _, nj, nstage, ch = nd
        key = (u, j, stage, spv if stage >= 1 else 0)
        if key in memo:
            return memo[key]
        sp, hat, fans = slots[j]
        if (j, stage) < (nj, nstage):
            if stage == 0:
                mn = 10**9
                for v in range(sp[0], sp[1] + 1):
                    val = rec(u, j, 1, v)
                    if val < mn: mn = val
            elif stage == 1:
                nf = spv - 5 if 6 <= spv <= 8 else 0
                mn = rec(u, j, 2, spv) if nf else rec(u, j + 1, 0, 0)
            else:
                k = stage - 2
                nf = spv - 5
                mn = rec(u, j, stage + 1, spv) if k + 1 < nf else rec(u, j + 1, 0, 0)
            memo[key] = mn
            return mn
        assert (j, stage) == (nj, nstage)
        mn = 10**9
        if stage == 0:
            for v in range(sp[0], sp[1] + 1):
                val = rec(ch[v - 5], j, 1, v)
                if val < mn: mn = val
        elif stage == 1:
            nf = spv - 5 if 6 <= spv <= 8 else 0
            for v in range(hat[0], hat[1] + 1):
                c = ch[v - 5]
                val = rec(c, j, 2, spv) if nf else rec(c, j + 1, 0, 0)
                if val < mn: mn = val
        else:
            k = stage - 2
            nf = spv - 5
            fr = fans[k] if fans else FULL
            for v in range(fr[0], fr[1] + 1):
                c = ch[v - 5]
                val = rec(c, j, stage + 1, spv) if k + 1 < nf else rec(c, j + 1, 0, 0)
                if val < mn: mn = val
        memo[key] = mn
        return mn
    return rec(root, 0, 0, 0)

def find_all_boxes_in_level(root, nodes, h, thresh, max_boxes=5000):
    """Extract disjoint cube cover from MDD for {F >= thresh}."""
    cubes = []
    def dfs(u, j, stage, spv, done_slots, cur_sp, cur_hat, cur_fans):
        if len(cubes) > max_boxes:
            return
        nd = nodes[u]
        if nd[0] == 't':
            if nd[1] >= thresh:
                s = list(done_slots)
                if stage >= 1:
                    s.append((cur_sp, cur_hat if stage >= 2 else FULL, tuple(cur_fans)))
                while len(s) < h:
                    s.append((FULL, FULL, ()))
                cubes.append(tuple(s))
            return
        _, nj, nstage, ch = nd
        while (j, stage) < (nj, nstage):
            if stage == 0:
                if nj > j:
                    done_slots = done_slots + ((FULL, FULL, ()),)
                    j += 1; stage = 0; spv = 0
                else:
                    cur_sp = FULL; cur_hat = FULL; cur_fans = []
                    stage = 1; spv = 0
            elif stage == 1:
                cur_hat = FULL
                nf = spv - 5 if 6 <= spv <= 8 else 0
                if nf > 0 and nj == j:
                    cur_fans = [FULL] * nf
                    stage = 2
                else:
                    done_slots = done_slots + ((cur_sp, cur_hat, ()),)
                    j += 1; stage = 0; spv = 0
            else:
                k = stage - 2
                nf = spv - 5
                cur_fans = list(cur_fans)
                cur_fans[k] = FULL
                if k + 1 < nf:
                    stage += 1
                else:
                    done_slots = done_slots + ((cur_sp, cur_hat, tuple(cur_fans)),)
                    j += 1; stage = 0; spv = 0
        if stage == 0:
            i = 0
            while i < 5:
                c = ch[i]
                c_nd = nodes[c]
                can_group = not (c_nd[0] == 'n' and c_nd[1] == j and c_nd[2] >= 2)
                m = i
                if can_group:
                    while m + 1 < 5 and ch[m + 1] == c:
                        m += 1
                dfs(c, j, 1, 5 + i if i == m else 0, done_slots, (5 + i, 5 + m), FULL, ())
                i = m + 1
        elif stage == 1:
            nf = spv - 5 if 6 <= spv <= 8 else 0
            i = 0
            while i < 5:
                c = ch[i]
                m = i
                while m + 1 < 5 and ch[m + 1] == c:
                    m += 1
                nhat = (5 + i, 5 + m)
                if nf > 0 and nodes[c][0] == 'n' and nodes[c][1] == j:
                    dfs(c, j, 2, spv, done_slots, cur_sp, nhat, (FULL,) * nf)
                else:
                    dfs(c, j + 1, 0, 0, done_slots + ((cur_sp, nhat, ()),), None, None, ())
                i = m + 1
        else:
            k = stage - 2
            nf = spv - 5
            i = 0
            while i < 5:
                c = ch[i]
                m = i
                while m + 1 < 5 and ch[m + 1] == c:
                    m += 1
                nfans = list(cur_fans)
                nfans[k] = (5 + i, 5 + m)
                nfans = tuple(nfans)
                if k + 1 < nf:
                    dfs(c, j, stage + 1, spv, done_slots, cur_sp, cur_hat, nfans)
                else:
                    dfs(c, j + 1, 0, 0, done_slots + ((cur_sp, cur_hat, nfans),), None, None, ())
                i = m + 1
    dfs(root, 0, 0, 0, (), None, None, ())
    return cubes

def merge_boxes_list(box_weights):
    """Run merge.py exact merging on list of (slots, weight)."""
    P = []
    for i, (s, w) in enumerate(box_weights):
        P.append(dict(tag=f'b{i}', pre='X', hub=len(s), w=w, slots=tuple((a[0], a[1], b[0], b[1], c) for a, b, c in s)))
    best = None
    for seed in range(6):
        _, W = merge.reduce(P, seed)
        if best is None or len(W) < len(best):
            best = W
    return [(b[1], w) for b, w in best.items()]

def expand_box_greedy(root, nodes, slots, min_val=3, rng=None):
    """Greedily expand a box `slots` on MDD while maintaining min(F on box) >= min_val."""
    h = len(slots)
    cur = [list(x) for x in slots] # [sp, hat, list(fans)]
    # Normalize fans
    for j in range(h):
        sp, hat, fans = cur[j]
        if any(f != FULL for f in fans):
            cur[j][2] = list(fans)
        else:
            cur[j][2] = []
    # Coordinates to try widening: first spokes without non-FULL fans, then hats, then fans
    coords = []
    for j in range(h):
        coords.append(('sp', j))
        coords.append(('hat', j))
        if cur[j][2]:
            for k in range(len(cur[j][2])):
                coords.append(('fan', j, k))
    if rng:
        rng.shuffle(coords)
    changed = True
    while changed:
        changed = False
        for c in coords:
            if c[0] == 'sp':
                j = c[1]
                if cur[j][2]:
                    continue  # non-wildcard fans pin spoke!
                lo, hi = cur[j][0]
                if (lo, hi) == FULL:
                    continue
                # try widening to FULL, or expanding lo down / hi up
                for nlo, nhi in [(5, 9), (5, hi), (lo, 9), (max(5, lo - 1), hi), (lo, min(9, hi + 1))]:
                    if (nlo, nhi) == (lo, hi): continue
                    old = cur[j][0]
                    cur[j][0] = (nlo, nhi)
                    tup = tuple((s[0], s[1], tuple(s[2])) for s in cur)
                    if box_min_on_mdd(root, nodes, tup) >= min_val:
                        changed = True
                        lo, hi = nlo, nhi
                        break
                    else:
                        cur[j][0] = old
            elif c[0] == 'hat':
                j = c[1]
                lo, hi = cur[j][1]
                if (lo, hi) == FULL: continue
                for nlo, nhi in [(5, 9), (5, hi), (lo, 9), (max(5, lo - 1), hi), (lo, min(9, hi + 1))]:
                    if (nlo, nhi) == (lo, hi): continue
                    old = cur[j][1]
                    cur[j][1] = (nlo, nhi)
                    tup = tuple((s[0], s[1], tuple(s[2])) for s in cur)
                    if box_min_on_mdd(root, nodes, tup) >= min_val:
                        changed = True
                        lo, hi = nlo, nhi
                        break
                    else:
                        cur[j][1] = old
            else:
                j, k = c[1], c[2]
                if not cur[j][2]: continue
                lo, hi = cur[j][2][k]
                if (lo, hi) == FULL: continue
                for nlo, nhi in [(5, 9), (5, hi), (lo, 9), (max(5, lo - 1), hi), (lo, min(9, hi + 1))]:
                    if (nlo, nhi) == (lo, hi): continue
                    old = cur[j][2][k]
                    cur[j][2][k] = (nlo, nhi)
                    tup = tuple((s[0], s[1], tuple(s[2])) for s in cur)
                    if box_min_on_mdd(root, nodes, tup) >= min_val:
                        changed = True
                        lo, hi = nlo, nhi
                        break
                    else:
                        cur[j][2][k] = old
                # If all fans became FULL, drop them
                if cur[j][2] and all(f == FULL for f in cur[j][2]):
                    cur[j][2] = []
    return clean_slots(tuple((s[0], s[1], tuple(s[2])) for s in cur))

if __name__ == '__main__':
    P = common.load()
    W497 = merge.reduce(P, 2)[1]
    for h in (5, 6, 7, 8):
        orig = [(p['w'], common.norm(p)[1]) for p in P if p['hub'] == h]
        m497 = [(s, w) for (hub, s), w in W497.items() if hub == h]
        root, nodes = build_level_mdd(orig, h)
        # Check how many STm_ (-6) can be absorbed!
        pos_only = [(s, w) for s, w in m497 if w > 0]
        neg_only = [(s, w) for s, w in m497 if w < 0]
        print(f'\n=== HUB {h}: orig={len(orig)}, m497={len(m497)} (pos={len(pos_only)}, neg={len(neg_only)}) ===')
        # Check if F_orig >= 0 everywhere
        mn, mx = mdd_minmax(root, nodes)
        print(f'  F range: [{mn}, {mx}]')
        # Check maximal expansion of each positive box inside F >= w!
        expanded = []
        for s, w in m497:
            if w > 0:
                es = expand_box_greedy(root, nodes, s, min_val=w)
                expanded.append((es, w))
        # Also test splitting w=6 into 3+3, or expanding inside F >= 3!
        print(f'  pos boxes in m497 expanded inside F>=w: unique={len(set(expanded))}')
        # Let's test if F - sum(pos_only) or level sets work cleanly:
        # For hub 5 and 6, test pure level-by-level disjoint extraction + merge
        if h in (5, 6, 8):
            all_lvl = []
            for k in range(1, mx // 3 + 1):
                if h in (5, 6) and k % 2 == 0:
                    continue
                step_w = 6 if h in (5, 6) else 3
                thresh = 3 * k if h in (7, 8) else 3 * k
                cubes = find_all_boxes_in_level(root, nodes, h, thresh, max_boxes=3000)
                if len(cubes) <= 3000:
                    mb = merge_boxes_list([(c, step_w) for c in cubes])
                    print(f'  L_{k} (F>={thresh}, w={step_w}): raw_cubes={len(cubes)} -> merged={len(mb)}')
                    all_lvl.extend(mb)
                else:
                    print(f'  L_{k} (F>={thresh}): >3000 cubes')
            if all_lvl:
                # combine identical boxes across levels
                comb = C.Counter()
                for s, w in all_lvl:
                    comb[clean_slots(s)] += w
                comb_list = [(s, w) for s, w in comb.items() if w != 0]
                m_comb = merge_boxes_list(comb_list)
                ok = check_exact_equal(orig, [(w, s) for s, w in m_comb], h)
                print(f'  Combined disjoint level-sets: {len(comb_list)} -> merged={len(m_comb)} (exact={ok})')
