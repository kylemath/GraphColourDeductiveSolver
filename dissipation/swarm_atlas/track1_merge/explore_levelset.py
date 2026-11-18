#!/usr/bin/env python3
"""Explore exact level-set box covering on the canonical MDD of F_h (h=5..8)."""
import sys, os, collections as C, time
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code/fable')
os.environ['RULES'] = '/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt'
import common, merge

FULL = (5, 9)

def mirror_slots(slots):
    n = len(slots)
    return tuple(
        (slots[(4 - k) % n][0], slots[(5 - k) % n][1], tuple(reversed(slots[(4 - k) % n][2])))
        for k in range(n)
    )

def clean_slots(slots):
    out = []
    for sp, hat, fans in slots:
        if any(f != FULL for f in fans):
            assert sp[0] == sp[1] and 6 <= sp[0] <= 8
            out.append((sp, hat, tuple(fans)))
        else:
            out.append((sp, hat, ()))
    return tuple(out)

def norm_slots_full(slots):
    out = []
    for sp, hat, fans in slots:
        if sp[0] == sp[1] and 6 <= sp[0] <= 8:
            k = sp[0] - 5
            if not fans:
                fans = (FULL,) * k
            out.append((sp, hat, tuple(fans)))
        else:
            out.append((sp, hat, ()))
    return tuple(out)

# Fast MDD builder & evaluator for a list of (slots, weight) for fixed hub h
def build_mdd(boxes, h):
    uniq = {}
    nodes = []
    def mk(ch):
        if all(c == ch[0] for c in ch):
            return ch[0]
        k = ('n', ch)
        if k not in uniq:
            uniq[k] = len(nodes)
            nodes.append(ch)
        return uniq[k]
    def term(v):
        k = ('t', v)
        if k not in uniq:
            uniq[k] = len(nodes)
            nodes.append(v)
        return uniq[k]
    memo = {}
    def rec(j, stage, spv, live):
        if not live:
            return term(0)
        if j == h:
            return term(sum(boxes[i][0] for i in live))
        key = (j, stage, spv if stage >= 1 else 0, live)
        if key in memo:
            return memo[key]
        if stage == 0:
            ch = tuple(rec(j, 1, v, tuple(i for i in live if boxes[i][1][j][0][0] <= v <= boxes[i][1][j][0][1])) for v in range(5, 10))
        elif stage == 1:
            nf = spv - 5 if 6 <= spv <= 8 else 0
            ch = tuple(
                (rec(j, 2, spv, tuple(i for i in live if boxes[i][1][j][1][0] <= v <= boxes[i][1][j][1][1]))
                 if nf else
                 rec(j + 1, 0, 0, tuple(i for i in live if boxes[i][1][j][1][0] <= v <= boxes[i][1][j][1][1])))
                for v in range(5, 10)
            )
        else:
            k = stage - 2
            nf = spv - 5
            ch = tuple(
                (rec(j, stage + 1, spv, tuple(i for i in live if not boxes[i][1][j][2] or boxes[i][1][j][2][k][0] <= v <= boxes[i][1][j][2][k][1]))
                 if k + 1 < nf else
                 rec(j + 1, 0, 0, tuple(i for i in live if not boxes[i][1][j][2] or boxes[i][1][j][2][k][0] <= v <= boxes[i][1][j][2][k][1])))
                for v in range(5, 10)
            )
        r = mk(ch)
        memo[key] = r
        return r
    root = rec(0, 0, 0, tuple(range(len(boxes))))
    return root, nodes

# Min and max of an MDD restricted to a box
def box_minmax_mdd(root, nodes, slots):
    h = len(slots)
    memo = {}
    def rec(u, j, stage, spv):
        nd = nodes[u]
        if not isinstance(nd, tuple):
            return nd, nd
        if j == h:
            return nd, nd
        key = (u, j, stage, spv if stage >= 1 else 0)
        if key in memo:
            return memo[key]
        sp, hat, fans = slots[j]
        mn, mx = 10**9, -10**9
        if stage == 0:
            for v in range(sp[0], sp[1] + 1):
                c = nd[v - 5]
                a, b = rec(c, j, 1, v)
                if a < mn: mn = a
                if b > mx: mx = b
        elif stage == 1:
            nf = spv - 5 if 6 <= spv <= 8 else 0
            for v in range(hat[0], hat[1] + 1):
                c = nd[v - 5]
                a, b = rec(c, j, 2, spv) if nf else rec(c, j + 1, 0, 0)
                if a < mn: mn = a
                if b > mx: mx = b
        else:
            k = stage - 2
            nf = spv - 5
            fr = fans[k] if fans else FULL
            for v in range(fr[0], fr[1] + 1):
                c = nd[v - 5]
                a, b = rec(c, j, stage + 1, spv) if k + 1 < nf else rec(c, j + 1, 0, 0)
                if a < mn: mn = a
                if b > mx: mx = b
        memo[key] = (mn, mx)
        return mn, mx
    # Wait! In reduced MDD, nodes[u] may skip variables where all 5 children were identical!
    # So rec(u, j, stage, spv) is WRONG if u skipped levels!
    # We MUST NOT build a reduced MDD without tracking node levels, OR we build a level-indexed MDD!
    return None

def build_level_mdd(boxes, h):
    """Build MDD where every internal node knows its exact (j, stage) level (only skipping within sp=5/9 fans)."""
    # Actually: let's index each node by (j, stage, tuple(ch))!
    # Wait: when j, stage advances, in a reduced MDD a node at (j, stage) might jump to (j', stage').
    # Instead, let's store each node's level (j, stage) OR unroll? No, storing level in key keeps it small AND exact!
    uniq = {}
    nodes = []  # either ('t', val) or ('n', j, stage, ch_tuple)
    def term(v):
        k = ('t', v)
        if k not in uniq:
            uniq[k] = len(nodes); nodes.append(k)
        return uniq[k]
    def mk(j, stage, ch):
        k = ('n', j, stage, ch)
        if k not in uniq:
            uniq[k] = len(nodes); nodes.append(k)
        return uniq[k]
    memo = {}
    def rec(j, stage, spv, live):
        if not live:
            return term(0)
        if j == h:
            return term(sum(boxes[i][0] for i in live))
        key = (j, stage, spv if stage >= 1 else 0, live)
        if key in memo:
            return memo[key]
        if stage == 0:
            ch = tuple(rec(j, 1, v, tuple(i for i in live if boxes[i][1][j][0][0] <= v <= boxes[i][1][j][0][1])) for v in range(5, 10))
        elif stage == 1:
            nf = spv - 5 if 6 <= spv <= 8 else 0
            ch = tuple(
                (rec(j, 2, spv, tuple(i for i in live if boxes[i][1][j][1][0] <= v <= boxes[i][1][j][1][1]))
                 if nf else
                 rec(j + 1, 0, 0, tuple(i for i in live if boxes[i][1][j][1][0] <= v <= boxes[i][1][j][1][1])))
                for v in range(5, 10)
            )
        else:
            k = stage - 2
            nf = spv - 5
            ch = tuple(
                (rec(j, stage + 1, spv, tuple(i for i in live if not boxes[i][1][j][2] or boxes[i][1][j][2][k][0] <= v <= boxes[i][1][j][2][k][1]))
                 if k + 1 < nf else
                 rec(j + 1, 0, 0, tuple(i for i in live if not boxes[i][1][j][2] or boxes[i][1][j][2][k][0] <= v <= boxes[i][1][j][2][k][1])))
                for v in range(5, 10)
            )
        if all(c == ch[0] for c in ch) and nodes[ch[0]][0] == 't':
            # Only collapse to terminal if leaf reached! Or collapse any equal ch if we match level on lookup!
            pass
        if all(c == ch[0] for c in ch):
            # If we collapse, we just need to track level in lookup via nodes[c]
            r = ch[0]
        else:
            r = mk(j, stage, ch)
        memo[key] = r
        return r
    root = rec(0, 0, 0, tuple(range(len(boxes))))
    return root, nodes

def box_minmax(root, nodes, slots):
    h = len(slots)
    memo = {}
    def rec(u, j, stage, spv):
        nd = nodes[u]
        if nd[0] == 't':
            return nd[1], nd[1]
        _, nj, nstage, ch = nd
        # Check if we are BEFORE (nj, nstage) — meaning current (j, stage) was don't-care!
        if (j, stage) < (nj, nstage):
            # Jump directly to (nj, nstage), wait: if nj == j and nstage >= 2, we need spv!
            # Wait: if stage == 0 and nj == j and nstage >= 1, then spv wasn't don't-care unless all sp in [sp[0],sp[1]] give same!
            # Actually if stage == 0 and nj == j and nstage >= 2, spv must be fixed to a single value!
            # Wait: in rec() above, can ch[v] jump to (j, 2) if spv differs across v?
            # Different spv=6,7,8 have different nf=1,2,3, so they wouldn't have equal children UNLESS all children are terminals/later slots!
            # Wait: what if spv=6,7,8 all jump to fan 0? Their stage=(2) is same, only spv differs, wait: fan 0 for spv=6 goes to j+1, for spv=7 goes to stage 3! So they can't be equal unless trivial!
            # Still, advancing one step cleanly avoids any ambiguity!
            pass
        if (j, stage) == (nj, nstage):
            pass
        key = (u, j, stage, spv if stage >= 1 else 0)
        if key in memo:
            return memo[key]
        sp, hat, fans = slots[j]
        if (j, stage) < (nj, nstage):
            # Variable (j, stage) is skipped in u -> child for all values is u!
            if stage == 0:
                mn, mx = 10**9, -10**9
                for v in range(sp[0], sp[1] + 1):
                    a, b = rec(u, j, 1, v)
                    if a < mn: mn = a
                    if b > mx: mx = b
            elif stage == 1:
                nf = spv - 5 if 6 <= spv <= 8 else 0
                a, b = rec(u, j, 2, spv) if nf else rec(u, j + 1, 0, 0)
                mn, mx = a, b
            else:
                k = stage - 2
                nf = spv - 5
                a, b = rec(u, j, stage + 1, spv) if k + 1 < nf else rec(u, j + 1, 0, 0)
                mn, mx = a, b
            memo[key] = (mn, mx)
            return mn, mx
        assert (j, stage) == (nj, nstage), (j, stage, nj, nstage)
        mn, mx = 10**9, -10**9
        if stage == 0:
            for v in range(sp[0], sp[1] + 1):
                a, b = rec(ch[v - 5], j, 1, v)
                if a < mn: mn = a
                if b > mx: mx = b
        elif stage == 1:
            nf = spv - 5 if 6 <= spv <= 8 else 0
            for v in range(hat[0], hat[1] + 1):
                c = ch[v - 5]
                a, b = rec(c, j, 2, spv) if nf else rec(c, j + 1, 0, 0)
                if a < mn: mn = a
                if b > mx: mx = b
        else:
            k = stage - 2
            nf = spv - 5
            fr = fans[k] if fans else FULL
            for v in range(fr[0], fr[1] + 1):
                c = ch[v - 5]
                a, b = rec(c, j, stage + 1, spv) if k + 1 < nf else rec(c, j + 1, 0, 0)
                if a < mn: mn = a
                if b > mx: mx = b
        memo[key] = (mn, mx)
        return mn, mx
    return rec(root, 0, 0, 0)

def subtract_box_mdd(root, nodes, boxes_sub, h):
    """Build MDD for F_orig - sum(boxes_sub)."""
    pass

# Better: test MDD equality by subtracting: build MDD of (orig_boxes + [(-w, b) for b, w in new_boxes]) -> check root is terminal 0!
def check_exact_equal(orig_boxes, new_boxes, h):
    combined = [(w, s) for w, s in orig_boxes] + [(-w, norm_slots_full(s)) for w, s in new_boxes]
    root, nodes = build_level_mdd(combined, h)
    return nodes[root] == ('t', 0)

if __name__ == '__main__':
    P = common.load()
    W497 = merge.reduce(P, 2)[1]
    for h in (5, 6, 7, 8):
        orig = [(p['w'], common.norm(p)[1]) for p in P if p['hub'] == h]
        m497 = [(w, s) for (hub, s), w in W497.items() if hub == h]
        t0 = time.time()
        ok = check_exact_equal(orig, m497, h)
        print(f'hub {h}: orig={len(orig)} m497={len(m497)} exact_equal={ok} ({time.time()-t0:.2f}s)')
