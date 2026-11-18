#!/usr/bin/env python3
"""Explore exact MDD structure, level sets {F >= 3k}, and overlapping/disjoint box covers."""
import sys, os, collections as C
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code')
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/families/code/fable')
os.environ['RULES'] = '/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt'
import common, merge

FULL = (5, 9)

def build_mdd_for_hub(boxes, h):
    """Build canonical reduced MDD for F_h using fixed slot order 0..h-1.
    Returns (root, nodes, eval_fn) where terminal values are integers F(x)."""
    # Variable coordinates: for each slot j=0..h-1: ('sp', j), ('hat', j), and if sp in {6,7,8}, ('fan', j, k)
    uniq = {}
    nodes = []
    def mk(children):
        if all(c == children[0] for c in children):
            return children[0]
        k = ('n', children)
        if k not in uniq:
            uniq[k] = len(nodes)
            nodes.append(children)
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
            ch = tuple(
                rec(j, 1, v, frozenset(i for i in live if boxes[i][1][j][0][0] <= v <= boxes[i][1][j][0][1]))
                for v in range(5, 10)
            )
        elif stage == 1:
            nf = spv - 5 if 6 <= spv <= 8 else 0
            ch = tuple(
                rec(j, 2, spv, frozenset(i for i in live if boxes[i][1][j][1][0] <= v <= boxes[i][1][j][1][1]))
                if nf else
                rec(j + 1, 0, 0, frozenset(i for i in live if boxes[i][1][j][1][0] <= v <= boxes[i][1][j][1][1]))
                for v in range(5, 10)
            )
        else:
            k = stage - 2
            nf = spv - 5
            ch = tuple(
                rec(j, stage + 1, spv, frozenset(i for i in live if not boxes[i][1][j][2] or boxes[i][1][j][2][k][0] <= v <= boxes[i][1][j][2][k][1]))
                if k + 1 < nf else
                rec(j + 1, 0, 0, frozenset(i for i in live if not boxes[i][1][j][2] or boxes[i][1][j][2][k][0] <= v <= boxes[i][1][j][2][k][1]))
                for v in range(5, 10)
            )
        r = mk(ch)
        memo[key] = r
        return r
    root = rec(0, 0, 0, frozenset(range(len(boxes))))
    return root, nodes

def count_paths_and_stats(P):
    for h in (5, 6, 7, 8):
        B = [(p['w'], common.norm(p)[1]) for p in P if p['hub'] == h]
        root, nodes = build_mdd_for_hub(B, h)
        terms = sorted(n for n in nodes if not isinstance(n, tuple))
        # Count distinct non-zero paths in MDD (compressed with interval labels)
        def npaths(u):
            n = nodes[u]
            if not isinstance(n, tuple):
                return 0 if n == 0 else 1
            # group equal children
            tot = 0
            seen = set()
            for c in n:
                if c not in seen:
                    seen.add(c)
                    tot += npaths(c)
            return tot
        print(f'hub {h}: orig={len(B)} nodes={len(nodes)} terms={terms} non0_dag_paths={npaths(root)}')

        # Check level sets L_k = {F >= 3k}
        max_k = max(terms) // 3
        for k in range(1, max_k + 1):
            # Transform terminal v -> 1 if v >= 3k else 0, and reduce MDD
            memo = {}
            l_uniq = {}
            l_nodes = []
            def reduce_bool(u):
                if u in memo: return memo[u]
                nd = nodes[u]
                if not isinstance(nd, tuple):
                    val = 1 if nd >= 3 * k else 0
                    key = ('t', val)
                    if key not in l_uniq:
                        l_uniq[key] = len(l_nodes); l_nodes.append(val)
                    memo[u] = l_uniq[key]
                    return memo[u]
                ch = tuple(reduce_bool(c) for c in nd)
                if all(c == ch[0] for c in ch):
                    memo[u] = ch[0]
                    return ch[0]
                key = ('n', ch)
                if key not in l_uniq:
                    l_uniq[key] = len(l_nodes); l_nodes.append(ch)
                memo[u] = l_uniq[key]
                return memo[u]
            lr = reduce_bool(root)
            if not isinstance(l_nodes[lr], tuple) and l_nodes[lr] == 0:
                continue
            # count interval-collapsed 1-paths
            p_memo = {}
            def c1(u):
                if u in p_memo: return p_memo[u]
                nd = l_nodes[u]
                if not isinstance(nd, tuple):
                    return 1 if nd == 1 else 0
                # count contiguous runs of identical non-0 children
                runs = 0
                prev = None
                for c in nd:
                    if c != prev:
                        if c1(c) > 0:
                            runs += c1(c)
                    prev = c
                # Wait: distinct non-contiguous identical values count separately as interval cubes, or if same child at non-adj values
                # Let's count runs accurately:
                runs = 0
                i = 0
                while i < 5:
                    j = i
                    while j < 5 and nd[j] == nd[i]:
                        j += 1
                    runs += c1(nd[i])
                    i = j
                p_memo[u] = runs
                return runs
            print(f'  L_{k} (F>={3*k}): bool_nodes={len(l_nodes)} interval_paths={c1(lr)}')

if __name__ == '__main__':
    P = common.load()
    count_paths_and_stats(P)
