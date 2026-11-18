"""Quick follow-up checks for Step 2:
1. Inspect the 14 SR_pairs_with_weight_conflict in Outside_588.
2. Compute rule-level two-end-ring decomposition for Inoue_2026 as comparison.
3. Compute global (SenderRing, ReceiverOnly) and per-degree (Sender1Ring, Rec1Ring_without_outer) matrix ranks.
"""
import collections as C
import itertools
import json
import os
import sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from common_rules import FULL, load_nl26, load_outside_588, load_outside_854, load_rsst_71  # noqa: E402
from step2_two_end_rings import decompose_rule_41, rule_level_analysis  # noqa: E402
from behav import npriv  # noqa: E402


def inspect_588_conflicts():
    rules = load_outside_588()
    sr_full = C.defaultdict(list)
    for r in rules:
        hinge, s_out, r_only, ex = decompose_rule_41(r)
        s_key = (tuple(sorted(hinge.items())), tuple(sorted(s_out.items())))
        r_full_key = (tuple(sorted(hinge.items())), tuple(sorted(r_only.items())))
        sr_full[(s_key, r_full_key)].append((r["tag"], r["w"], ex))
    conflicts = []
    for k, grp in sr_full.items():
        ws = sorted({x[1] for x in grp})
        if len(ws) > 1:
            conflicts.append({
                "tags_weights": [(x[0], x[1], len(x[2])) for x in grp],
                "weights": ws,
                "hinge": {str(p): v for p, v in k[0][0]},
                "s_out": {str(p): v for p, v in k[0][1]},
                "r_only": {str(p): v for p, v in k[1][1]},
            })
    return conflicts


def d5_global_matrix(rules):
    """Exact d=5 global matrix M[Sender1Ring, RecOnly=(h0, fans(T), h1)] for non-zero parts."""
    from step2_two_end_rings import exact_extra2ball_ambiguity  # noqa
    by_hub = C.defaultdict(list)
    for r in rules:
        by_hub[r["hub"]].append(r)
    d5_parts = by_hub.get(5, [])

    def eval_pt(link, h0, fans, h1):
        # Evaluate mean over Extra2Ball equivalence classes
        active = []
        for r in d5_parts:
            slots = r["slots"]
            ok = True
            for i in range(5):
                j = (2 + i) % 5
                if not (slots[j][0] <= link[i] <= slots[j][1]):
                    ok = False; break
            if not ok: continue
            if not (slots[2][2] <= h0 <= slots[2][3]): continue
            if not (slots[3][2] <= h1 <= slots[3][3]): continue
            tf = slots[2][4]
            if any(f != FULL for f in tf):
                if len(tf) != len(fans) or any(not (a <= v <= b) for v, (a, b) in zip(fans, tf)):
                    continue
            ex = []
            for i in range(5):
                j = (2 + i) % 5
                if i not in (0, 1) and (slots[j][2], slots[j][3]) != FULL:
                    ex.append((("h", i), slots[j][2], slots[j][3]))
                if i != 0 and any(f != FULL for f in slots[j][4]):
                    if len(slots[j][4]) != npriv(link[i]):
                        ok = False; break
                    for fi, (flo, fhi) in enumerate(slots[j][4]):
                        if (flo, fhi) != FULL:
                            ex.append((("f", i, fi), flo, fhi))
            if ok:
                active.append((r["w"], ex))
        if not active:
            return 0.0
        vm = C.defaultdict(list)
        for w, ex in active:
            for v, lo, hi in ex:
                vm[v].append((lo, hi))
        if not vm:
            return float(sum(w for w, _ in active))
        vlist = sorted(vm)
        cl = []
        for v in vlist:
            pat_d = C.defaultdict(list)
            for x in range(5, 10):
                pat_d[tuple(lo <= x <= hi for lo, hi in vm[v])].append(x)
            cl.append([(xs[0], len(xs) / 5.0) for xs in pat_d.values()])
        mv = 0.0
        for ch in itertools.product(*cl):
            asg = {v: r for v, (r, _) in zip(vlist, ch)}
            pr = 1.0
            for _, p in ch: pr *= p
            mv += sum(w for w, ex in active if all(lo <= asg[v] <= hi for v, lo, hi in ex)) * pr
        return mv

    # Equivalence classes of sender links for d=5
    s_classes = C.defaultdict(list)
    for link in itertools.product(range(5, 10), repeat=5):
        pat = (link[0],) + tuple(
            all(p["slots"][(2 + i) % 5][0] <= link[i] <= p["slots"][(2 + i) % 5][1] for i in range(5))
            for p in d5_parts
        )
        if any(pat[1:]):
            s_classes[pat].append(link)
    rows = [links[0] for links in s_classes.values()]
    # Receiver equivalence classes (T_deg determines fan length, plus (h0, fans, h1))
    # Embed all into (h0, f0_or_0, f1_or_0, f2_or_0, h1) for fixed T_deg?
    # Better: global ReceiverType = (T_deg, h0, fans, h1) OR ReceiverOnly=(h0, fans_padded, h1)
    # Wait: S already knows T_deg, so R=(T_deg, h0, fans, h1) is block-diag over T_deg.
    # Test both!
    by_T = C.defaultdict(list)
    for link in rows:
        by_T[link[0]].append(link)
    ranks_per_T = {}
    distinct_S_per_T = {}
    distinct_R_per_T = {}
    for T_deg, lks in sorted(by_T.items()):
        nf = npriv(T_deg)
        recs = list(itertools.product(range(5, 10), repeat=2 + nf))
        M = np.zeros((len(lks), len(recs)))
        for i, lk in enumerate(lks):
            for j, rec in enumerate(recs):
                M[i, j] = eval_pt(lk, rec[0], rec[1:1 + nf], rec[-1])
        ranks_per_T[T_deg] = int(np.linalg.matrix_rank(M))
        distinct_S_per_T[T_deg] = len({tuple(np.round(r, 6)) for r in M})
        distinct_R_per_T[T_deg] = len({tuple(np.round(M[:, j], 6)) for j in range(M.shape[1])})
    return dict(
        ranks_per_T=ranks_per_T,
        sum_rank_T_blocks=sum(ranks_per_T.values()),
        distinct_sender_types_sum=sum(distinct_S_per_T.values()),
        distinct_receiver_types_sum=sum(distinct_R_per_T.values()),
    )


def main():
    nl = load_nl26()
    # Convert nl26 to same pos41 dict format expected by decompose_rule_41 (already has hub, w, pos41!)
    nl_rl = rule_level_analysis("Inoue_2026", nl)
    conflicts = inspect_588_conflicts()
    d5_rsst = d5_global_matrix(load_rsst_71())
    d5_854 = d5_global_matrix(load_outside_854())
    d5_588 = d5_global_matrix(load_outside_588())
    out = {
        "Inoue_2026_rule_level": nl_rl,
        "Outside_588_14_SR_weight_conflicts": conflicts,
        "d5_global_per_T_blocks": {
            "RSST_71": d5_rsst,
            "Outside_854": d5_854,
            "Outside_588": d5_588,
        },
    }
    p = os.path.join(HERE, "step2_extra_results.json")
    json.dump(out, open(p, "w"), indent=2)
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
