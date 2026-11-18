"""Step 2: Test the Two-End-Ring Type Alphabet hypothesis across RSST 71, Outside 854, and Outside 588.

Tests:
1. Rule-level 41-position decomposition into:
   - Sender 1-ring: H + all spokes s_o (shared hinge {H, T, L1, R1} + outer spokes)
   - Receiver 1-ring: {T, H, L1, R1, h_0, h_1, fans(T)}
   - Extra 2-ball: h_{o not in {0,1}} and fans(o != 0)
   Counts pure-end-ring rules vs extra-2-ball rules, unique (S,R) keys, weight collisions, and
   rank of the rule-projection matrix M_rule[S_cond, R_cond].
2. Exact concrete 2-ball dependency test (eliminating birthday-paradox sampling bias):
   - Reproduction of stage0/alphabet_test.py (random + part balls)
   - Exact Extra2Ball equivalence-class enumeration per concrete (SenderRing, ReceiverRing) key:
     measures exact fraction of keys/parts where amount(H->T) varies with Extra2Ball!
3. Matrix rank & minimal alphabet size (distinct row/column profiles) of
   TABLE[type(sender), type(receiver)] across d=5..8 (both exact expected transfer and
   pure/unambiguous transfer, grouped by hinge (H,T,L1,R1) and combined).
"""
import collections as C
import itertools
import json
import os
import random
import sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from common_rules import (  # noqa: E402
    FULL,
    OFFSETS,
    load_outside_588,
    load_outside_854,
    load_rsst_71,
    wrap_off,
)
from behav import W2B, fit_part, npriv, to3  # noqa: E402


def decompose_rule_41(r):
    """Decompose a part's 41-position conditions into Sender1Ring, ReceiverOnly, SharedHinge, Extra2Ball."""
    h = r["hub"]
    p41 = r["pos41"]
    hinge = {("H",): (h, h)}
    for o in (-1, 0, 1):
        hinge[("s", o)] = p41.get(("s", o), FULL)
    sender_outer = {}
    for o in OFFSETS:
        if o not in (-1, 0, 1) and ("s", o) in p41 and p41[("s", o)] != FULL:
            sender_outer[("s", o)] = p41[("s", o)]
    rec_only = {}
    for o in (0, 1):
        if ("h", o) in p41 and p41[("h", o)] != FULL:
            rec_only[("h", o)] = p41[("h", o)]
    for k in range(3):
        if ("f", 0, k) in p41 and p41[("f", 0, k)] != FULL:
            rec_only[("f", 0, k)] = p41[("f", 0, k)]
    extra = {}
    for o in OFFSETS:
        if o not in (0, 1) and ("h", o) in p41 and p41[("h", o)] != FULL:
            extra[("h", o)] = p41[("h", o)]
        if o != 0:
            for k in range(3):
                if ("f", o, k) in p41 and p41[("f", o, k)] != FULL:
                    extra[("f", o, k)] = p41[("f", o, k)]
    return hinge, sender_outer, rec_only, extra


def rule_level_analysis(name, rules):
    pure = 0
    extra_cnt = 0
    sr_full_map = C.defaultdict(list)   # (sender_full_1ring, rec_full_1ring) -> [(tag, w, extra_len)]
    sr_disjoint_map = C.defaultdict(list)  # ((hinge, sender_outer), rec_only)

    s_keys = set()
    r_full_keys = set()
    r_only_keys = set()

    for r in rules:
        hinge, s_out, r_only, ex = decompose_rule_41(r)
        if not ex:
            pure += 1
        else:
            extra_cnt += 1
        s_key = (tuple(sorted(hinge.items())), tuple(sorted(s_out.items())))
        r_full_key = (tuple(sorted(hinge.items())), tuple(sorted(r_only.items())))
        r_only_key = tuple(sorted(r_only.items()))
        s_keys.add(s_key)
        r_full_keys.add(r_full_key)
        r_only_keys.add(r_only_key)
        sr_full_map[(s_key, r_full_key)].append((r["tag"], r["w"], len(ex)))
        sr_disjoint_map[(s_key, r_only_key)].append((r["tag"], r["w"], len(ex)))

    amb_w = sum(1 for v in sr_full_map.values() if len({x[1] for x in v}) > 1)
    multi_same_w = sum(1 for v in sr_full_map.values() if len(v) > 1 and len({x[1] for x in v}) == 1)
    # Also check how many (S, R) keys contain at least one rule with extra conditions (i.e. incomplete on end rings alone)
    extra_in_key = sum(1 for v in sr_full_map.values() if any(x[2] > 0 for x in v))

    # Build rule-projection matrices:
    # M1: S_key x R_full_key (entry = sum of weights of matching rules)
    s_list = sorted(s_keys, key=str)
    rf_list = sorted(r_full_keys, key=str)
    ro_list = sorted(r_only_keys, key=str)
    s_idx = {k: i for i, k in enumerate(s_list)}
    rf_idx = {k: j for j, k in enumerate(rf_list)}
    ro_idx = {k: j for j, k in enumerate(ro_list)}

    M_full = np.zeros((len(s_list), len(rf_list)), dtype=np.float64)
    M_only = np.zeros((len(s_list), len(ro_list)), dtype=np.float64)
    for r in rules:
        hinge, s_out, r_only, _ = decompose_rule_41(r)
        sk = (tuple(sorted(hinge.items())), tuple(sorted(s_out.items())))
        rfk = (tuple(sorted(hinge.items())), tuple(sorted(r_only.items())))
        rok = tuple(sorted(r_only.items()))
        M_full[s_idx[sk], rf_idx[rfk]] += r["w"]
        M_only[s_idx[sk], ro_idx[rok]] += r["w"]

    def mat_stats(M):
        if M.size == 0 or np.all(M == 0):
            return dict(shape=list(M.shape), nnz=0, rank=0, rank90=0, rank99=0)
        rk = int(np.linalg.matrix_rank(M))
        sv = np.linalg.svd(M, compute_uv=False)
        e = np.cumsum(sv ** 2) / (sv ** 2).sum()
        return dict(
            shape=list(M.shape),
            nnz=int((M != 0).sum()),
            rank=rk,
            rank90=int((e < 0.90).sum() + 1),
            rank99=int((e < 0.99).sum() + 1),
        )

    return dict(
        total_rules=len(rules),
        pure_end_ring_rules=pure,
        extra_2ball_rules=extra_cnt,
        pct_pure=round(100 * pure / len(rules), 2),
        unique_sender_conds=len(s_list),
        unique_receiver_full_conds=len(rf_list),
        unique_receiver_only_conds=len(ro_list),
        unique_SR_pairs=len(sr_full_map),
        SR_pairs_with_weight_conflict=amb_w,
        SR_pairs_with_same_weight_multi=multi_same_w,
        SR_pairs_with_extra_2ball_guard=extra_in_key,
        rule_matrix_S_vs_Rfull=mat_stats(M_full),
        rule_matrix_S_vs_Ronly=mat_stats(M_only),
    )


def exact_extra2ball_ambiguity(rules, n_random_per_deg=2000, n_per_part=10, seed=7):
    """For concrete (SenderRing, ReceiverRing) keys, compute EXACTLY across all Extra2Ball
    equivalence classes whether amount(H->T) is constant or varies with Extra2Ball.
    Also runs the stage0/alphabet_test.py style sampling check for comparison.
    """
    rng = random.Random(seed)
    by_hub = C.defaultdict(list)
    for r in rules:
        by_hub[r["hub"]].append(r)

    # Helper: convert part slots (which have T=2) into offset-based intervals for anchor T=0
    # At hub d, link = (sp_0, sp_1, ..., sp_{d-1}) where index 0 is Target T!
    # So slot j in part (where T=2) corresponds to link index (j - 2) % d!
    def part_matches_SR(r, d, link, rec_h0, rec_fans, rec_h1):
        # Check spokes against link (target at link[0])
        slots = r["slots"]
        for i in range(d):
            j = (2 + i) % d
            lo, hi = slots[j][0], slots[j][1]
            if not (lo <= link[i] <= hi):
                return False
        # Check T's receiver-ring conditions: h_0 = slots[2][2:4], h_1 = slots[3%d][2:4], fans(T) = slots[2][4]
        h0_lo, h0_hi = slots[2][2], slots[2][3]
        if not (h0_lo <= rec_h0 <= h0_hi):
            return False
        h1_lo, h1_hi = slots[3 % d][2], slots[3 % d][3]
        if not (h1_lo <= rec_h1 <= h1_hi):
            return False
        t_fans = slots[2][4]
        if any(f != FULL for f in t_fans):
            if len(t_fans) != len(rec_fans):
                return False
            for fv, (flo, fhi) in zip(rec_fans, t_fans):
                if not (flo <= fv <= fhi):
                    return False
        # Collect Extra2Ball conditions: (var_key, lo, hi)
        # Note: if a spoke o!=0 has non-wildcard fans, check len(fans) == npriv(link[o])
        extra_conds = []
        for i in range(d):
            j = (2 + i) % d
            # hat at slot j is h(i-1, i); already checked i=0 (h0) and i=1 (h1)
            if i not in (0, 1):
                lo, hi = slots[j][2], slots[j][3]
                if (lo, hi) != FULL:
                    extra_conds.append((("h", i), lo, hi))
            if i != 0:
                fans = slots[j][4]
                if any(f != FULL for f in fans):
                    if len(fans) != npriv(link[i]):
                        return False
                    for fi, (flo, fhi) in enumerate(fans):
                        if (flo, fhi) != FULL:
                            extra_conds.append((("f", i, fi), flo, fhi))
        return extra_conds

    def eval_SR_exact(d, link, rec_h0, rec_fans, rec_h1):
        """Returns (distinct_amounts_set, mean_amount, is_ambiguous, n_active_parts)."""
        active = []
        for r in by_hub.get(d, []):
            ec = part_matches_SR(r, d, link, rec_h0, rec_fans, rec_h1)
            if ec is not False:
                active.append((r["w"], ec))
        if not active:
            return {0}, 0.0, False, 0
        # Collect all Extra2Ball variables mentioned by active parts
        vars_map = C.defaultdict(list)
        for w, ec in active:
            for v, lo, hi in ec:
                vars_map[v].append((lo, hi))
        if not vars_map:
            tot = sum(w for w, _ in active)
            return {tot}, float(tot), False, len(active)
        # Partition each Extra2Ball variable's domain {5,6,7,8,9} into equivalence classes!
        var_list = sorted(vars_map.keys())
        classes_per_var = []
        for v in var_list:
            ts = vars_map[v]
            by_pat = C.defaultdict(list)
            for x in range(5, 10):
                pat = tuple(lo <= x <= hi for lo, hi in ts)
                by_pat[pat].append(x)
            classes_per_var.append([(xs[0], len(xs) / 5.0) for xs in by_pat.values()])

        amts = set()
        mean_val = 0.0
        for choice in itertools.product(*classes_per_var):
            asg = {v: rep for v, (rep, _) in zip(var_list, choice)}
            prob = 1.0
            for _, pr in choice:
                prob *= pr
            s = 0
            for w, ec in active:
                if all(lo <= asg[v] <= hi for v, lo, hi in ec):
                    s += w
            amts.add(s)
            mean_val += s * prob
        return amts, mean_val, (len(amts) > 1), len(active)

    # Generate concrete (SenderRing, ReceiverRing) keys:
    # (1) Random keys across d=5..8 (only nonzero/matching or all)
    # (2) Keys sampled inside every part's support (so SP/ST/N2 are thoroughly probed)
    rand_keys = []
    for d in (5, 6, 7, 8):
        for _ in range(n_random_per_deg):
            link = tuple(rng.randint(5, 9) for _ in range(d))
            rec_h0 = rng.randint(5, 9)
            rec_h1 = rng.randint(5, 9)
            rec_fans = tuple(rng.randint(5, 9) for _ in range(npriv(link[0])))
            rand_keys.append((d, link, rec_h0, rec_fans, rec_h1))

    part_keys = []
    for r in rules:
        d = r["hub"]
        slots = r["slots"]
        for _ in range(n_per_part):
            link = tuple(rng.randint(slots[(2 + i) % d][0], slots[(2 + i) % d][1]) for i in range(d))
            rec_h0 = rng.randint(slots[2][2], slots[2][3])
            rec_h1 = rng.randint(slots[3 % d][2], slots[3 % d][3])
            nf = npriv(link[0])
            tfans = slots[2][4]
            rec_fans = tuple(
                rng.randint(tfans[fi][0], tfans[fi][1]) if len(tfans) == nf else rng.randint(5, 9)
                for fi in range(nf)
            )
            part_keys.append((d, link, rec_h0, rec_fans, rec_h1))

    def summarize(keys):
        seen = set()
        n_total = 0
        n_nonzero = 0
        n_ambig = 0
        n_ambig_nonzero = 0
        for key in keys:
            if key in seen:
                continue
            seen.add(key)
            n_total += 1
            amts, mean_v, is_amb, n_act = eval_SR_exact(*key)
            if amts != {0}:
                n_nonzero += 1
            if is_amb:
                n_ambig += 1
                if amts != {0}:
                    n_ambig_nonzero += 1
        return dict(
            unique_SR_keys=n_total,
            nonzero_SR_keys=n_nonzero,
            ambiguous_keys=n_ambig,
            ambiguous_pct_all=round(100 * n_ambig / max(1, n_total), 2),
            ambiguous_pct_nonzero=round(100 * n_ambig_nonzero / max(1, n_nonzero), 2),
        )

    # Also do EXHAUSTIVE d=5 check on active/nonzero keys (5^5 = 3125 links x 5^2..5^5 rec)
    # Specifically for d=5 with T in {6,7,8,9} (since T=5 receives 0 in all RSST/854/588 rules!)
    # Actually check ALL 3125 links x 25 (h0,h1) for T=5..9? No: fans(T) only exists up to 3!
    # At d=5, only rules with hub=5 matter, so check which ReceiverRing vars are even read at d=5!
    d5_parts = by_hub.get(5, [])
    d5_s_classes = C.defaultdict(list)
    for link in itertools.product(range(5, 10), repeat=5):
        # equivalence pattern of link wrt d=5 parts' spoke conditions
        pat = tuple(
            all(p["slots"][(2 + i) % 5][0] <= link[i] <= p["slots"][(2 + i) % 5][1] for i in range(5))
            for p in d5_parts
        )
        d5_s_classes[pat].append(link)
    d5_exact = dict(sender_link_classes=len(d5_s_classes), total_cells=0, nonzero_cells=0, ambig_cells=0)
    # Evaluate across each sender link class x all (h0, f0, f1, f2, h1) Equivalence Classes!
    for pat, links in d5_s_classes.items():
        if not any(pat):
            continue
        rep_link = links[0]
        nf = npriv(rep_link[0])
        # All 5^(2+nf) receiver combinations at d=5 (at most 5^5 = 3125)
        for rec in itertools.product(range(5, 10), repeat=2 + nf):
            rec_h0, rec_fans, rec_h1 = rec[0], rec[1:1 + nf], rec[-1]
            amts, _, is_amb, _ = eval_SR_exact(5, rep_link, rec_h0, rec_fans, rec_h1)
            wt = len(links)
            d5_exact["total_cells"] += wt
            if amts != {0}:
                d5_exact["nonzero_cells"] += wt
            if is_amb:
                d5_exact["ambig_cells"] += wt

    # Matrix rank of concrete TABLE[SenderRing, ReceiverRing] on stratified keys:
    # Group by hinge (d, T, L1, R1) AND also build combined matrix over observed (SenderRing, ReceiverRing)
    # Wait: for a fixed hinge (d, T, L1, R1), SenderOuter varies over outer spokes, ReceiverOnly varies over (h0, fans(T), h1).
    # What is the rank of E[amount | SenderOuter, ReceiverOnly] across active hinges, AND of the full matrix?
    # Also compute exact Sender-type x Receiver-type equivalence classes on d=5, and on sampled keys!
    by_hinge = C.defaultdict(list)
    for key in set(rand_keys + part_keys):
        d, link, h0, fans, h1 = key
        hinge = (d, link[0], link[-1], link[1])
        s_outer = link[2:-1]
        r_only = (h0, fans, h1)
        by_hinge[hinge].append((s_outer, r_only, key))

    # Build hinge-level matrices using Cartesian product of observed s_outer and r_only per hinge!
    hinge_ranks = []
    tot_hinge_rank = 0
    tot_hinge_rows = 0
    tot_hinge_cols = 0
    for hinge, items in sorted(by_hinge.items()):
        d = hinge[0]
        s_outs = sorted({it[0] for it in items})
        r_onlys = sorted({it[1] for it in items})
        if not s_outs or not r_onlys:
            continue
        M = np.zeros((len(s_outs), len(r_onlys)), dtype=np.float64)
        for i, so in enumerate(s_outs):
            link = (hinge[1], hinge[3]) + so + (hinge[2],)
            for j, (h0, fans, h1) in enumerate(r_onlys):
                _, mean_v, _, _ = eval_SR_exact(d, link, h0, fans, h1)
                M[i, j] = mean_v
        if np.all(M == 0):
            continue
        rk = int(np.linalg.matrix_rank(M))
        n_distinct_rows = len({tuple(np.round(row, 6)) for row in M})
        n_distinct_cols = len({tuple(np.round(M[:, j], 6)) for j in range(M.shape[1])})
        tot_hinge_rank += rk
        tot_hinge_rows += n_distinct_rows
        tot_hinge_cols += n_distinct_cols
        hinge_ranks.append((hinge, list(M.shape), rk, n_distinct_rows, n_distinct_cols))

    # Also build exact d=5 hinge matrices (exhaustive over ALL 5^(d-3) = 25 outer spokes and all receiver rings!)
    d5_hinge_rank_sum = 0
    d5_hinge_details = []
    for T_deg in range(5, 10):
        nf = npriv(T_deg)
        r_all = list(itertools.product(range(5, 10), repeat=2 + nf))
        for L1, R1 in itertools.product(range(5, 10), repeat=2):
            s_all = list(itertools.product(range(5, 10), repeat=2))  # spokes o=2, 3
            M = np.zeros((len(s_all), len(r_all)), dtype=np.float64)
            for i, (s2, s3) in enumerate(s_all):
                link = (T_deg, R1, s2, s3, L1)
                for j, rec in enumerate(r_all):
                    h0, fans, h1 = rec[0], rec[1:1 + nf], rec[-1]
                    _, mv, _, _ = eval_SR_exact(5, link, h0, fans, h1)
                    M[i, j] = mv
            if np.any(M != 0):
                rk = int(np.linalg.matrix_rank(M))
                d_rows = len({tuple(np.round(row, 6)) for row in M})
                d_cols = len({tuple(np.round(M[:, j], 6)) for j in range(M.shape[1])})
                d5_hinge_rank_sum += rk
                d5_hinge_details.append(((5, T_deg, L1, R1), list(M.shape), rk, d_rows, d_cols))

    # Also build full global SenderRing (d, link) x ReceiverRing (T, d, L1, h0, fans, h1, R1)
    # No: Wait! On global (d, link) x (h0, fans(T), h1) WITHOUT repeating hinge in Receiver,
    # Wait: Receiver's 1st-ring IS (T, d, L1, h0, fans(T), h1, R1) -> block-diagonal across hinges!
    # So total rank across ALL hinges = sum of hinge ranks!
    # What if ReceiverType forgets (d, L1, R1) and only uses Receiver's own (T, h0, fans(T), h1)?
    # Check both!

    return dict(
        random_keys=summarize(rand_keys),
        part_support_keys=summarize(part_keys),
        d5_exhaustive=d5_exact,
        d5_exhaustive_hinges=dict(
            active_hinges=len(d5_hinge_details),
            sum_of_ranks=d5_hinge_rank_sum,
            top_hinges=[dict(hinge=str(h), shape=sh, rank=rk, sender_types=dr, receiver_types=dc)
                        for h, sh, rk, dr, dc in sorted(d5_hinge_details, key=lambda x: -x[2])[:8]],
        ),
        sampled_hinge_blocks=dict(
            active_hinges=len(hinge_ranks),
            sum_of_ranks=tot_hinge_rank,
            sum_distinct_sender_types=tot_hinge_rows,
            sum_distinct_receiver_types=tot_hinge_cols,
        ),
    )


def main():
    datasets = [
        ("RSST_71", load_rsst_71()),
        ("Outside_854", load_outside_854()),
        ("Outside_588", load_outside_588()),
    ]
    out = {}
    for name, rules in datasets:
        print(f"\n==================== {name} ({len(rules)} parts) ====================")
        rl = rule_level_analysis(name, rules)
        print("  Rule-level decomposition:", json.dumps(rl, indent=2))
        ex = exact_extra2ball_ambiguity(rules, n_random_per_deg=1500, n_per_part=10, seed=7)
        print("  Exact 2-ball end-ring test:", json.dumps(ex, indent=2))
        out[name] = dict(rule_level=rl, concrete_2ball=ex)

    out_path = os.path.join(HERE, "step2_results.json")
    json.dump(out, open(out_path, "w"), indent=2)
    print("\nSaved:", out_path)


if __name__ == "__main__":
    main()
