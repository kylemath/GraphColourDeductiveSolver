#!/usr/bin/env python3
"""15-second diagnostic:
1) Check exact d=9..14 blockers for remaining 6->9+ (a,b) headroom!
2) Check the exact charge of v_2, v_5, v_6 in the dodge shell of [5,5,6,5,7,6,6] under pumped_678_to_9plus_ckpt!
"""
import json, sys
from pathlib import Path
REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = Path(__file__).resolve().parent
sys.path.insert(0, str(F1)); sys.path.insert(0, str(REPO / "referee_kit"))
import solve_signed_b2_r14_lp as lp, prong2a_crush_70_deg89_d7 as p2a

def main():
    o = lp.FastExactOracle(OUT / "unified_pured_r14_bank_alldeg.txt")
    ckpt = json.load(open(OUT / "pumped_678_to_9plus_ckpt.json"))
    sc = [(bool(x[0]), int(x[1]), int(x[2]), [(str(k), [int(z) for z in v]) for k, v in x[3]]) for x in ckpt["final_schemas"]]
    _, rls = lp.build_int_rules_from_weights([(a,n,1,c) for a,n,_,c in sc], [w/10.0 for _,_,w,_ in sc], 10)
    cp5, m5g, _ = lp.compute_exact_cp5_fast(rls, 10)
    words = lp.gen_words_from_cp5(cp5, m5g, 10, (9, 10, 11, 12, 13, 14))

    print("=== 1. BLOCKING d=9..14 WORDS FOR REMAINING 6->9+ HEADROOM ===", flush=True)
    for a, b in [(7,7), (6,7), (5,7), (6,8), (5,8), (5,9), (6,9)]:
        cand = (a==b, 6, 1, [(".sp",[1,a,a]),(".sp",[2,9,9]),(".sp",[3,b,b])])
        _, rls_t = lp.build_int_rules_from_weights([(x[0],x[1],1,x[3]) for x in sc+[cand]], [x[2]/10.0 for x in sc+[cand]], 10)
        _, m5t, _ = lp.compute_exact_cp5_fast(rls_t, 10)
        aff = []
        for dh in (9,10,11,12,13,14):
            for w in words[dh]:
                if any(w[i]==6 and ((w[(i-1)%dh]==a and w[(i+1)%dh]==b) or (w[(i-1)%dh]==b and w[(i+1)%dh]==a)) for i in range(dh)):
                    aff.append((dh, list(w)))
        op = p2a.eval_word_subset_fast(o, rls_t, 10, aff, q_shift=0)
        ex = [(x["d"], x["link"]) for x in op[:4]]
        print(f"  6->9+ ({a},{b}): m5g={m5t}/6, aff={len(aff):4d}, blocking={len(op):3d} ex={ex}", flush=True)

    print("\n=== 2. EXACT max_q OF d=6 NEIGHBORS IN [5,5,6,5,7,6,6] DODGE SHELL ===", flush=True)
    # Dodge shell had 101=9, 102=9, 103=8, 105=9, 106=9, 215=8
    # v_2 = [5, 7, 5, 9, x, 9] for x in 5..9; v_6 = [5, 7, 6, 9, x, 9] for x in 5..9; v_5 = [6, 7, 7, y, 8, 9]
    test_d6 = []
    for x in (5, 6, 7, 8, 9):
        test_d6.append((6, [5, 5, 7, 9, x, 9]))
        test_d6.append((6, [5, 6, 7, 9, x, 9]))
        test_d6.append((6, [6, 7, 7, x, 8, 9]))
    # Canonicalize
    def can(lk):
        t = tuple(lk); d = len(t)
        return list(min([t[k:]+t[:k] for k in range(d)] + [t[::-1][k:]+t[::-1][:k] for k in range(d)]))
    uniq = sorted({tuple(can(w)) for _, w in test_d6})
    for qs in (0, 1, 2, 3, 5):
        op = p2a.eval_word_subset_fast(o, rls, 10, [(6, list(w)) for w in uniq], q_shift=qs)
        if qs == 1:
            tight_set = {tuple(x["link"]) for x in op}
            print(f"  Of {len(uniq)} dodge d=6 words, STILL TIGHT (q>=0): {len(tight_set)}:", flush=True)
            for w in sorted(tight_set):
                print(f"    TIGHT d=6: {list(w)}", flush=True)

if __name__ == "__main__":
    main()
