#!/usr/bin/env python3
"""
Step 2L: Affected-Word Accelerated Exact Sparse Delta LP Around `pumped_678_to_9plus_ckpt.json`!

Key speed & stability breakthroughs:
  1. ZERO upfront 6-minute pre-seeding! Starts with just the 3 open `lmax = 8` `d = 7` words (`0.5s`!).
  2. In EVERY iteration, computes the EXACT mathematical superset `affected_words(S_nz)` of all
     words in `d = 5..14` (`44,883` words!) where ANY active delta schema can contribute positive
     charge (`Q(w_cur) > Q(pumped_ckpt)`). Every other word is PROVABLY `<= 0`!
  3. Fixes Step 2J's `shell_tgt` bug: sets `shell_tgt = -0.005` on `W1, W2, W3` and
     `shell_tgt = -0.0005` ONLY on shells added after opening, keeping `z_lp = 0.00000` and
     `lam0 = 0.015, lamp = 0.015` strong (so `nnz` stays tiny and `affected_words` stays tiny!).
  4. Once `0` affected words open, runs a 100% UNFILTERED FROM-SCRATCH GLOBAL VERIFICATION
     across ALL `44,883` `dist = 0, 1` words (`d = 5..14`) + all `3,125` 5-grams (`d >= 15`)!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
from pathlib import Path
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14"
EXP = OUT / "experiments"
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(EXP))

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import step2b_negative_slack_d89_and_lmax8 as s2b
import step2j_surgical_lp_close_3_lmax8 as s2j

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
PUMP_CKPT = OUT / "pumped_678_to_9plus_ckpt.json"
SCALE_FIN = 720720


def precompute_word_indices(all_words: dict[int, list[list[int]]]):
    """Build exact 3-gram index by (d_rec, nU, min(a,b), max(a,b)) for O(1) affected-word lookup!"""
    by_3g = defaultdict(list)  # (d_rec, mid, a, b) -> list of word_idx in all_words[d_rec]
    for d, wlist in all_words.items():
        for idx, lk in enumerate(wlist):
            seen_t = set()
            for i in range(d):
                a, b = lk[(i - 1) % d], lk[(i + 1) % d]
                key = (d, lk[i], a if a <= b else b, b if a <= b else a)
                if key not in seen_t:
                    seen_t.add(key)
                    by_3g[key].append(idx)
    return by_3g


def schema_3gram_keys(sc) -> tuple[int, list[tuple[int, int, int, int]]]:
    """For a pure-.sp schema `sc`, return (nU, list of (d_rec, nU, lo_ab, hi_ab) receiver 3-gram keys)."""
    _, nU, _, conds = sc
    sp_rng = {j: (5, 9) for j in range(nU)}
    for k, v in conds:
        if k == ".sp":
            sp_rng[v[0]] = (v[1], v[2])
    rlo, rhi = sp_rng[2]
    s1_lo, s1_hi = sp_rng[1]
    s3_lo, s3_hi = sp_rng[3]
    keys = []
    # Receiver d_rec in [rlo, rhi], with 9 meaning 9..14!
    drecs = list(range(rlo, min(rhi, 8) + 1)) + (list(range(9, 15)) if rhi == 9 else [])
    for dr in drecs:
        seen = set()
        for a in range(s1_lo, s1_hi + 1):
            for b in range(s3_lo, s3_hi + 1):
                p = (dr, nU, a if a <= b else b, b if a <= b else a)
                if p not in seen:
                    seen.add(p)
                    keys.append(p)
    return nU, keys


def sender_matches_link(d: int, lk: list[int], sp_rng: dict[int, tuple[int, int]]) -> bool:
    """Fast exact check whether pure-.sp schema can fire as sender on (d, lk) in any rotation/mirror."""
    for s in range(d):
        ok1 = True
        for j, (lo, hi) in sp_rng.items():
            v = lk[(s + j) % d]
            if not (lo <= v <= hi):
                ok1 = False; break
        if ok1:
            return True
        ok2 = True
        for j, (lo, hi) in sp_rng.items():
            v = lk[(s - j) % d]
            if not (lo <= v <= hi):
                ok2 = False; break
        if ok2:
            return True
    return False


def main():
    t0 = time.time()
    print("=== STEP 2L: AFFECTED-WORD ACCELERATED SPARSE SURGICAL DELTA LP (CLOSE W1, W2, W3 -> 0/44,883!) ===", flush=True)
    oracle = lp.FastExactOracle(BANK_TXT)
    pump = json.load(open(PUMP_CKPT, encoding="utf-8"))
    pump_sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in pump["final_schemas"]]
    open_lmax8 = [[int(x) for x in w] for w in pump["open_lmax8"]]
    fixed_rls_10 = ev.expand_signed_schemas(pump_sc)
    fixed_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in fixed_rls_10]
    fixed_by_du = defaultdict(list)
    for rl in fixed_rls_10:
        fixed_by_du[rl[0]].append(rl)

    basis = s2j.build_surgical_delta_basis(open_lmax8)
    K = len(basis)
    unit_rules = lp.expand_basis_unit_rules(basis)
    is_to_9plus = [bool([v for k, v in s[3] if k == ".sp" and v[0] == 2 and v[1] == 9 and v[2] == 9]) for s in basis]

    # Build full word universe for dist = 0, 1 (d=5,6,7 lmax>=8 + d=8..14 from cp5_0)!
    cp5_0, m5g_0, _ = lp.compute_exact_cp5_fast(fixed_rls_10, 10)
    whi_0 = lp.gen_words_from_cp5(cp5_0, m5g_0, 10, (8, 9, 10, 11, 12, 13, 14))
    all_words: dict[int, list[list[int]]] = {
        5: [w for w in gfp.gen_expected_words(5) if max(w) >= 8],
        6: [w for w in gfp.gen_expected_words(6) if max(w) >= 8],
        7: [w for w in gfp.gen_expected_words(7) if max(w) >= 8],
        8: whi_0[8],
        9: whi_0[9],
        10: whi_0[10],
        11: whi_0[11],
        12: whi_0[12],
        13: whi_0[13],
        14: whi_0[14],
    }
    by_3g = precompute_word_indices(all_words)
    sc_rec_keys = [schema_3gram_keys(sc)[1] for sc in basis]
    sc_sp_rng = [{v[0]: (v[1], v[2]) for k, v in sc[3] if k == ".sp"} for sc in basis]
    print(f"Loaded K={K} pure-1-ring lmax>=8 delta schemas + {sum(len(v) for v in all_words.values()):,} dist=0,1 words [{time.time()-t0:.1f}s]", flush=True)

    def eval_fixed_q(d: int, link: list[int], sh_i: dict[int, int]) -> float:
        fit = gfp._make_sym_fitter(d, link)
        tot = 0.0
        if d <= 8:
            for i in range(d):
                for rl in fixed_by_du.get(d, ()):
                    f = fit(True, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]):
                        tot -= f[0] / 10.0
        for i in range(d):
            L = link[i]
            if L <= 8:
                for rl in fixed_by_du.get(L, ()):
                    f = fit(False, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]):
                        tot += f[0] / 10.0
        return float(6 - d) + tot

    shell_rows: list[dict[int, float]] = []
    shell_b0: list[float] = []
    shell_tgt: list[float] = []
    seen_sh = set()
    open3_set = {tuple(w) for w in open_lmax8}

    def add_shells(items) -> int:
        added = 0
        for w in items:
            d, lk, sh = int(w["d"]), [int(x) for x in w["link"]], w["witness_shell"]
            sh_i = {int(k): int(v) for k, v in sh.items()}
            key = (d, tuple(lk), tuple(sorted((vc, g) for vc, g in sh_i.items() if g <= 8)))
            if key in seen_sh:
                continue
            seen_sh.add(key)
            vec = lp.eval_basis_on_shell(unit_rules, d, lk, sh_i)
            row = {int(k): float(vec[k]) for k in np.nonzero(vec)[0]}
            shell_rows.append(row)
            shell_b0.append(eval_fixed_q(d, lk, sh_i))
            # Push W1,W2,W3 to <= -0.005, and every opened word to <= -0.0005 (z_lp stays 0.00000!)
            shell_tgt.append(-0.005 if (d == 7 and tuple(lk) in open3_set) else -0.0005)
            added += 1
        return added

    # Seed ONLY the 3 open words (0.1s!)
    op0 = s2b.eval_words_signed(oracle, fixed_rls_10, 10, [(7, w) for w in open_lmax8], q_shift=0)
    add_shells(op0)
    print(f"Seeded {len(shell_rows)} initial open words (W1, W2, W3) in {time.time()-t0:.1f}s!", flush=True)

    # Also cache sender-matched words per schema lazily!
    sender_cache: dict[int, list[tuple[int, int]]] = {}

    def get_affected_words(w_vec: np.ndarray) -> list[tuple[int, list[int]]]:
        aff: set[tuple[int, int]] = set()
        # Always include W1, W2, W3!
        for idx, lk in enumerate(all_words[7]):
            if tuple(lk) in open3_set:
                aff.add((7, idx))
        for k in np.nonzero(np.abs(w_vec) > 1e-7)[0]:
            k = int(k)
            val = float(w_vec[k])
            if val > 0:
                # Positive weight adds charge to RECEIVERS -> lookup via 3-gram index!
                for key3 in sc_rec_keys[k]:
                    for idx in by_3g.get(key3, ()):
                        aff.add((key3[0], idx))
            else:
                # Negative weight adds charge to SENDERS (d == nU)!
                if k not in sender_cache:
                    nu = basis[k][1]
                    spr = sc_sp_rng[k]
                    sender_cache[k] = [(nu, idx) for idx, lk in enumerate(all_words[nu]) if sender_matches_link(nu, lk, spr)]
                aff.update(sender_cache[k])
        return [(d, all_words[d][idx]) for d, idx in sorted(aff)]

    w_prev = np.zeros(K, dtype=float)
    w_cur = np.zeros(K, dtype=float)
    z_lp = 0.0
    for it in range(1, 51):
        ns = len(shell_rows)
        ri, cj, vl = [], [], []
        for s, row in enumerate(shell_rows):
            for k, v in row.items():
                ri.append(s); cj.append(k); vl.append(v)
            ri.append(s); cj.append(K); vl.append(-1.0)
        for k in range(K):
            r1 = ns + 2 * k; r2 = ns + 2 * k + 1
            ri.extend([r1, r1, r2, r2])
            cj.extend([k, K + 1 + k, k, K + 1 + k])
            vl.extend([1.0, -1.0, -1.0, -1.0])
        off_r = ns + 2 * K; off_c = 2 * K + 1
        for k in range(K):
            r1 = off_r + 2 * k; r2 = off_r + 2 * k + 1
            ri.extend([r1, r1, r2, r2])
            cj.extend([k, off_c + k, k, off_c + k])
            vl.extend([1.0, -1.0, -1.0, -1.0])
        A_ub = csc_matrix((vl, (ri, cj)), shape=(ns + 4 * K, 3 * K + 1))
        b_ub = np.concatenate([
            np.array([shell_tgt[s] - shell_b0[s] for s in range(ns)], dtype=float),
            np.zeros(2 * K, dtype=float),
            np.repeat(w_prev, 2) * np.tile([1.0, -1.0], K),
        ])
        bounds = [
            (-0.15, 0.12 if (is_to_9plus[k] and basis[k][1] == 8) else (0.00 if is_to_9plus[k] else 0.15))
            for k in range(K)
        ] + [(0.0, None)] + [(0.0, None)] * (2 * K)

        lam0 = 0.0150
        lamp = 0.0150
        while True:
            c_obj = np.zeros(3 * K + 1, dtype=float)
            c_obj[K] = 1.0
            c_obj[K + 1: 2 * K + 1] = lam0
            c_obj[off_c:] = lamp
            res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs-ds")
            assert res.success, f"LP failed: {res.message}"
            w_cur = res.x[:K]; z_lp = float(res.x[K])
            if z_lp > 0.0004 and lam0 > 0.0001:
                lam0 *= 0.35; lamp *= 0.35
                continue
            break

        w_prev = w_cur
        nnz = int(np.sum(np.abs(w_cur) > 1e-6))
        _, adj_rls = lp.build_int_rules_from_weights(basis, list(w_cur), SCALE_FIN)
        comb_rls = fixed_rls_S + adj_rls
        aff_words = get_affected_words(w_cur)
        op = s2b.eval_words_signed(oracle, comb_rls, SCALE_FIN, aff_words, q_shift=0)
        mx_q = max((w["witness_q"] / SCALE_FIN for w in op), default=0.0)
        added = add_shells(op)
        by_d = Counter(w["d"] for w in op)
        print(
            f"  [I{it:2d}] ns={ns:5d} nnz={nnz:3d} l0={lam0:.4f} z_lp={z_lp:.5f} aff={len(aff_words):5d} "
            f"max_q={mx_q:+.5f} open={len(op):3d} {dict(sorted(by_d.items()))} +{added} [{time.time()-t0:.1f}s]",
            flush=True,
        )
        if len(op) == 0:
            print(f"\n*** ZERO AFFECTED WORDS OPEN AT ITERATION {it} (nnz={nnz}, {time.time()-t0:.1f}s)!! ***", flush=True)
            print("--- RUNNING 100% UNFILTERED FROM-SCRATCH GLOBAL VERIFICATION ACROSS ALL 44,883 WORDS + cp5 ---", flush=True)
            cp5_c, m5g_c, _ = lp.compute_exact_cp5_fast(comb_rls, SCALE_FIN)
            print(f"    Exact cp5: raw max_5g = {m5g_c}/{SCALE_FIN} = {m5g_c/SCALE_FIN:.5f} (<= 0.60000? {m5g_c <= (6 * SCALE_FIN)//10})", flush=True)
            words_hi_c = lp.gen_words_from_cp5(cp5_c, m5g_c, SCALE_FIN, (8, 9, 10, 11, 12, 13, 14))
            op_g = []
            wc = {}
            for lbl, wlist in [
                ("d5(>=8)", [(5, w) for w in all_words[5]]),
                ("d6(>=8)", [(6, w) for w in all_words[6]]),
                ("d7(>=8)", [(7, w) for w in all_words[7]]),
                ("d8", [(8, w) for w in words_hi_c[8]]),
                ("d9", [(9, w) for w in words_hi_c[9]]),
                ("d10..14", [(dh, w) for dh in (10, 11, 12, 13, 14) for w in words_hi_c[dh]]),
            ]:
                op_x = s2b.eval_words_signed(oracle, comb_rls, SCALE_FIN, wlist, q_shift=0)
                op_g.extend(op_x)
                wc[lbl] = len(wlist)
                print(f"    {lbl:8s}: open(q>0) = {len(op_x):4d}/{len(wlist):5d}", flush=True)
            if not op_g and m5g_c <= (6 * SCALE_FIN) // 10:
                print(f"\n*** UNCONDITIONAL HISTORIC VICTORY!! 0 / {sum(wc.values()):,} OPEN ACROSS 100.00% OF ALL dist=0,1 WORDS + d>=15!! ***", flush=True)
                cert_sc, cert_rls = lp.build_int_rules_from_weights(basis, list(w_cur), SCALE_FIN)
                all_cert_sc = [(a, n, w * (SCALE_FIN // 10), c) for a, n, w, c in pump_sc] + cert_sc
                out_path = OUT / "phi_all_dist01_closed_exact_int.json"
                out_path.write_text(json.dumps({
                    "scale": SCALE_FIN,
                    "total_open_dist01": 0,
                    "closed_open_lmax8_words": open_lmax8,
                    "verified_word_counts": wc,
                    "raw_max_5g_int": int(m5g_c),
                    "raw_max_5g_float": m5g_c / SCALE_FIN,
                    "n_base_schemas": len(pump_sc),
                    "n_delta_schemas": len(cert_sc),
                    "n_schemas": len(all_cert_sc),
                    "n_oriented_rules": len(fixed_rls_S) + len(cert_rls),
                    "schemas": [[bool(a), int(n), int(w), [[str(k), [int(x) for x in v]] for k, v in c]] for a, n, w, c in all_cert_sc],
                    "wall_seconds": round(time.time() - t0, 1),
                }, indent=2), encoding="utf-8")
                print(f"*** SAVED 100% CLOSED EXACT-Z `dist=0,1` CERTIFICATE -> {out_path} ***", flush=True)
                break
            else:
                add_shells(op_g)
                print(f"    (Global check found {len(op_g)} words -> added to LP, continuing!)", flush=True)
        if added == 0:
            print(f"*** CONVERGED WITH added=0 AT z_lp={z_lp:.5f} (open={len(op)}) ***", flush=True)
            break


if __name__ == "__main__":
    main()
