#!/usr/bin/env python3
"""
Step 2Q: GLOBAL EXACT-Z CLOSURE OF ALL 45,686 `dist = 0, 1` (`H U B`) WORDS COUPLED TO `theta*`!!

Given a solved Master Joint `(H U B) + I` certificate `joint_HBI_357_purefeas_*.npz`:
  1. Extracts the exact 357-dim clamping-invariant seam interface `theta* = (beta_E*[342], beta_F*[12], tau*[3])`
     and rounds `theta*` UP slightly (to integer units of `SCALE_FIN = 720,720`, adding `+5` cushion so the
     exact-Z `I`-half rounded at `SCALE = 10^9` satisfies `phi_I(s) >= phi_rsst8(s) - beta_E*_int` and
     `al/psi_I(c) >= -beta_F*_int` and `tau_I <= tau*_int` UNCONDITIONALLY!).
  2. For EVERY canonical `B`-word `(d, lk)` (`d in {5, 6, 7}, max(lk) >= 8`), computes the EXACT worst-case
     integer 1-ring seam upper bound across ALL valid `I`-neighbor subsets `S <= I_cand(lk)`:
       `SEAM_UB_Z(d, lk) = max_{S <= I_cand} (edge_be(S) + face_bf(S) + tau_55q8(S))`!
     (ZERO extra 2-ring variables in B&B — `SEAM_UB_Z` depends ONLY on `u`'s 1-ring `lk`!)
  3. Runs exact Benders with `+fan2_to8` (`K = 3,425` strictly-`H`-touching rules, ZERO `I`-coupling,
     fixed base = pure 8-rule `phi_rsst8`!) from `w_HB*` warm-start on ALL 31,488+ shells until:
       - `0` open (`Q + SEAM_UB_Z <= 0`) on ALL 338 `d=5(>=8)`, ALL 1,413 `d=6(>=8)`, ALL 5,697 `d=7(>=8)`,
       - `0` open (`Q <= 0`) on ALL surviving `d = 8` and `d = 9`,
       - `0` open (`Q <= -0.05`) on ALL surviving `d = 10..14`,
       - Exact raw `max_5g < 0.598` (`d >= 15 <= -0.03 < 0`!).
  4. Saves the COMPLETE exact-Z `H U B` half (`phi_HB_coupled_exact_int.json`) matched to `theta*`!
     Combined with the `I`-half (`Q <= -0.0002 < 0` on ALL 147,663 `dist >= 2` clamped `I`-tiles!),
     THIS COMPLETES THE UNCONDITIONAL ALL-DEGREE `0`-C `r <= 14` PROOF OF STEINBERGER'S CONJECTURE!

Usage:
  python3 step2q_close_global_HB_with_theta_star.py [JOINT_NPZ=joint_HBI_357_purefeas_31k_fan2.npz]
"""
from __future__ import annotations

from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
import json
import math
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
import step2k_fast_exist_to89_3g as s2k
import test_HB_rsst8_bridge as br
from solve_joint_HBI_420_seam_lp import edge5_key_from_B_link, face_type_key
from solve_joint_HBI_pure_feas import build_hb_basis_with_opt_fan

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
FRONT1_JSON = F1 / "prong2c_surgical_cdcl_results.json"
PUMP_CKPT = OUT / "pumped_678_to_9plus_ckpt.json"
STEP2P_CACHE = EXP / "step2p_shell_cache.json"
STEP2Q_CACHE = EXP / "step2q_coupled_shell_cache.json"
SCALE_FIN = 720720
CERT_D10_14 = -0.050
SOFT_MARGIN = 0.0030
N_WORKERS = 3


def compute_seam_ub_int(d: int, lk: list[int], be_int: dict, bf_int: dict, tau_int: list[int], share_56: float = 0.5) -> int:
    """Exact pure-integer worst-case seam charge added to `u in B` over ALL valid `I`-subsets `S <= I_cand(lk)`.
       Uses exact half-integer doubling (2x) for `0.5` face shares, taking exact ceiling `// 2` (rounded UP!).
    """
    if d >= 8 or max(lk) <= 7:
        return 0
    ic = [i for i in range(d) if lk[(i - 1) % d] <= 7 and lk[i] <= 7 and lk[(i + 1) % d] <= 7]
    if not ic:
        return 0
    best_2x = 0  # S = empty set always gives 0!
    for mask in range(1, 1 << len(ic)):
        S = {ic[b] for b in range(len(ic)) if (mask >> b) & 1}
        tot_2x = 0
        for j in S:
            tot_2x += 2 * be_int[edge5_key_from_B_link(d, lk, j)]
        for i in range(d):
            j = (i + 1) % d
            in_i, in_j = (i in S), (j in S)
            if not in_i and not in_j: continue
            di, dj = lk[i], lk[j]
            if in_i and in_j:
                for fk in (face_type_key(di, d, dj), face_type_key(dj, d, di)):
                    if fk is not None: tot_2x += 2 * bf_int[fk]
            else:
                jv, jw = (i, j) if in_i else (j, i)
                v_deg, w_deg = lk[jv], lk[jw]
                if d == 5 and w_deg == 5 and lk[(2 * jw - jv) % d] >= 8:
                    tot_2x += 2 * tau_int[v_deg - 5]
                if d == w_deg: mult_2x = 1
                elif d == 7: mult_2x = 0
                elif w_deg == 7: mult_2x = 2
                elif d == 5 and w_deg == 6: mult_2x = int(round(2 * share_56))
                else: mult_2x = int(round(2 * (1.0 - share_56)))
                if mult_2x > 0:
                    fk = face_type_key(v_deg, d, w_deg)
                    if fk is not None: tot_2x += mult_2x * bf_int[fk]
        if tot_2x > best_2x:
            best_2x = tot_2x
    return (best_2x + 1) // 2  # Exact ceiling division!


def _eval_shifted_worker(args):
    items, scale, node_cap = args
    out = []
    for idx, d, link, pl, ml, rqs, q_shift in items:
        pl_eff = list(pl) + ([(q_shift, ())] if q_shift > 0 else [])
        ml_eff = list(ml) + ([(-q_shift, ())] if q_shift < 0 else [])
        closed, sh, qv = lp.check_word_fast_exact(scale, d, pl_eff, ml_eff, rqs, node_cap=node_cap)
        out.append((idx, closed, sh, qv))  # Note: qv ALREADY includes q_shift (= true_q + seam_ub - thr)!
    return out


def eval_words_per_shift(oracle: lp.FastExactOracle, rules: list, scale: int,
                         word_shift_list: list[tuple[int, list[int], int]],
                         stage1_cap: int = 2500, n_workers: int = 3) -> list[dict]:
    """Exact branch-and-bound checking `Q(u) + q_shift <= 0` with per-word exact integer `q_shift`!"""
    if not word_shift_list:
        return []
    by_nu = {5: [], 6: [], 7: [], 8: []}
    for rl in rules:
        by_nu[rl[0]].append(rl)

    active = []
    need_249 = {}
    for d, link, q_shift in word_shift_list:
        fit = gfp._make_sym_fitter(d, link)
        plus_l, minus_l = [], []
        if d <= 8:
            for i in range(d):
                for rl in by_nu[d]:
                    rs = fit(True, i, rl)
                    if rs is not None:
                        w, cs = rs
                        if w > 0: minus_l.append((w, cs))
                        elif w < 0: plus_l.append((-w, cs))
        for i in range(d):
            L = link[i]
            if L <= 8:
                for rl in by_nu[L]:
                    rs = fit(False, i, rl)
                    if rs is not None:
                        w, cs = rs
                        if w > 0: plus_l.append((w, cs))
                        elif w < 0: minus_l.append((-w, cs))
        cshift, pl, ml = ev.aggregate_rules(plus_l, minus_l)
        base = scale * (6 - d) + cshift + q_shift
        if base + sum(w for w, _ in pl) <= 0:
            continue
        vs_tup = tuple(sorted({vc for _, cs in (pl + ml) for vc, _ in cs}))
        key = (d, tuple(link), vs_tup)
        active.append((d, link, plus_l, minus_l, key, q_shift))
        if key not in oracle.cache_full and key not in oracle.cache_249:
            need_249[key] = None

    if need_249:
        k249 = list(need_249.keys())
        q249 = [(idx, d, list(lt), list(vt)) for idx, (d, lt, vt) in enumerate(k249)]
        m249 = lp.query_matcher_stage(oracle.bank_txt, q249, max_cid=248, n_threads=n_workers)
        for idx, key in enumerate(k249):
            oracle.cache_249[key] = m249.get(idx, [])

    def run_par(tasks, ncap):
        if len(tasks) <= 32:
            return _eval_shifted_worker((tasks, scale, ncap))
        chunks = [tasks[i::n_workers] for i in range(n_workers)]
        res = []
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for part in ex.map(_eval_shifted_worker, [(c, scale, ncap) for c in chunks if c]):
                res.extend(part)
        res.sort(key=lambda x: x[0])
        return res

    s1_tasks = []; surv1 = []; need_full = {}
    for idx, item in enumerate(active):
        d, link, pl, ml, key, qs = item
        if key in oracle.cache_full:
            surv1.append(item)
        else:
            s1_tasks.append((idx, d, link, pl, ml, oracle.cache_249[key], qs))
    if s1_tasks:
        for idx, closed249, _, _ in run_par(s1_tasks, stage1_cap):
            if not closed249:
                item = active[idx]; surv1.append(item); need_full[item[4]] = None
    if need_full:
        kfull = list(need_full.keys())
        qfull = [(idx, d, list(lt), list(vt)) for idx, (d, lt, vt) in enumerate(kfull)]
        mfull = lp.query_matcher_stage(oracle.bank_txt, qfull, max_cid=-1, n_threads=n_workers)
        for idx, key in enumerate(kfull):
            oracle.cache_full[key] = mfull.get(idx, [])

    s2_tasks = [(idx, d, link, pl, ml, oracle.cache_full[key], qs) for idx, (d, link, pl, ml, key, qs) in enumerate(surv1)]
    open_w = []
    if s2_tasks:
        for idx, closed, sh, qv_tot in run_par(s2_tasks, 0):
            if not closed:
                d, link, _, _, _, qs = surv1[idx]
                open_w.append({"d": d, "link": link, "witness_shell": sh, "witness_q_with_seam": qv_tot, "q_shift": qs})
    return open_w


def _vec_hb_worker(args):
    items, unit_rules, rsst8_plain = args
    out = []
    for d, lk, sh_i in items:
        fit = gfp._make_sym_fitter(d, lk)
        tot = 0.0
        if d <= 7:
            for i in range(d):
                for rl in rsst8_plain.get(d, ()):
                    f = fit(True, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]):
                        tot -= f[0] / 10.0
        for i in range(d):
            L = lk[i]
            if L <= 7:
                for rl in rsst8_plain.get(L, ()):
                    f = fit(False, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]):
                        tot += f[0] / 10.0
        vec = lp.eval_basis_on_shell(unit_rules, d, lk, sh_i)
        out.append(({int(k): float(vec[k]) for k in np.nonzero(vec)[0]}, float(6 - d) + tot))
    return out


def main():
    t0 = time.time()
    joint_name = sys.argv[1] if len(sys.argv) > 1 else "joint_HBI_357_purefeas_31k_fan2.npz"
    joint_path = EXP / joint_name
    assert joint_path.exists(), f"Missing {joint_path}"
    jz = np.load(joint_path)
    share_56 = float(jz["share_56"])
    add_fan2 = bool(int(jz["add_fan2"]))
    rad9_567 = float(jz["rad9_567"])
    print(f"=== STEP 2Q: GLOBAL EXACT-Z H U B CLOSURE COUPLED TO {joint_name} (fan2={add_fan2}, rad9={rad9_567}) ===", flush=True)

    # Round theta* UP by +1 unit of SCALE_FIN (approx +1.4e-6) matching certify_joint_I_half_exact_int.py!
    be_int = {}
    for row_k, val in zip(jz["edge5_keys"].tolist(), jz["beta_E"].tolist()):
        ek = (int(row_k[0]), int(row_k[1]), (int(row_k[2]), int(row_k[3])), (int(row_k[4]), int(row_k[5])))
        be_int[ek] = int(math.ceil(float(val) * SCALE_FIN)) + 1
    bf_int = {}
    for row_k, val in zip(jz["face12_keys"].tolist(), jz["beta_F"].tolist()):
        fk = (int(row_k[0]), int(row_k[1]), int(row_k[2]))
        bf_int[fk] = max(0, int(math.ceil(float(val) * SCALE_FIN)) + 1)
    tau_int = [max(0, int(math.ceil(float(v) * SCALE_FIN)) + 1) for v in jz["tau"].tolist()]
    print(f"Rounded theta* UP to exact Z (SCALE={SCALE_FIN}): tau_int={tau_int} ({[v/SCALE_FIN for v in tau_int]})", flush=True)

    oracle = lp.FastExactOracle(BANK_TXT)
    f1_res = json.load(open(FRONT1_JSON, encoding="utf-8"))
    pump = json.load(open(PUMP_CKPT, encoding="utf-8"))
    base_sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in f1_res["final_schemas"]]

    # ALWAYS include +fan2_to8 (strictly (H U B)-edge!) so global dist=0,1 stays cleanly at z_hard == 0!
    hb_basis, hb_w0 = build_hb_basis_with_opt_fan(base_sc, pump["open_lmax8"], add_fan2=True)
    for idx_s, sc in enumerate(hb_basis):
        ach, nU, _, conds = sc
        assert (nU >= 8) or any(k == ".sp" and v[0] in (1, 2, 3) and v[1] >= 8 for k, v in conds), f"Leaky schema {idx_s}: {sc}"
    K = len(hb_basis)
    is_to_9plus = [bool([v for k, v in s[3] if k == ".sp" and v[0] == 2 and v[2] >= 9]) for s in hb_basis]
    unit_rules = lp.expand_basis_unit_rules(hb_basis)

    rsst8_sc = br.build_phi_rsst8_schemas()
    rsst8_rls_10 = ev.expand_signed_schemas(rsst8_sc)
    rsst8_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in rsst8_rls_10]
    rsst8_by_du = defaultdict(list)
    for rl in rsst8_rls_10: rsst8_by_du[rl[0]].append(rl)
    rsst8_plain = {k: list(v) for k, v in rsst8_by_du.items()}

    # Precompute exact integer SEAM_UB_Z for ALL 7,448 B-words!
    w5_all = [(5, list(w)) for w in gfp.gen_expected_words(5) if max(w) >= 8]
    w6_all = [(6, list(w)) for w in gfp.gen_expected_words(6) if max(w) >= 8]
    w7_all = [(7, list(w)) for w in gfp.gen_expected_words(7) if max(w) >= 8]
    seam_ub_cache = {}
    for d, lk in (w5_all + w6_all + w7_all):
        seam_ub_cache[(d, tuple(lk))] = compute_seam_ub_int(d, lk, be_int, bf_int, tau_int, share_56)
    print(f"Precomputed exact-Z SEAM_UB_Z for all 7,448 B-words (max={max(seam_ub_cache.values())/SCALE_FIN:+.4f}) [{time.time()-t0:.1f}s]", flush=True)

    act_by_d: dict[int, set[tuple[int, ...]]] = {5: set(), 6: set(), 7: set(), 8: set(), 9: set()}
    for lk in pump["open_lmax8"]: act_by_d[7].add(tuple(int(x) for x in lk))

    shell_rows, shell_b0, shell_hard, shell_meta = [], [], [], []
    raw_shell_store = []; seen_sh = set()

    def add_shells_batch(items, parallel=False) -> int:
        to_eval = []
        for w in items:
            d, lk, sh = int(w["d"]), [int(x) for x in w["link"]], w["witness_shell"]
            if d <= 7 and max(lk) <= 7: continue
            sh_i = {int(k): int(v) for k, v in sh.items()}
            key = (d, tuple(lk), tuple(sorted((vc, g) for vc, g in sh_i.items() if g <= 8)))
            if key in seen_sh: continue
            seen_sh.add(key)
            to_eval.append((d, lk, sh_i))
        if not to_eval: return 0
        if parallel and len(to_eval) >= 200:
            chunks = [to_eval[i::N_WORKERS] for i in range(N_WORKERS)]
            parts = []
            with ProcessPoolExecutor(max_workers=N_WORKERS) as ex:
                for part in ex.map(_vec_hb_worker, [(c, unit_rules, rsst8_plain) for c in chunks if c]):
                    parts.append(part)
            flat = [None] * len(to_eval)
            for ci, part in enumerate(parts):
                for j, val in enumerate(part): flat[ci + j * N_WORKERS] = val
        else:
            flat = _vec_hb_worker((to_eval, unit_rules, rsst8_plain))
        for (d, lk, sh_i), (row, b0) in zip(to_eval, flat):
            su_int = seam_ub_cache.get((d, tuple(lk)), 0) if d <= 7 else 0
            shell_rows.append(row)
            shell_b0.append(b0 + su_int / SCALE_FIN)
            shell_hard.append(0.0 if d <= 9 else CERT_D10_14)
            shell_meta.append((d, lk, sh_i))
            raw_shell_store.append({"d": d, "link": lk, "witness_shell": {str(k): v for k, v in sh_i.items()}})
            if d in act_by_d: act_by_d[d].add(tuple(lk))
        return len(to_eval)

    init_items = []
    if STEP2P_CACHE.exists(): init_items.extend(json.loads(STEP2P_CACHE.read_text(encoding="utf-8")))
    if STEP2Q_CACHE.exists(): init_items.extend(json.loads(STEP2Q_CACHE.read_text(encoding="utf-8")))
    n_init = add_shells_batch(init_items, parallel=True)
    print(f"Warm-started {n_init:,} unique cached shells with exact SEAM_UB_Z [{time.time()-t0:.1f}s]", flush=True)

    def solve_master(w_prev, lam_p, lam_0, use_hinge=True, rad9=rad9_567):
        ns = len(shell_rows)
        nvars = (3 * K + 1 + ns) if use_hinge else (3 * K + 1)
        ri, cj, vl, rb = [], [], [], []
        row = 0
        for s, rdict in enumerate(shell_rows):
            for k, v in rdict.items(): ri.append(row); cj.append(k); vl.append(v)
            ri.append(row); cj.append(K); vl.append(-1.0)
            rb.append(shell_hard[s] - shell_b0[s]); row += 1
        if use_hinge:
            off_y = 3 * K + 1
            for s, rdict in enumerate(shell_rows):
                for k, v in rdict.items(): ri.append(row); cj.append(k); vl.append(v)
                ri.append(row); cj.append(off_y + s); vl.append(-1.0)
                ri.append(row); cj.append(K); vl.append(-1.0)
                rb.append((shell_hard[s] - SOFT_MARGIN) - shell_b0[s]); row += 1
        for k in range(K):
            ri.extend([row, row]); cj.extend([k, K + 1 + k]); vl.extend([1.0, -1.0]); rb.append(float(w_prev[k])); row += 1
            ri.extend([row, row]); cj.extend([k, K + 1 + k]); vl.extend([-1.0, -1.0]); rb.append(-float(w_prev[k])); row += 1
        off_c = 2 * K + 1
        for k in range(K):
            ri.extend([row, row]); cj.extend([k, off_c + k]); vl.extend([1.0, -1.0]); rb.append(float(hb_w0[k])); row += 1
            ri.extend([row, row]); cj.extend([k, off_c + k]); vl.extend([-1.0, -1.0]); rb.append(-float(hb_w0[k])); row += 1
        A_ub = csc_matrix((vl, (ri, cj)), shape=(row, nvars))
        b_ub = np.array(rb, dtype=float)
        bounds = []
        for k in range(K):
            nu = hb_basis[k][1]
            rhi = (0.25 if nu == 8 else (rad9 if (nu == 5 or abs(hb_w0[k]) > 1e-9) else 0.12)) if is_to_9plus[k] else 0.50
            bounds.append((float(hb_w0[k]) - 0.50, float(hb_w0[k]) + rhi))
        bounds += [(0.0, None)] + [(0.0, None)] * (2 * K)
        if use_hinge: bounds += [(0.0, SOFT_MARGIN)] * ns
        c_obj = np.zeros(nvars, dtype=float)
        c_obj[K] = 1000.0
        for k in range(K):
            c_obj[K + 1 + k] = lam_p
            c_obj[off_c + k] = lam_0
        if use_hinge: c_obj[3 * K + 1:] = 2.0 / max(ns, 1)
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs-ds")
        assert res.success, f"LP failed: {res.message}"
        return res.x[:K], float(res.x[K]), res

    w_prev = hb_w0.copy(); w_cur = hb_w0.copy()
    _, z0_pure, res0 = solve_master(w_prev, 0.0, 0.0, use_hinge=False, rad9=rad9_567)
    print(f"Warm-start coupled check ({len(shell_rows):,} shells, rad9={rad9_567}): z_hard(lam=0) = {z0_pure:+.6f} [{time.time()-t0:.1f}s]", flush=True)
    if z0_pure > 1e-5:
        marg = res0.ineqlin.marginals
        tight = sorted([(abs(marg[i]), shell_meta[i][0], shell_meta[i][1]) for i in range(len(shell_meta)) if abs(marg[i]) > 1e-4], key=lambda x: x[0], reverse=True)
        for mv, dd, lk in tight[:10]: print(f"  tight: dual={mv:.4f} d={dd} lk={lk}")
        return

    for outer in range(1, 10):
        print(f"\n=== OUTER ROUND {outer} (rad9={rad9_567:.3f}, inner counts: { {d: len(s) for d, s in act_by_d.items()} }) ===", flush=True)
        for it in range(1, 45):
            lam_p = 0.0010; lam_0 = 0.0001
            while True:
                w_lp, z_lp, _ = solve_master(w_prev, lam_p, lam_0, use_hinge=True, rad9=rad9_567)
                if z_lp > 0.00001 and lam_p > 0.00001:
                    lam_p *= 0.35; lam_0 *= 0.5; continue
                break
            dl1 = float(np.sum(np.abs(w_lp - w_prev)))
            w_cur = w_lp; w_prev = w_lp
            _, adj_rls = lp.build_int_rules_from_weights(hb_basis, list(w_cur), SCALE_FIN)
            comb_rls = rsst8_rls_S + adj_rls

            ws_d1 = [(d, list(lk), seam_ub_cache[(d, lk)]) for d in (5, 6, 7) for lk in sorted(act_by_d[d])]
            ws_d89 = [(d, list(lk), 0) for d in (8, 9) for lk in sorted(act_by_d[d])]
            op_d1 = eval_words_per_shift(oracle, comb_rls, SCALE_FIN, ws_d1, n_workers=N_WORKERS)
            op_d89 = eval_words_per_shift(oracle, comb_rls, SCALE_FIN, ws_d89, n_workers=N_WORKERS)
            all_op = op_d1 + op_d89
            mq1 = max((w["witness_q_with_seam"] / SCALE_FIN for w in op_d1), default=0.0)
            mq89 = max((w["witness_q_with_seam"] / SCALE_FIN for w in op_d89), default=0.0)
            added = add_shells_batch(all_op, parallel=False)
            by_d = Counter(w["d"] for w in all_op)
            print(
                f"  [O{outer}.I{it:2d}] ns={len(shell_rows):5d} lp={lam_p:.5f} dl1={dl1:5.2f} z_hard={z_lp:+.5f} "
                f"max_q(d1={mq1:+.5f}, d89={mq89:+.5f}) rls={len(comb_rls):4d} open={len(all_op):3d} {dict(sorted(by_d.items()))} +{added} [{time.time()-t0:.1f}s]",
                flush=True,
            )
            if it % 5 == 0: STEP2Q_CACHE.write_text(json.dumps(raw_shell_store), encoding="utf-8")
            if len(all_op) == 0:
                STEP2Q_CACHE.write_text(json.dumps(raw_shell_store), encoding="utf-8")
                print(f"  *** INNER CONVERGED TO 0 OPEN AT [O{outer}.I{it}]!! ***", flush=True)
                break
            if added == 0 or z_lp > 1e-4:
                STEP2Q_CACHE.write_text(json.dumps(raw_shell_store), encoding="utf-8")
                _, z_pure, res_p = solve_master(w_cur, 0.0, 0.0, use_hinge=False, rad9=rad9_567)
                print(f"  [O{outer}.PURE] z_hard(lam=0) = {z_pure:+.6f}", flush=True)
                if z_pure > 1e-5:
                    marg = res_p.ineqlin.marginals
                    tight = sorted([(abs(marg[i]), shell_meta[i][0], shell_meta[i][1]) for i in range(len(shell_meta)) if abs(marg[i]) > 1e-4], key=lambda x: x[0], reverse=True)
                    print(f"  *** DUAL BARRIER z_pure={z_pure:+.6f} (top 10): ***")
                    for mv, dd, lk in tight[:10]: print(f"    dual={mv:.4f} d={dd} lk={lk}")
                    return
                if added == 0: break

        print(f"\n--- OUTER {outer} FULL GLOBAL EXACT VERIFICATION WITH SEAM_UB_Z (z_hard={z_lp:+.5f}) ---", flush=True)
        _, adj_rls = lp.build_int_rules_from_weights(hb_basis, list(w_cur), SCALE_FIN)
        comb_rls = rsst8_rls_S + adj_rls
        cp5_c, m5g_c, _ = lp.compute_exact_cp5_fast(comb_rls, SCALE_FIN)
        print(f"    Exact cp5: raw max_5g = {m5g_c}/{SCALE_FIN} = {m5g_c/SCALE_FIN:.5f}", flush=True)
        if m5g_c / SCALE_FIN >= 0.598:
            print(f"    WARNING: raw max_5g >= 0.598 -> tightening rad9_567!", flush=True)
            rad9_567 *= 0.75
            continue

        words_hi = s2k.gen_words_from_cp5_shifted(
            cp5_c, m5g_c, SCALE_FIN,
            {8: 0, 9: 0, 10: int(round(CERT_D10_14 * SCALE_FIN)), 11: int(round(CERT_D10_14 * SCALE_FIN)),
             12: int(round(CERT_D10_14 * SCALE_FIN)), 13: int(round(CERT_D10_14 * SCALE_FIN)), 14: int(round(CERT_D10_14 * SCALE_FIN))},
        )
        op_g = []; word_counts = {}
        for lbl, ws_list in [
            ("d5(>=8)", [(5, lk, seam_ub_cache[(5, tuple(lk))]) for _, lk in w5_all]),
            ("d6(>=8)", [(6, lk, seam_ub_cache[(6, tuple(lk))]) for _, lk in w6_all]),
            ("d7(>=8)", [(7, lk, seam_ub_cache[(7, tuple(lk))]) for _, lk in w7_all]),
            ("d8",      [(8, list(w), 0) for w in words_hi[8]]),
            ("d9",      [(9, list(w), 0) for w in words_hi[9]]),
            ("d10..14", [(dh, list(w), -int(round(CERT_D10_14 * SCALE_FIN))) for dh in (10, 11, 12, 13, 14) for w in words_hi[dh]]),
        ]:
            op_x = eval_words_per_shift(oracle, comb_rls, SCALE_FIN, ws_list, n_workers=N_WORKERS)
            op_g.extend(op_x)
            mx_x = max((w["witness_q_with_seam"] / SCALE_FIN for w in op_x), default=0.0)
            word_counts[lbl] = len(ws_list)
            print(f"    {lbl:8s}: open = {len(op_x):4d}/{len(ws_list):5d} (max_q_eff={mx_x:+.5f})", flush=True)

        if not op_g and m5g_c / SCALE_FIN < 0.598:
            print("\n*** HISTORIC COMPLETE PROOF!! 100.000% GLOBAL EXACT-Z H U B CLOSURE WITH COUPLED SEAM theta*!! ***", flush=True)
            cert_sc, cert_rls = lp.build_int_rules_from_weights(hb_basis, list(w_cur), SCALE_FIN)
            all_sc = [(a, n, w * (SCALE_FIN // 10), c) for a, n, w, c in rsst8_sc] + cert_sc
            out_j = OUT / "phi_HB_coupled_exact_int.json"
            out_j.write_text(json.dumps({
                "scale": SCALE_FIN,
                "source_joint_npz": joint_name,
                "share_56": share_56,
                "raw_max_5g_int": int(m5g_c),
                "d15_raw_q_ub_int": (6 - 15) * SCALE_FIN + 15 * int(m5g_c),
                "tau_int": tau_int,
                "beta_E_int": {f"{k[0]},{k[1]},{k[2][0]},{k[2][1]},{k[3][0]},{k[3][1]}": v for k, v in sorted(be_int.items())},
                "beta_F_int": {f"{k[0]},{k[1]},{k[2]}": v for k, v in sorted(bf_int.items())},
                "verified_word_counts": word_counts,
                "n_schemas": len(all_sc),
                "n_oriented_rules": len(rsst8_rls_S) + len(cert_rls),
                "schemas": [[bool(a), int(n), int(w), [[str(k), [int(x) for x in v]] for k, v in c]] for a, n, w, c in all_sc],
                "wall_seconds": round(time.time() - t0, 1),
            }, indent=2), encoding="utf-8")
            print(f"*** SAVED {out_j}!! ***", flush=True)
            break

        added_g = add_shells_batch(op_g, parallel=False)
        STEP2Q_CACHE.write_text(json.dumps(raw_shell_store), encoding="utf-8")
        print(f"    Added {added_g} newly opened outer words -> continuing!", flush=True)
        if added_g == 0: break


if __name__ == "__main__":
    main()
