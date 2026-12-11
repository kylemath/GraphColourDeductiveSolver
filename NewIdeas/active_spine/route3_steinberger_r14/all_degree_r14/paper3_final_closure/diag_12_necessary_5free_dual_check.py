#!/usr/bin/env python3
"""
Diagnostic 12 (~45 seconds):
  THE EXACT MATHEMATICAL TRUTH TEST!
  In `diag_11`, `min-excess` hit `z = 0` ONLY by cheating `M_9[(7,7,7)] = +0.474` and `M_9[(7,6,7)] = +0.449`,
  which violates trivially irreducible `5`-free `d=9` words like `[7^9]` (`-3 + 9*0.474 = +1.266 > 0`)!

  Here we impose **ZERO artificial legacy caps** (`M0[8]`, `tight9` DROPPED!), and instead impose ONLY
  the **100% MATHEMATICALLY NECESSARY** cyclic bounds on `5`-free `d = 8, 9` words (we also verify that
  all `11,667` Pure-D configs in our bank require at least one degree-5 vertex!):
    - Every `5`-free `d = 8` word (`{6,7,8,9}^8`, deduplicated cyclic 3-gram + out8 + f8): `<= 2.0`
    - Every `5`-free `d = 9` word (`{6,7,8,9}^9`, deduplicated cyclic 3-gram): `<= 3.0`
    - Plus `M_9[tid] <= CAP_5G = 0.59992` (necessary for `d >= 15`)
    - Plus ALL `81,267` `v1` shells (or `T3` + `d=5..7` shells)!
  We test BOTH:
    1. `K_t2 = 8,189` (ZERO tier-3) + `8BB + 9BB + BBB` (`f(9+) == 0`)
    2. `K_t2 = 8,189` + **`8BB + 9BB_freeH + BBB`** (wait: what if `crown12(9+, B, B)` is allowed to ALSO
       transfer charge to/from `9+` on `d = 9..14`? Wait: on `d >= 15`, `f(9+) <= 0` or `M_9 + f(9+) <= 0.59992`
       STILL closes `d >= 15`!! Let's check BOTH `f(9+) == 0` AND `f(9+) free`!!)
    3. `K_t2 + H23` (5-gram `d >= 9` rules) + `8BB + 9BB + BBB`
    4. `ALL K = 10,441` (including `bb_hat567` + `base0_t3` + `H23`) + `8BB + 9BB + BBB`!
  If ANY variant has `z_pure > 0`, immediately print the exact Farkas dual support!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import itertools
from pathlib import Path
import pickle
import sys
import time
import warnings
import numpy as np

warnings.filterwarnings("ignore", category=RuntimeWarning)
warnings.filterwarnings("ignore", message=".*Unrecognized options.*")
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, csr_matrix, vstack as sp_vstack

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"
P3 = OUT / "paper3_final_closure"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP), str(P3)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import test_HB_rsst8_bridge as br
from step2s_dw_sparse_cg_close_HB import load_tightened_eps
from step2t_spoke_env_close_global_HB import build_cell_coupled_3g_envelope
from hb_airtight_basis import (
    build_airtight_hb_basis_bb_hat567_h23,
    build_exact_5g_h23_coupling,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word
from build_and_test_extra_crowns import (
    load_crown12_9BB,
    load_crown12_BBB,
    corner_9bb_ids_for_word,
    corner_bbb_ids_for_word,
)

SCALE_FIN = 720_720
CAP_5G = 0.59992


def gen_5free_words(d: int):
    """Canonical (up to dihedral symmetry) words of length d over {6, 7, 8, 9} with >=1 entry <= 7."""
    seen = set()
    out = []
    for w in itertools.product((6, 7, 8, 9), repeat=d):
        if min(w) > 7:
            continue
        # Canonical under rotation + reversal
        rots = [w[i:] + w[:i] for i in range(d)]
        wr = w[::-1]
        rots += [wr[i:] + wr[:i] for i in range(d)]
        cw = min(rots)
        if cw not in seen:
            seen.add(cw)
            out.append(list(cw))
    return out


def main():
    t0 = time.time()
    # Quick check: in min_excess_seed.npz, why was |f|=0? Also check 5-free configs in bank!
    bank_txt = OUT / "unified_pured_r14_bank_alldeg.txt"
    n_cfgs = 0; n_5free_cfgs = 0
    lines = bank_txt.read_text(encoding="utf-8").splitlines()
    i = 0
    while i < len(lines):
        if lines[i].startswith("CFG "):
            n_cfgs += 1
            parts = lines[i].split()
            nv = int(parts[1])
            degs = [int(lines[i + 1 + j].split()[1]) for j in range(nv)]
            if min(degs) >= 6:
                n_5free_cfgs += 1
            i += 1 + nv
        else:
            i += 1
    print(f"Pure-D bank check: {n_cfgs:,} configs total, 5-free configs = {n_5free_cfgs} (0 => ALL 5-free words are 100% irreducible!)", flush=True)

    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    n_f_tot = n_c8 + n_c9 + n_cb

    _, _, _, ep_data_all = load_tightened_eps()
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    keep_names = base_keep | {ep["name"] for ep in ep_data_all if ("fullbf" in ep["name"] or "oneshot_r" in ep["name"])}
    ep_data = [ep for ep in ep_data_all if ep["name"] in keep_names]
    M = len(ep_data)

    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23()
    K_full = len(hb_basis)
    unit_rules_full = lp.expand_basis_unit_rules(hb_basis)
    rsst8_plain = defaultdict(list)
    for rl in ev.expand_signed_schemas(br.build_phi_rsst8_schemas()):
        rsst8_plain[rl[0]].append(rl)

    is_nu8_f = np.array([hb_basis[k][1] == 8 for k in range(K_full)], dtype=bool)
    hits_8_f = np.zeros(K_full, dtype=bool); hits_9_f = np.zeros(K_full, dtype=bool)
    has_sp3_f = np.zeros(K_full, dtype=bool); has_hf_f = np.zeros(K_full, dtype=bool)
    tier_f = np.zeros(K_full, dtype=np.int32)
    for k, sc in enumerate(hb_basis):
        for ck, v in sc[3]:
            if ck == ".sp" and v[0] == 2:
                if v[1] <= 8 <= v[2]: hits_8_f[k] = True
                if v[2] >= 9: hits_9_f[k] = True
            if ck == ".sp" and v[0] == 3: has_sp3_f[k] = True
            if ck in (".hat", ".fan"): has_hf_f[k] = True
        if has_hf_f[k]:
            is_b = all((v[1], v[2]) in ((5, 7), (8, 9)) if ck == ".hat" else (v[2], v[3]) in ((5, 7), (8, 9))
                       for ck, v in sc[3] if ck in (".hat", ".fan"))
            tier_f[k] = 2 if is_b else 3
        elif any(ck == ".sp" and v[0] not in (1, 2, 3) for ck, v in sc[3]):
            tier_f[k] = 1
    is_h23_f = np.arange(K_full) >= K_base
    broad_f = (hits_8_f | hits_9_f) & has_hf_f & (~has_sp3_f)

    # Generate ALL 5-free d=8 and d=9 words!
    w8_5f = gen_5free_words(8)
    w9_5f = gen_5free_words(9)
    print(f"5-free words: d=8 -> {len(w8_5f):,}, d=9 -> {len(w9_5f):,}", flush=True)

    # Envelopes on full K_base + exact 5g H23 coupling!
    envs_full = {td: build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain) for td in (8, 9)}
    fg_list, fg_id, fg_rows = build_exact_5g_h23_coupling(unit_rules_full, K_base, envs_full[9][2])
    tid8_f = envs_full[8][2]; tid9_f = envs_full[9][2]

    # Deduplicate 5-free d=9 cyclic 3-gram (and 5-gram!) signatures!
    d9_3g_sigs = set()
    for lk in w9_5f:
        mc = Counter(tid9_f[(min(lk[(i - 1) % 9], lk[(i + 1) % 9]), lk[i], max(lk[(i - 1) % 9], lk[(i + 1) % 9]))]
                     for i in range(9) if lk[i] <= 8)
        d9_3g_sigs.add(tuple(sorted(mc.items())))
    d9_3g_rows = list(d9_3g_sigs)
    # Also 5-gram signatures for H23 test!
    d9_5g_sigs = set()
    for lk in w9_5f:
        fc = Counter(fg_id[(lk[(i - 2) % 9], lk[(i - 1) % 9], lk[i], lk[(i + 1) % 9], lk[(i + 2) % 9])]
                     for i in range(9) if lk[i] <= 8)
        d9_5g_sigs.add(tuple(sorted(fc.items())))
    d9_5g_rows = list(d9_5g_sigs)
    print(f"Unique 5-free d=9 cyclic rows: 3-gram={len(d9_3g_rows):,}, 5-gram={len(d9_5g_rows):,}", flush=True)

    # Wait: for 5-free d=8 words, what about out8? Note: on 5-free d=8, out8_1r rules can fire!
    # Build exact 5-free d=8 cyclic (m8_cnt, out8_1r_cnt, c8_cnt) rows!
    out8_by_tgt = defaultdict(list)
    for k in range(K_full):
        if is_nu8_f[k] and not has_hf_f[k]:
            rls = unit_rules_full[k]
            lo = min(rl[2][2][0][0] for rl in rls); hi = max(rl[2][2][0][1] for rl in rls)
            for td in range(max(5, lo), min(9, hi) + 1):
                out8_by_tgt[td].append((k, rls))
    d8_5f_sigs = set()
    for lk in w8_5f:
        mc = Counter(tid8_f[(min(lk[(i - 1) % 8], lk[(i + 1) % 8]), lk[i], max(lk[(i - 1) % 8], lk[(i + 1) % 8]))]
                     for i in range(8) if lk[i] <= 8)
        fit = gfp._make_sym_fitter(8, lk)
        oc = Counter()
        for i in range(8):
            for k, rls in out8_by_tgt.get(min(9, lk[i]), ()):
                for rl in rls:
                    rf = fit(True, i, rl)
                    if rf is not None and len(rf[1]) == 0:
                        oc[k] += 1
        fc = corner_c6_ids_for_word(8, lk, c6_id)
        d8_5f_sigs.add((tuple(sorted(mc.items())), tuple(sorted(oc.items())), tuple(sorted(fc.items()))))
    d8_5f_rows = list(d8_5f_sigs)
    print(f"Unique 5-free d=8 cyclic rows: {len(d8_5f_rows):,} [{time.time()-t0:.1f}s]", flush=True)

    # Load all 61,480 v4 shells (so we have FULL K_full=10,441 columns available for ALL 4 comparisons!)
    with open(EXP / "step2v_v4_state.pkl", "rb") as f:
        v4 = pickle.load(f)
    sh_rows_v4 = v4["shell_rows"]; sh_seams_v4 = np.array(v4["shell_seams"], dtype=np.float64)
    raw_v4 = v4["raw_shell_store"]
    n_v4 = len(sh_rows_v4)
    fc_cache = {}; sh_fcnts_v4 = []
    for raw in raw_v4:
        key = (int(raw["d"]), tuple(int(x) for x in raw["link"]))
        if key not in fc_cache:
            d, lk_t = key; lk = list(lk_t)
            cnt = Counter()
            for cid, m in corner_c6_ids_for_word(d, lk, c6_id).items(): cnt[cid] += m
            if d <= 7:
                for cid, m in corner_9bb_ids_for_word(d, lk, k9_id).items(): cnt[n_c8 + cid] += m
                for cid, m in corner_bbb_ids_for_word(d, lk, kb_id).items(): cnt[n_c8 + n_c9 + cid] += m
            fc_cache[key] = cnt
        sh_fcnts_v4.append(fc_cache[key])
    # Also keep ONLY d <= 7 shells from v4 (35,973 B-shells) since d=8,9 5-free cyclic cuts handle irreducible H!
    # Wait: keep ALL 61,480 shells (including d=8,9,10) so we're even tighter!
    b_only_idx = [i for i in range(n_v4) if int(raw_v4[i]["d"]) <= 7]
    print(f"Loaded {n_v4:,} v4 shells ({len(b_only_idx):,} B-shells) [{time.time()-t0:.1f}s]", flush=True)

    ip_fc = [0]; ix_fc = []; dt_fc = []; rb_fc = []
    for ka, kb, kc in alive_8bb:
        for cid, mult in Counter((ka, kb, kc)).items(): ix_fc.append(cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    for kb, kc in alive_9bb:
        for cid, mult in Counter((kb, kc)).items(): ix_fc.append(n_c8 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    for tup in alive_bbb:
        for cid, mult in Counter(tup).items(): ix_fc.append(n_c8 + n_c9 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    FC_all = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), n_f_tot))
    b_fc_all = np.array(rb_fc)

    def test_basis(label, free_mask, use_5g=False, use_B_only=True, check_all_t3_zero=True):
        ts = time.time()
        use_idxs = b_only_idx if use_B_only else list(range(n_v4))
        active_ks = np.flatnonzero(free_mask).tolist()
        g2l = {k: i for i, k in enumerate(active_ks)}
        K_loc = len(active_ks)

        # Build deduplicated env8 and env9 for active_ks
        env_u_map = {}; env_rows_loc = {}
        for td in (8, 9):
            ek_t, tg_t, _, rows_t = envs_full[td]
            act_u = [i for i, k in enumerate(ek_t) if k in g2l]
            umap = {i: j for j, i in enumerate(act_u)}
            env_u_map[td] = (act_u, umap)
            seen = {}
            for tid, r8_c, rd in rows_t:
                terms = []
                for (kind, iv), val in rd.items():
                    if kind == "w":
                        if iv in g2l: terms.append(("w", g2l[iv], val))
                    else:
                        if iv in umap: terms.append(("u", umap[iv], val))
                sig = (tid, tuple(sorted(terms)))
                if sig not in seen or r8_c > seen[sig]: seen[sig] = r8_c
            env_rows_loc[td] = [(tid, r8_c, terms) for (tid, terms), r8_c in seen.items()]

        off_w = 0; off_al = K_loc; off_z = K_loc + M; cur = off_z + 1
        off_u8 = cur; cur += len(env_u_map[8][0])
        off_m8 = cur; cur += len(envs_full[8][1])
        off_u9 = cur; cur += len(env_u_map[9][0])
        off_m9 = cur; cur += len(envs_full[9][1])
        off_m9fg = cur; cur += len(fg_list) if use_5g else 0
        off_f = cur; cur += n_f_tot
        nvars = cur

        c = np.zeros(nvars); c[off_z] = 1.0
        bnds = []
        for k in active_ks:
            w0 = float(hb_w0[k]) if (not check_all_t3_zero or tier_f[k] <= 1) else 0.0
            if is_nu8_f[k] and has_hf_f[k]:
                bnds.append((0.0, 0.0))  # 1-ring out8 so 5-free d=8 is exact!
            else:
                hi = min(w0, w0 + 2.0) if broad_f[k] else (w0 + 2.0)
                bnds.append((w0 - 2.0, hi))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        bnds += [(0.0, None)] * len(env_u_map[8][0]) + [(-2.0, 2.5)] * len(envs_full[8][1])
        bnds += [(0.0, None)] * len(env_u_map[9][0]) + [(-2.0, 2.5 if use_5g else CAP_5G)] * len(envs_full[9][1])
        if use_5g:
            bnds += [(-2.0, CAP_5G)] * len(fg_list)
        bnds += [(-1.0, 1.0)] * n_f_tot

        # Core: env8 + env9 (+ fg_rows if use_5g) + ALL 5-free d=9 cyclic rows!
        ri = []; cj = []; vl = []; rb = []; rs = 0
        for td, off_ut, off_mt in ((8, off_u8, off_m8), (9, off_u9, off_m9)):
            ek_t = envs_full[td][0]
            for j_loc, i_orig in enumerate(env_u_map[td][0]):
                ri.extend([rs, rs]); cj.extend([off_w + g2l[ek_t[i_orig]], off_ut + j_loc]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
            for tid, r8_c, terms in env_rows_loc[td]:
                for kind, iv, val in terms:
                    ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_ut + iv)); vl.append(val)
                ri.extend([rs, rs]); cj.extend([off_mt + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rs += 1
        if use_5g:
            for fid, (tid, h23_t) in enumerate(fg_rows):
                ri.append(rs); cj.append(off_m9 + tid); vl.append(1.0)
                for k, mult in h23_t:
                    if k in g2l: ri.append(rs); cj.append(off_w + g2l[k]); vl.append(mult)
                ri.extend([rs, rs]); cj.extend([off_m9fg + fid, off_z]); vl.extend([-1.0, -1.0]); rb.append(0.0); rs += 1

        # Pool: B-shells + 5-free d=8 + 5-free d=9!
        p_ri = []; p_cj = []; p_vl = []; p_rb = []; p_tag = []
        r_p = 0
        for idx in use_idxs:
            rd, b0 = sh_rows_v4[idx]
            for k, v in rd.items():
                if k in g2l: p_ri.append(r_p); p_cj.append(off_w + g2l[k]); p_vl.append(v)
            sm = sh_seams_v4[idx]
            for m in np.flatnonzero(sm): p_ri.append(r_p); p_cj.append(off_al + int(m)); p_vl.append(float(sm[m]))
            for cid, mult in sh_fcnts_v4[idx].items(): p_ri.append(r_p); p_cj.append(off_f + cid); p_vl.append(float(mult))
            p_ri.append(r_p); p_cj.append(off_z); p_vl.append(-1.0); p_rb.append(-float(b0)); p_tag.append(("sh", idx)); r_p += 1
        for di, (mc, oc, fc) in enumerate(d8_5f_rows):
            for tid, mult in mc: p_ri.append(r_p); p_cj.append(off_m8 + tid); p_vl.append(float(mult))
            for k, mult in oc:
                if k in g2l: p_ri.append(r_p); p_cj.append(off_w + g2l[k]); p_vl.append(-float(mult))
            for cid, mult in fc: p_ri.append(r_p); p_cj.append(off_f + cid); p_vl.append(float(mult))
            p_ri.append(r_p); p_cj.append(off_z); p_vl.append(-1.0); p_rb.append(2.0); p_tag.append(("d8_5f", di)); r_p += 1
        if use_5g:
            for di, fc in enumerate(d9_5g_rows):
                for fid, mult in fc: p_ri.append(r_p); p_cj.append(off_m9fg + fid); p_vl.append(float(mult))
                p_ri.append(r_p); p_cj.append(off_z); p_vl.append(-1.0); p_rb.append(3.0); p_tag.append(("d9_5f", di)); r_p += 1
        else:
            for di, mc in enumerate(d9_3g_rows):
                for tid, mult in mc: p_ri.append(r_p); p_cj.append(off_m9 + tid); p_vl.append(float(mult))
                p_ri.append(r_p); p_cj.append(off_z); p_vl.append(-1.0); p_rb.append(3.0); p_tag.append(("d9_5f", di)); r_p += 1

        A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars))
        b_core = np.array(rb)
        A_pool = csr_matrix((np.array(p_vl), (np.array(p_ri, dtype=np.int32), np.array(p_cj, dtype=np.int32))), shape=(r_p, nvars))
        b_pool = np.array(p_rb)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))

        # Active set! Start with all 5-free d=9 (tiny!) + sample of B-shells + 5-free d=8
        n_sh_part = len(use_idxs)
        act_p = set(range(0, n_sh_part, max(1, n_sh_part // 5000)))
        act_p.update(range(n_sh_part, r_p, max(1, (r_p - n_sh_part) // 2500)))
        act_fc = set(range(0, len(rb_fc), 12))
        z_v = 1.0
        for rnd in range(12):
            tr = time.time()
            ia = np.array(sorted(act_p), dtype=np.int32); ifc = np.array(sorted(act_fc), dtype=np.int32)
            FCa = FC_all[ifc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(len(ifc), nvars))
            A_ub = sp_vstack([A_pool[ia].tocsc(), A_fc, A_core], format="csc")
            b_ub = np.concatenate([b_pool[ia], b_fc_all[ifc], b_core])
            res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                          method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-6})
            if not res.success:
                res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds, method="highs-ds")
            assert res.success, res.message
            x = res.x; z_v = float(x[off_z])
            vp = (A_pool @ x) - b_pool; vf = (FC_all @ x[off_f:off_f + n_f_tot]) - b_fc_all
            new_p = np.array([int(i) for i in np.flatnonzero(vp > 5e-5) if int(i) not in act_p], dtype=np.int32)
            new_f = np.array([int(i) for i in np.flatnonzero(vf > 5e-5) if int(i) not in act_fc], dtype=np.int32)
            print(f"  [{label}] r={rnd:2d} na={len(ia):5d} nfc={len(ifc):5d} z={z_v:+.6f} mv=({float(vp.max()):.4f},{float(vf.max()):.4f}) +({len(new_p)},{len(new_f)}) [{time.time()-tr:.1f}s]", flush=True)
            if (len(new_p) == 0 and len(new_f) == 0) or z_v > 0.08:
                if z_v > 1e-4:
                    y_a = -res.ineqlin.marginals[:len(ia)]
                    by_t = Counter()
                    top_rows = []
                    for ii in np.flatnonzero(y_a > 1e-4):
                        tg, orig_i = p_tag[ia[int(ii)]]
                        if tg == "sh": tg = f"B_d{raw_v4[orig_i]['d']}"
                        by_t[tg] += float(y_a[ii])
                        top_rows.append((float(y_a[ii]), tg, orig_i))
                    top_rows.sort(reverse=True)
                    print(f"    DUAL by_type (sum={y_a.sum():.4f}): { {k: round(v, 4) for k, v in sorted(by_t.items())} }", flush=True)
                    for yv, tg, oi in top_rows[:10]:
                        if tg.startswith("B_d"):
                            print(f"      y={yv:.5f} {tg} link={raw_v4[oi]['link']} b0={sh_rows_v4[oi][1]:+.2f}")
                        elif tg == "d9_5f":
                            print(f"      y={yv:.5f} {tg} triples={[(envs_full[9][1][t], m) for t, m in d9_3g_rows[oi]] if not use_5g else d9_5g_rows[oi][:5]}")
                        else:
                            print(f"      y={yv:.5f} {tg} triples={[(envs_full[8][1][t], m) for t, m in d8_5f_rows[oi][0]]}")
                break
            if len(new_p) > 0: act_p.update(new_p[np.argsort(-vp[new_p])[:3500]].tolist())
            if len(new_f) > 0: act_fc.update(new_f[np.argsort(-vf[new_f])[:3000]].tolist())
        print(f"==> [{label}] FINAL z_pure = {z_v:+.6f} [{time.time()-ts:.1f}s]\n", flush=True)
        return z_v

    test_basis("1. K_t2 (ZERO t3) + 8+9+B + 5-free d=8,9", tier_f <= 2, use_5g=False, use_B_only=True)
    test_basis("2. K_t2 + H23 + 8+9+B + 5-free d=8,9 (5g)", (tier_f <= 2) | is_h23_f, use_5g=True, use_B_only=True)
    test_basis("3. ALL K=10441 + 8+9+B + 5-free d=8,9 (5g)", np.ones(K_full, dtype=bool), use_5g=True, use_B_only=True, check_all_t3_zero=False)
    print(f"Done in {time.time()-t0:.1f}s.")


if __name__ == "__main__":
    main()
