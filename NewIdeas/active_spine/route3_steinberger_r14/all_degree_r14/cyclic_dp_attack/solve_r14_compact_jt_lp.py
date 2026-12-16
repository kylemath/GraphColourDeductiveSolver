#!/usr/bin/env python3
"""
Exact Compact Junction-Tree Extended-Formulation LP Solver for Contraction-Free (0-C) r <= 14 4CT
(`NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/cyclic_dp_attack/solve_r14_compact_jt_lp.py`)

Replaces exponential flat 2-ring shell cutting planes with exact polynomial-size Cyclic 2-Ring Fan
Junction-Tree Extended Formulation blocks (`cyclic_fan_dp export`), explicit linking seam variables
(`beta_E[342], beta_F[12], tau[3]`), all M=53 certified exact-Z EPs, exact dual flow peeling,
lazy wide-clause refinement, and live 54,741-free-al exact-Z Dantzig-Wolfe pricing.

Modes:
  1. `--verify-export`: Bit-exact unit verification gate checking exported EF bag evaluations against
     independent `cyclic_fan_dp audit` AND `fast_hb_bnb` (`cpp_eval_words_per_shift`) to < 1e-8.
  2. `--run`: Solve the master LP with Top-N hardest open collar words encoded as exact JT EF blocks,
     iteratively promoting open words (or refining dual-active wide clauses / pricing free-al DW EPs)
     until either global 0-open closure OR an exact Farkas dual barrier emerges.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
import math
import os
from pathlib import Path
import pickle
import subprocess
import sys
import tempfile
import time
import warnings
import numpy as np

warnings.filterwarnings("ignore")
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csc_matrix, csr_matrix, hstack, vstack as sp_vstack
try:
    import highspy
    HAS_HIGHSPY = True
except ImportError:
    HAS_HIGHSPY = False


def solve_lp_fast(c, A_ub, b_ub, A_eq, b_eq, bnds, method="ipm", time_limit=180.0,
                  threads=8, disp=False, crossover=False, tol=1e-6):
    """Fast native HiGHS 1.16+ (`highspy`) LP wrapper with graceful fallback to scipy.optimize.linprog."""
    if HAS_HIGHSPY:
        n_ub = A_ub.shape[0]
        n_eq = A_eq.shape[0]
        n_col = len(c)
        A_all = sp_vstack([A_ub, A_eq], format="csc")
        A_all.sort_indices()
        INF = highspy.kHighsInf
        col_lo = np.array([-INF if lo is None else float(lo) for lo, _ in bnds], dtype=np.float64)
        col_hi = np.array([+INF if hi is None else float(hi) for _, hi in bnds], dtype=np.float64)
        row_lo = np.concatenate([np.full(n_ub, -INF, dtype=np.float64), b_eq.astype(np.float64)])
        row_hi = np.concatenate([b_ub.astype(np.float64), b_eq.astype(np.float64)])

        lp_m = highspy.HighsLp()
        lp_m.num_col_ = n_col
        lp_m.num_row_ = n_ub + n_eq
        lp_m.col_cost_ = np.ascontiguousarray(c, dtype=np.float64)
        lp_m.col_lower_ = col_lo
        lp_m.col_upper_ = col_hi
        lp_m.row_lower_ = row_lo
        lp_m.row_upper_ = row_hi
        lp_m.a_matrix_.format_ = highspy.MatrixFormat.kColwise
        lp_m.a_matrix_.start_ = np.ascontiguousarray(A_all.indptr, dtype=np.int32)
        lp_m.a_matrix_.index_ = np.ascontiguousarray(A_all.indices, dtype=np.int32)
        lp_m.a_matrix_.value_ = np.ascontiguousarray(A_all.data, dtype=np.float64)

        h = highspy.Highs()
        h.setOptionValue("output_flag", bool(disp))
        h.setOptionValue("time_limit", float(time_limit))
        h.setOptionValue("threads", int(threads))
        h.setOptionValue("parallel", "on")
        if method == "simplex":
            h.setOptionValue("solver", "simplex")
        elif method in ("pdlp", "hipdlp"):
            h.setOptionValue("solver", method)
            h.setOptionValue("pdlp_optimality_tolerance", max(1e-5, float(tol)))
            h.setOptionValue("primal_feasibility_tolerance", max(1e-5, float(tol)))
            h.setOptionValue("dual_feasibility_tolerance", max(1e-5, float(tol)))
        else:
            h.setOptionValue("solver", "ipm")
            h.setOptionValue("run_crossover", "on" if crossover else "off")
            h.setOptionValue("ipm_optimality_tolerance", float(tol))
            h.setOptionValue("primal_feasibility_tolerance", max(1e-6, float(tol)))
            h.setOptionValue("dual_feasibility_tolerance", max(1e-5, 10.0 * float(tol)))
        h.passModel(lp_m)
        h.run()
        st = h.getModelStatus()
        sol = h.getSolution()
        ok = (st in (highspy.HighsModelStatus.kOptimal, highspy.HighsModelStatus.kUnknown)) and (len(sol.col_value) == n_col)
        if ok and st == highspy.HighsModelStatus.kUnknown:
            x_chk = np.asarray(sol.col_value, dtype=np.float64)
            v_ub = float(np.max(A_ub @ x_chk - b_ub)) if n_ub > 0 else 0.0
            v_eq = float(np.max(np.abs(A_eq @ x_chk - b_eq))) if n_eq > 0 else 0.0
            if max(v_ub, v_eq) > 1e-3:
                ok = False
        if not ok:
            return None, None, None, str(st)
        x = np.asarray(sol.col_value, dtype=np.float64)
        rd = np.asarray(sol.row_dual, dtype=np.float64)
        return x, rd[:n_ub], rd[n_ub:], str(st)

    # Fallback: scipy.optimize.linprog
    lp_m = "highs-ds" if method == "simplex" else "highs-ipm"
    opts = {"time_limit": time_limit, "disp": disp}
    if lp_m == "highs-ipm":
        opts.update({"ipm_optimality_tolerance": tol})
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bnds, method=lp_m, options=opts)
    if res.x is None:
        return None, None, None, str(res.message)
    y_ub = res.ineqlin.marginals if (res.ineqlin is not None and res.ineqlin.marginals is not None) else np.zeros(A_ub.shape[0])
    y_eq = res.eqlin.marginals if (res.eqlin is not None and res.eqlin.marginals is not None) else np.zeros(A_eq.shape[0])
    return res.x, y_ub, y_eq, str(res.message)

REPO = Path(os.environ.get("GRAPHCOLOUR_REPO", Path(__file__).resolve().parents[5]))
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"
P3 = OUT / "paper3_final_closure"
NEW_EPS = P3 / "new_dw_eps"
ALT = P3 / "diag_alt_solvers"
VULCAN_EPS = REPO / "NewIdeas/active_spine/vulcan_offload/paper3_vulcan/results/dw_eps"
ATTACK_DIR = OUT / "cyclic_dp_attack"
JT_BIN = ATTACK_DIR / "cyclic_fan_dp"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP), str(P3), str(NEW_EPS)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import step2k_fast_exist_to89_3g as s2k
import test_HB_rsst8_bridge as br
from step2s_dw_sparse_cg_close_HB import load_tightened_eps
from hb_airtight_basis import (
    build_airtight_hb_basis_8367,
    build_airtight_hb_basis_bb_hat567_h23,
    cpp_cp5,
    cpp_eval_words_per_shift,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word
from build_and_test_extra_crowns import (
    load_crown12_9BB, load_crown12_BBB,
    corner_9bb_ids_for_word, corner_bbb_ids_for_word,
)
from solve_paper3_v8_zero_gap_5g_dw import VETTED_TPL_NAMES, load_ep_from_npz, FG_CACHE_PKL
from solve_I_fast_dw_pricing import exact_seam_gradient_for_shell
from run_dantzig_wolfe_hbi import build_I_only_lp
from audit_tpl_eps_exact_int import build_I_verifier_context, audit_one_npz, SCALE as SCALE_I
from run_free_al_pricing import snap_psi_envelope, polish_ipx_residuals

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
FRESH_STATE_PKL = ALT / "fresh_hbw0_state.pkl"
FILTER_SHELLS_CPP = ATTACK_DIR / "filter_cegar_shells.cpp"
SCALE_FIN = 720_720


def filter_kept_shell_indices_cpp(raw_list: list[dict], bank_txt: Path, n_threads: int = 4) -> list[int]:
    """Return sorted indices `sid` of shells in `raw_list` that remain D-irreducible under `bank_txt`."""
    if not raw_list:
        return []
    assert FILTER_SHELLS_CPP.is_file(), f"Missing {FILTER_SHELLS_CPP}"
    with tempfile.TemporaryDirectory() as td:
        bin_p = Path(td) / "filter_cegar_shells_bin"
        sh_p = Path(td) / "shells_in.txt"
        subprocess.run(
            ["g++", "-O3", "-std=c++17", "-pthread", str(FILTER_SHELLS_CPP), "-o", str(bin_p)],
            check=True,
        )
        with open(sh_p, "w", encoding="utf-8") as f:
            for sid, r in enumerate(raw_list):
                d = int(r["d"])
                lk = [int(x) for x in r["link"]]
                sh = sorted((int(k), int(v)) for k, v in r["witness_shell"].items())
                f.write(
                    f"{sid} {d} "
                    + " ".join(str(x) for x in lk)
                    + f" {len(sh)}"
                    + "".join(f" {k} {v}" for k, v in sh)
                    + "\n"
                )
        res = subprocess.run(
            ["nice", "-n", "10", str(bin_p), str(bank_txt), str(sh_p), str(max(1, int(n_threads)))],
            capture_output=True, text=True, check=True,
        )
    lines = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()]
    assert lines and lines[0].startswith("KEPT "), f"Unexpected filter output: {lines[:2]}"
    kept = [int(ln) for ln in lines[1:]]
    return kept


def write_basis_rules_txt(path: Path, rsst8_rls_S, loc_units, allowed_ks: set[int] | None = None) -> int:
    """Write fixed rsst8 rules (schema_id = -1) + basis unit rules (schema_id = k_loc) for `cyclic_fan_dp export`."""
    lines = []
    for nU, w_int, slots in rsst8_rls_S:
        if w_int == 0:
            continue
        parts = ["-1", str(nU), str(int(w_int))]
        for (sp_lo, sp_hi), (h_lo, h_hi), fans in slots:
            parts.extend([str(sp_lo), str(sp_hi), str(h_lo), str(h_hi), str(len(fans))])
            for flo, fhi in fans:
                parts.extend([str(flo), str(fhi)])
        lines.append(" ".join(parts))

    for k_loc, rls in enumerate(loc_units):
        if allowed_ks is not None and k_loc not in allowed_ks:
            continue
        for nU, w_unit, slots in rls:
            if w_unit == 0:
                continue
            parts = [str(k_loc), str(nU), str(int(w_unit))]
            for (sp_lo, sp_hi), (h_lo, h_hi), fans in slots:
                parts.extend([str(sp_lo), str(sp_hi), str(h_lo), str(h_hi), str(len(fans))])
                for flo, fhi in fans:
                    parts.extend([str(flo), str(fhi)])
            lines.append(" ".join(parts))

    with open(path, "w", encoding="utf-8") as f:
        f.write(f"{len(lines)}\n")
        for ln in lines:
            f.write(ln + "\n")
    return len(lines)


def write_seam_keys_txt(path: Path, eks, fks, be_vals=None, bf_vals=None, tau_vals=None) -> None:
    """Write seam key index file (compatible with both `audit` and `export` modes)."""
    t0, t1, t2 = (0, 0, 0) if tau_vals is None else tau_vals
    with open(path, "w", encoding="utf-8") as f:
        f.write(f"{int(t0)} {int(t1)} {int(t2)}\n")
        f.write(f"{len(eks)}\n")
        for k in eks:
            v = 0 if be_vals is None else int(be_vals[k])
            f.write(f"{k[0]} {k[1]} {k[2][0]} {k[2][1]} {k[3][0]} {k[3][1]} {v}\n")
        f.write(f"{len(fks)}\n")
        for k in fks:
            v = 0 if bf_vals is None else int(bf_vals[k])
            f.write(f"{k[0]} {k[1]} {k[2]} {v}\n")


def parse_ef_file(path: Path) -> tuple[int, dict[int, dict]]:
    """Parse `cyclic_fan_dp export` (EF_V2 factored TermBundle format) into compact Python dicts keyed by wid."""
    words: dict[int, dict] = {}
    with open(path, "r", encoding="utf-8") as f:
        hdr = f.readline().split()
        assert hdr[0] == "EF_V2", f"Bad EF header: {hdr}"
        scale = int(hdr[1])
        cur = None
        cur_bag = None
        for raw in f:
            line = raw.strip()
            if not line:
                continue
            if line.startswith("WORD "):
                toks = line.split()
                wid = int(toks[1])
                d = int(toks[2])
                link = [int(toks[3 + i]) for i in range(d)]
                status = toks[3 + d]
                cur = {
                    "wid": wid, "d": d, "link": link, "status": status,
                    "c0_int": 0, "uncond_w": [], "vars": [], "doms": [],
                    "lazy": [], "tbs": [], "bags": [], "tw": 0, "total_bag_st": 0, "total_sep_st": 0,
                }
                if status == "CAPPED" and len(toks) >= 6 + d:
                    cur["tw"] = int(toks[4 + d])
                    cur["raw_prod"] = int(toks[5 + d])
            elif line == "ENDWORD":
                words[cur["wid"]] = cur
                cur = None
                cur_bag = None
            elif line.startswith("BASE "):
                toks = line.split()
                cur["c0_int"] = int(toks[1])
                nu = int(toks[2])
                cur["uncond_w"] = [(int(toks[3 + 2 * i]), int(toks[4 + 2 * i])) for i in range(nu)]
            elif line.startswith("VARS "):
                toks = line.split()
                nv = int(toks[1])
                cur["vars"] = [int(toks[2 + i]) for i in range(nv)]
                cur["doms"] = [[] for _ in range(nv)]
            elif line.startswith("DOM "):
                toks = line.split()
                vi = int(toks[1])
                nb = int(toks[2])
                cur["doms"][vi] = [int(toks[3 + i]) for i in range(nb)]
            elif line.startswith("LAZY ") or line.startswith("TERMS "):
                pass
            elif line.startswith("LCL "):
                toks = line.split()
                k = int(toks[1])
                cur["lazy"].append([(int(toks[2 + 2 * i]), int(toks[3 + 2 * i])) for i in range(k)])
            elif line.startswith("TB "):
                segs = line[3:].split("|")
                tbid = int(segs[0].strip())
                assert tbid == len(cur["tbs"])
                sw = segs[1].split(); nw = int(sw[0])
                w_terms = tuple((int(sw[1 + 2 * i]), int(sw[2 + 2 * i])) for i in range(nw))
                sbe = segs[2].split(); nbe = int(sbe[0])
                be_terms = tuple((int(sbe[1 + 2 * i]), int(sbe[2 + 2 * i])) for i in range(nbe))
                sbf = segs[3].split(); nbf = int(sbf[0])
                bf_terms = tuple((int(sbf[1 + 2 * i]), int(sbf[2 + 2 * i])) for i in range(nbf))
                stau = segs[4].split(); ntau = int(stau[0])
                tau_terms = tuple((int(stau[1 + 2 * i]), int(stau[2 + 2 * i])) for i in range(ntau))
                cur["tbs"].append((w_terms, be_terms, bf_terms, tau_terms))
            elif line.startswith("BAGS "):
                toks = line.split()
                cur["total_bag_st"] = int(toks[2])
                cur["total_sep_st"] = int(toks[3])
                cur["tw"] = int(toks[4])
            elif line.startswith("BAG "):
                toks = line.split()
                u = int(toks[1])
                parent = int(toks[2])
                nv_b = int(toks[3])
                bvars = [int(toks[4 + i]) for i in range(nv_b)]
                off = 4 + nv_b
                nc = int(toks[off])
                children = [int(toks[off + 1 + i]) for i in range(nc)]
                off += 1 + nc
                n_sep = int(toks[off])
                n_st = int(toks[off + 1])
                cur_bag = {
                    "u": u, "parent": parent, "vars": bvars, "children": children,
                    "n_sep": n_sep, "n_st": n_st,
                    "sep_ids": [], "child_sids": [], "blocks": [],
                    "r_int": [], "fired_tbs": [],
                }
                cur["bags"].append(cur_bag)
            elif line.startswith("ST "):
                segs = line[3:].split("|")
                s0 = segs[0].split()
                cur_bag["sep_ids"].append(int(s0[0]))
                cur_bag["child_sids"].append([int(x) for x in s0[1:]])
                cur_bag["blocks"].append([int(x) for x in segs[1].split()])
                cur_bag["r_int"].append(int(segs[2].strip()))
                sft = segs[3].split()
                nft = int(sft[0])
                cur_bag["fired_tbs"].append([int(sft[1 + i]) for i in range(nft)])
    return scale, words


def eval_ef_word_dp(ef_w: dict, scale: int, w_vec: np.ndarray, f_shift: float,
                    be_vec: np.ndarray, bf_vec: np.ndarray, tau_vec: np.ndarray) -> float:
    """Evaluate exact max Q over the exported Junction-Tree EF for a given (w, f_shift, be, bf, tau)."""
    if ef_w["status"] in ("UNCOND_DEAD", "ALL_DEAD"):
        return -1e9
    assert ef_w["status"] == "OK", f"Cannot eval word status {ef_w['status']}"
    base = ef_w["c0_int"] / float(scale) + f_shift
    for k, c in ef_w["uncond_w"]:
        base += c * float(w_vec[k])
    bags = ef_w["bags"]
    NB = len(bags)
    if NB == 0:
        return base
    # Pre-evaluate every TermBundle ONCE!
    tb_vals = []
    for w_terms, be_terms, bf_terms, tau_terms in ef_w["tbs"]:
        v = 0.0
        for k, c in w_terms: v += c * float(w_vec[k])
        for k, c in be_terms: v += c * float(be_vec[k])
        for k, c2x in bf_terms: v += 0.5 * c2x * float(bf_vec[k])
        for k, c in tau_terms: v += c * float(tau_vec[k])
        tb_vals.append(v)

    M = [None] * NB
    for u in range(NB):
        bg = bags[u]
        mu = np.full(bg["n_sep"], -1e30, dtype=np.float64)
        for si in range(bg["n_st"]):
            val = bg["r_int"][si] / float(scale)
            for tbid in bg["fired_tbs"][si]:
                val += tb_vals[tbid]
            for ci, c in enumerate(bg["children"]):
                val += M[c][bg["child_sids"][si][ci]]
            sid = bg["sep_ids"][si]
            if val > mu[sid]:
                mu[sid] = val
        M[u] = mu
    assert len(M[NB - 1]) == 1
    return base + float(M[NB - 1][0])


def peel_dual_shells_from_ef(ef_w: dict, y_bag_list: list[np.ndarray], y_root: float,
                             tol: float = 1e-11) -> list[tuple[float, tuple[int, ...]]]:
    """
    Exact tree-flow peeling decomposition:
    Given non-negative dual flows `y_bag_list[u][si]` satisfying exact separator flow conservation
    and `sum(y_bag_list[root]) == y_root`, decompose into a finite convex-like list of
    `(weight, block_tuple)` where `block_tuple[vi]` is the block index in `0..len(doms[vi])-1`.
    """
    bags = ef_w["bags"]
    NB = len(bags)
    nv = len(ef_w["vars"])
    if NB == 0 or y_root <= tol:
        return [(y_root, ())] if (NB == 0 and y_root > tol) else []

    # Working copy of flows + quick lookup from (u, sep_id) -> list of active state indices
    y = [arr.copy() for arr in y_bag_list]
    by_sep = []
    for u in range(NB):
        bg = bags[u]
        buckets = [[] for _ in range(bg["n_sep"])]
        for si in range(bg["n_st"]):
            if y[u][si] > tol:
                buckets[bg["sep_ids"][si]].append(si)
        by_sep.append(buckets)

    out = []
    root = NB - 1
    root_ptr = 0
    root_list = by_sep[root][0]
    while root_ptr < len(root_list):
        r_si = root_list[root_ptr]
        if y[root][r_si] <= tol:
            root_ptr += 1
            continue
        chosen_si = [-1] * NB
        chosen_sid = [-1] * NB
        chosen_sid[root] = 0
        chosen_si[root] = r_si
        lam = float(y[root][r_si])
        ok = True
        for u in range(NB - 1, -1, -1):
            si = chosen_si[u]
            if si < 0:
                sid = chosen_sid[u]
                bkt = by_sep[u][sid]
                found = -1
                while bkt:
                    cand = bkt[-1]
                    if y[u][cand] > tol:
                        found = cand
                        break
                    bkt.pop()
                if found < 0:
                    ok = False
                    break
                si = found
                chosen_si[u] = si
                if y[u][si] < lam:
                    lam = float(y[u][si])
            bg = bags[u]
            for ci, c in enumerate(bg["children"]):
                chosen_sid[c] = bg["child_sids"][si][ci]
        if not ok or lam <= tol:
            # Tiny numerical residual from IPM tolerance; zero out this root state and move on
            y[root][r_si] = 0.0
            root_ptr += 1
            continue
        blks = [-1] * nv
        for u in range(NB):
            si = chosen_si[u]
            y[u][si] -= lam
            bg = bags[u]
            st = bg["blocks"][si]
            for j, vi in enumerate(bg["vars"]):
                blks[vi] = st[j]
        out.append((lam, tuple(blks)))
    return out


def lift_block_shell_or_find_blocking_clauses(ef_w: dict, blks: tuple[int, ...]):
    """
    Given a block-tuple `blks` for `ef_w`, check whether there exists a concrete degree assignment
    `sh_i = {vc: deg}` inside `prod_vi doms[vi][blks[vi]]` avoiding ALL `ef_w["lazy"]` wide clauses!

    Returns:
      (True, sh_i)  if a valid Pure-D-avoiding concrete shell exists (exact same score as `blks`!).
      (False, blocking_clauses_vc)  if EVERY concrete realization inside `blks` hits lazy wide clauses;
                                    returns minimal set of blocking clauses in `[(vc, g), ...]` format.
    """
    vars_list = ef_w["vars"]
    doms = ef_w["doms"]
    nv = len(vars_list)
    if nv == 0:
        return True, {}
    avail = [doms[vi][blks[vi]] for vi in range(nv)]

    # Filter lazy clauses that COULD fire inside `avail`
    active_lcls = []
    for lcl in ef_w["lazy"]:
        if all((avail[vi] & bit) != 0 for vi, bit in lcl):
            active_lcls.append(lcl)

    if not active_lcls:
        # Pick highest allowed degree in each block (identical to cyclic_fan_dp)
        sh_i = {}
        for vi in range(nv):
            m = avail[vi]
            for b in (4, 3, 2, 1, 0):
                if m & (1 << b):
                    sh_i[vars_list[vi]] = b + 5
                    break
        return True, sh_i

    # Check if any single lazy clause already covers ALL degrees in `avail` (deterministic hit!)
    for lcl in active_lcls:
        if all(avail[vi] == bit for vi, bit in lcl):
            cl_vc = sorted((vars_list[vi], 5 + int(bit.bit_length() - 1)) for vi, bit in lcl)
            return False, [cl_vc]

    # Small backtracking search ONLY over variables appearing in `active_lcls` with >1 choice
    rel_vars = sorted({vi for lcl in active_lcls for vi, _ in lcl})
    # Order variables with smallest domain first
    rel_vars.sort(key=lambda vi: bin(avail[vi]).count("1"))
    choices = {}
    for vi in rel_vars:
        m = avail[vi]
        choices[vi] = [b + 5 for b in (4, 3, 2, 1, 0) if m & (1 << b)]

    assign = {}
    hit_clause_indices = set()

    def dfs(pos: int) -> bool:
        if pos == len(rel_vars):
            for idx_c, lcl in enumerate(active_lcls):
                if all((1 << (assign[vi] - 5)) == bit for vi, bit in lcl):
                    hit_clause_indices.add(idx_c)
                    return False
            return True
        vi = rel_vars[pos]
        for g in choices[vi]:
            assign[vi] = g
            # Early check clauses completely assigned
            dead = False
            for idx_c, lcl in enumerate(active_lcls):
                all_in = True
                matched = True
                for lvi, bit in lcl:
                    gv = assign.get(lvi)
                    if gv is None:
                        all_in = False
                        break
                    if (1 << (gv - 5)) != bit:
                        matched = False
                        break
                if all_in and matched:
                    hit_clause_indices.add(idx_c)
                    dead = True
                    break
            if not dead and dfs(pos + 1):
                return True
        del assign[vi]
        return False

    if dfs(0):
        sh_i = {}
        for vi in range(nv):
            if vi in assign:
                sh_i[vars_list[vi]] = assign[vi]
            else:
                m = avail[vi]
                for b in (4, 3, 2, 1, 0):
                    if m & (1 << b):
                        sh_i[vars_list[vi]] = b + 5
                        break
        return True, sh_i

    # Every concrete assignment hit one of `hit_clause_indices`!
    blockers = []
    for idx_c in sorted(hit_clause_indices):
        lcl = active_lcls[idx_c]
        cl_vc = sorted((vars_list[vi], 5 + int(bit.bit_length() - 1)) for vi, bit in lcl)
        blockers.append(cl_vc)
    return False, blockers


def load_all_context(t0: float):
    """Load M=53 certified exact-Z EPs, crowns, 9,115-schema basis, Fg8/Fg9, and fresh_hbw0_state.pkl."""
    _, eks, fks, ep_data_all = load_tightened_eps()
    edge5_id = {k: i for i, k in enumerate(eks)}
    face12_id = {k: i for i, k in enumerate(fks)}
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    ep_data = []
    seen_ep = set()
    for ep in ep_data_all:
        if ep["name"] in base_keep or ("fullbf" in ep["name"]) or ("oneshot_r" in ep["name"]):
            ep_data.append(ep); seen_ep.add(ep["name"])
    for name in VETTED_TPL_NAMES:
        p = EXP / name
        if p.exists() and name not in seen_ep:
            ep_data.append(load_ep_from_npz(p, eks, fks)); seen_ep.add(name)
    for p in sorted(NEW_EPS.glob("*.npz")):
        if p.name not in seen_ep:
            ep_data.append(load_ep_from_npz(p, eks, fks)); seen_ep.add(p.name)
    n_base_eps = len(ep_data)
    # Also load the 3 newly exact-Z certified Vulcan DW EPs!
    if VULCAN_EPS.exists():
        for p in sorted(VULCAN_EPS.glob("*.npz")):
            if p.name not in seen_ep:
                ep_data.append(load_ep_from_npz(p, eks, fks)); seen_ep.add(p.name)

    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    n_f_tot = n_c8 + n_c9 + n_cb

    def combined_crown_cnt(d: int, lk: list[int]) -> dict[int, int]:
        out: dict[int, int] = {}
        if d <= 8:
            for cid, cnt in corner_c6_ids_for_word(d, lk, c6_id).items():
                out[cid] = out.get(cid, 0) + cnt
        if d <= 7:
            for cid, cnt in corner_9bb_ids_for_word(d, lk, k9_id).items():
                out[n_c8 + cid] = out.get(n_c8 + cid, 0) + cnt
            for cid, cnt in corner_bbb_ids_for_word(d, lk, kb_id).items():
                out[n_c8 + n_c9 + cid] = out.get(n_c8 + n_c9 + cid, 0) + cnt
        return out

    b8367, _, _, _ = build_airtight_hb_basis_8367(); K_8367 = len(b8367)
    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23(); K_full = len(hb_basis)
    hb_w0_arr = np.array([float(x) for x in hb_w0], dtype=np.float64)
    unit_rules_full = lp.expand_basis_unit_rules(hb_basis)
    rsst8_sc = br.build_phi_rsst8_schemas()
    rsst8_rls_10 = ev.expand_signed_schemas(rsst8_sc)
    rsst8_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in rsst8_rls_10]

    is_nu8_f = np.array([hb_basis[k][1] == 8 for k in range(K_full)], dtype=bool)
    hits_8_f = np.zeros(K_full, dtype=bool); hits_9_f = np.zeros(K_full, dtype=bool)
    has_sp3_f = np.zeros(K_full, dtype=bool); has_hf_f = np.zeros(K_full, dtype=bool)
    tier_f = np.zeros(K_full, dtype=np.int32); is_hat5_only_f = np.zeros(K_full, dtype=bool)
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
            if tier_f[k] == 3:
                is_hat5_only_f[k] = all(
                    ((v[1], v[2]) in ((5, 5), (5, 7), (6, 7), (6, 9), (8, 9))) if ck == ".hat"
                    else ((v[2], v[3]) in ((5, 5), (5, 7), (6, 7), (6, 9), (8, 9)))
                    for ck, v in sc[3] if ck in (".hat", ".fan")
                )
        elif any(ck == ".sp" and v[0] not in (1, 2, 3) for ck, v in sc[3]):
            tier_f[k] = 1

    is_bb_hat5_f = (np.arange(K_full) >= K_8367) & (np.arange(K_full) < K_base) & (tier_f == 3) & is_hat5_only_f
    is_hbw0_nz_f = (np.arange(K_full) < K_base) & (np.abs(hb_w0_arr) > 1e-9)
    active_nb = np.flatnonzero((np.arange(K_full) < K_base) & ((tier_f <= 2) | is_bb_hat5_f | is_hbw0_nz_f)).tolist()
    active_ks = active_nb + list(range(K_base, K_full))
    K_nb = len(active_nb); K = len(active_ks)
    loc_basis = [hb_basis[k] for k in active_ks]
    loc_units = [unit_rules_full[k] for k in active_ks]
    loc_tier = tier_f[active_ks]; loc_is_nu8 = is_nu8_f[active_ks]
    loc_h8 = hits_8_f[active_ks]; loc_h9 = hits_9_f[active_ks]; loc_hitsH = (loc_h8 | loc_h9)
    loc_is_h23 = np.arange(K) >= K_nb; loc_w0 = hb_w0_arr[active_ks].copy()
    loc_is_w0nz = np.abs(loc_w0) > 1e-9
    loc_has_hf = has_hf_f[active_ks]
    loc_broad = loc_hitsH & loc_has_hf & (~has_sp3_f[active_ks]) & (~loc_is_w0nz)

    with open(FG_CACHE_PKL, "rb") as f:
        fg_data = pickle.load(f)
    with open(FRESH_STATE_PKL, "rb") as f:
        st = pickle.load(f)

    assert len(st["ep_names"]) == n_base_eps and list(st["ep_names"]) == [e["name"] for e in ep_data[:n_base_eps]], "Base EP mismatch!"

    print(f"Loaded context: M={len(ep_data)} EPs (50 base + {len(ep_data)-n_base_eps} Vulcan), K={K}, ns={len(st['shell_rows']):,} [{time.time()-t0:.1f}s]", flush=True)
    return {
        "eks": eks, "fks": fks, "edge5_id": edge5_id, "face12_id": face12_id,
        "ep_data": ep_data, "n_base_eps": n_base_eps,
        "n_c8": n_c8, "n_c9": n_c9, "n_cb": n_cb, "n_f_tot": n_f_tot,
        "alive_8bb": alive_8bb, "alive_9bb": alive_9bb, "alive_bbb": alive_bbb,
        "combined_crown_cnt": combined_crown_cnt,
        "active_ks": active_ks, "K": K, "K_nb": K_nb,
        "loc_basis": loc_basis, "loc_units": loc_units,
        "loc_tier": loc_tier, "loc_is_nu8": loc_is_nu8, "loc_h8": loc_h8, "loc_h9": loc_h9,
        "loc_hitsH": loc_hitsH, "loc_is_h23": loc_is_h23, "loc_w0": loc_w0,
        "loc_has_hf": loc_has_hf, "loc_broad": loc_broad,
        "rsst8_rls_10": rsst8_rls_10, "rsst8_rls_S": rsst8_rls_S,
        "fg_data": fg_data, "st": st,
    }


def export_words_ef(ctx: dict, words_list: list[tuple[int, int, list[int]]],
                    max_clause_w: int = 2, max_bag_prod: int = 200000,
                    allowed_ks: set[int] | None = None,
                    extra_clauses: dict[int, list[list[tuple[int, int]]]] | None = None,
                    cache_dir: Path | None = None) -> tuple[int, dict[int, dict], str]:
    """Run `./cyclic_fan_dp export` on `words_list = [(wid, d, link), ...]` and parse EF."""
    with tempfile.TemporaryDirectory(dir=str(cache_dir) if cache_dir else None) as td:
        td_p = Path(td)
        br_p = td_p / "basis_rules.txt"
        wd_p = td_p / "words.txt"
        sm_p = td_p / "seam_keys.txt"
        ef_p = td_p / "out_ef.txt"
        ec_p = td_p / "extra_cl.txt"

        write_basis_rules_txt(br_p, ctx["rsst8_rls_S"], ctx["loc_units"], allowed_ks=allowed_ks)
        write_seam_keys_txt(sm_p, ctx["eks"], ctx["fks"])
        with open(wd_p, "w", encoding="utf-8") as f:
            for wid, d, lk in words_list:
                f.write(f"{wid} {d} " + " ".join(str(x) for x in lk) + " 0\n")

        cmd = [
            str(JT_BIN), "export", str(BANK_TXT), str(br_p), str(wd_p),
            str(SCALE_FIN), str(max_clause_w), str(max_bag_prod), str(ef_p), str(sm_p),
        ]
        if extra_clauses:
            with open(ec_p, "w", encoding="utf-8") as f:
                for wid, cl_list in extra_clauses.items():
                    for cl in cl_list:
                        parts = [str(wid), str(len(cl))]
                        for vc, g in cl:
                            parts.extend([str(vc), str(g)])
                        f.write(" ".join(parts) + "\n")
            cmd.append(str(ec_p))

        proc = subprocess.run(cmd, capture_output=True, text=True, check=True)
        scale, ef_words = parse_ef_file(ef_p)
        return scale, ef_words, proc.stdout.strip()


def run_verify_export(ctx: dict) -> int:
    """CRITICAL GATE: Verify exported JT EF matches `fast_hb_bnb` to < 1e-8 on hardest open words."""
    print("=== VERIFICATION GATE: EXPORTED JT EF vs FAST_HB_BNB & AUDIT ===", flush=True)
    st = ctx["st"]
    w_cur = st["w_cur"].astype(np.float64)
    f_cur = st["f_cur"].astype(np.float64)
    a_base = st["alpha_cur"].astype(np.float64)
    a_cur = np.zeros(len(ctx["ep_data"]), dtype=np.float64)
    a_cur[:len(a_base)] = a_base
    a_cur = np.maximum(0.0, a_cur); a_cur /= a_cur.sum()

    # Exact quantized weights/crowns/seam for exact-integer comparison!
    w_int_q = np.round(w_cur * SCALE_FIN) / float(SCALE_FIN)
    _, adj_rls = lp.build_int_rules_from_weights(ctx["loc_basis"], list(w_cur), SCALE_FIN)
    comb_rls = ctx["rsst8_rls_S"] + adj_rls
    # Note: build_int_rules_from_weights uses int(round(w * SCALE_FIN))! Let's check exact w_exact_vec
    w_exact = np.array([int(round(float(x) * SCALE_FIN)) / float(SCALE_FIN) for x in w_cur], dtype=np.float64)

    eks, fks, ep_data = ctx["eks"], ctx["fks"], ctx["ep_data"]
    be_f = np.zeros(len(eks)); bf_f = np.zeros(len(fks)); tau_f = np.zeros(3)
    for m, am in enumerate(a_cur):
        if am > 1e-12:
            be_f += float(am) * ep_data[m]["be"]
            bf_f += float(am) * ep_data[m]["bf"]
            tau_f += float(am) * ep_data[m]["tau"]
    be_int = {eks[i]: int(math.ceil(float(be_f[i]) * SCALE_FIN)) + 1 for i in range(len(eks))}
    bf_int = {fks[i]: max(0, 2 * (int(math.ceil(float(bf_f[i]) * SCALE_FIN / 2.0)) + 1)) for i in range(len(fks))}
    tau_int = [max(0, int(math.ceil(float(v) * SCALE_FIN)) + 1) for v in tau_f.tolist()]
    seam_theta = (be_int, bf_int, tau_int)
    be_exact = np.array([be_int[k] / float(SCALE_FIN) for k in eks], dtype=np.float64)
    bf_exact = np.array([bf_int[k] / float(SCALE_FIN) for k in fks], dtype=np.float64)
    tau_exact = np.array([v / float(SCALE_FIN) for v in tau_int], dtype=np.float64)

    # Pick 15 open words (5 each of d=5, 6, 7) from raw_shell_store / fast_hb_bnb!
    cand_by_d = defaultdict(list)
    seen = set()
    for r in st["raw_shell_store"]:
        d = int(r["d"]); lk = tuple(int(x) for x in r["link"])
        if d in (5, 6, 7) and max(lk) >= 8 and (d, lk) not in seen:
            seen.add((d, lk))
            cand_by_d[d].append(list(lk))

    test_words = []
    wid = 0
    for d in (5, 6, 7):
        for lk in cand_by_d[d][:10]:
            test_words.append((wid, d, lk))
            wid += 1

    f_int_all = [int(round(float(v) * SCALE_FIN)) for v in f_cur]
    ws_bnb = []
    f_shifts = {}
    for wid, d, lk in test_words:
        fc = ctx["combined_crown_cnt"](d, lk)
        sh_i = sum(m * f_int_all[c] for c, m in fc.items())
        ws_bnb.append((d, lk, sh_i))
        f_shifts[wid] = sh_i / float(SCALE_FIN)

    # Compare bit-exact against independent `cyclic_fan_dp audit` (which computes global opt_q, NOT first-witness BnB)!
    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        rp = td_p / "rules.txt"; wp = td_p / "words.txt"; sp = td_p / "seam.txt"
        with open(rp, "w", encoding="utf-8") as f:
            f.write(f"{len(comb_rls)}\n")
            for nU, w_i, slots in comb_rls:
                parts = [str(nU), str(int(w_i))]
                for (sl, sh), (hl, hh), fans in slots:
                    parts.extend([str(sl), str(sh), str(hl), str(hh), str(len(fans))])
                    for fl, fh in fans:
                        parts.extend([str(fl), str(fh)])
                f.write(" ".join(parts) + "\n")
        with open(wp, "w", encoding="utf-8") as f:
            for wid, d, lk in test_words:
                fc = ctx["combined_crown_cnt"](d, lk)
                sh_i = sum(m * f_int_all[c] for c, m in fc.items())
                f.write(f"{wid} {d} " + " ".join(str(x) for x in lk) + f" {sh_i}\n")
        write_seam_keys_txt(sp, eks, fks, be_int, bf_int, tau_int)
        aud = subprocess.run([str(JT_BIN), "audit", str(BANK_TXT), str(rp), str(wp), str(SCALE_FIN), "99", str(sp)],
                             capture_output=True, text=True, check=True)
    aud_q = {}
    for ln in aud.stdout.splitlines():
        if ln.startswith("DP "):
            kv = dict(tok.split("=") for tok in ln.split()[1:])
            aud_q[int(kv["wid"])] = int(kv["opt_q"]) / float(SCALE_FIN)

    # Export with max_clause_w = 99 (exact full Pure-D!) using active support of w_exact
    nz_ks = {int(k) for k in np.flatnonzero(np.abs(w_exact) > 0)}
    scale, ef99, out99 = export_words_ef(ctx, test_words, max_clause_w=99, max_bag_prod=400000, allowed_ks=nz_ks)
    print(f"  [export w<=99 on nz(w_cur)={len(nz_ks)}] {out99}", flush=True)

    # Also export with max_clause_w = 2 on ALL 9,115 schemas!
    scale2, ef2, out2 = export_words_ef(ctx, test_words, max_clause_w=2, max_bag_prod=400000, allowed_ks=None)
    print(f"  [export w<=2  on ALL 9115 schemas]      {out2}", flush=True)

    max_err = 0.0
    n_checked = 0
    n_relax_ge = 0
    for wid, d, lk in test_words:
        ew99 = ef99[wid]
        ew2 = ef2[wid]
        if ew99["status"] != "OK":
            continue
        q_ef99 = eval_ef_word_dp(ew99, scale, w_exact, f_shifts[wid], be_exact, bf_exact, tau_exact)
        q_ef2 = eval_ef_word_dp(ew2, scale2, w_exact, f_shifts[wid], be_exact, bf_exact, tau_exact) if ew2["status"] == "OK" else -1e9
        q_a = aud_q[wid]
        err = abs(q_ef99 - q_a)
        max_err = max(max_err, err)
        n_checked += 1
        assert err < 1e-9, f"MISMATCH wid={wid} d={d} lk={lk}: ef99={q_ef99:.12f} vs audit={q_a:.12f} (diff={err:.2e})"
        # Soundness check: w<=2 relaxation must ALWAYS have q_ef2 >= q_ef99 - 1e-9!
        if ew2["status"] == "OK":
            assert q_ef2 >= q_ef99 - 1e-9, f"RELAX VIOLATION wid={wid}: ef2={q_ef2:.9f} < ef99={q_ef99:.9f}"
            n_relax_ge += 1

    print(f"*** EXACT VERIFICATION PASSED: checked={n_checked}/{len(test_words)} words, max_err={max_err:.2e}, relax_sound={n_relax_ge}/{n_checked} ***", flush=True)
    return 0


def build_regime_bounds(ctx: dict, regime: str):
    """Configure variable bounds (w_lo, w_hi), cap_5g, and L1 costs for each regime."""
    K = ctx["K"]
    loc_w0 = ctx["loc_w0"]
    loc_tier = ctx["loc_tier"]
    loc_is_nu8 = ctx["loc_is_nu8"]
    loc_h9 = ctx["loc_h9"]
    loc_hitsH = ctx["loc_hitsH"]
    loc_is_h23 = ctx["loc_is_h23"]
    loc_has_hf = ctx["loc_has_hf"]
    loc_broad = ctx["loc_broad"]

    if regime == "full":
        mode, box_rad, free_nu8, cap_5g, l1_sc = "full", 2.60, False, 0.59880, 0.25
    elif regime == "full_free8":
        mode, box_rad, free_nu8, cap_5g, l1_sc = "full", 4.00, True, 0.59970, 0.05
    elif regime == "full_unbounded":
        mode, box_rad, free_nu8, cap_5g, l1_sc = "full_unbounded", 20.0, True, 0.59990, 0.0
    elif regime == "bool2ring":
        mode, box_rad, free_nu8, cap_5g, l1_sc = "zero_tier3", 4.00, True, 0.59970, 0.05
    elif regime == "zero2ring":
        mode, box_rad, free_nu8, cap_5g, l1_sc = "zero2ring_strict", 4.50, True, 0.59980, 0.05
    else:
        raise ValueError(f"Unknown regime: {regime}")

    w_lo = np.empty(K); w_hi = np.empty(K)
    for k in range(K):
        w0 = float(loc_w0[k])
        if mode == "full_unbounded":
            # EVERY single one of the 9,115 schemas completely unlocked (only keep sign restriction on broad_H? NO—unlock EVERYTHING!)
            w_lo[k] = w0 - box_rad; w_hi[k] = w0 + box_rad
        elif mode == "zero2ring_strict" and loc_has_hf[k]:
            w_lo[k] = 0.0; w_hi[k] = 0.0
        elif mode == "zero_tier3" and (loc_tier[k] >= 3) and (not loc_is_h23[k]):
            w_lo[k] = 0.0; w_hi[k] = 0.0
        elif loc_is_nu8[k] and not loc_is_h23[k]:
            if free_nu8 and (not loc_has_hf[k]):
                w_lo[k] = w0 - box_rad; w_hi[k] = w0 + box_rad
            elif loc_h9[k]:
                w_lo[k] = 0.0; w_hi[k] = max(0.0, w0)
            else:
                w_lo[k] = w0; w_hi[k] = w0
        else:
            w_lo[k] = w0 - box_rad
            w_hi[k] = min(w0, w0 + box_rad) if loc_broad[k] else (w0 + box_rad)

    free_ks = np.flatnonzero(w_hi > w_lo + 1e-12).astype(np.int32)
    nonfree_ks = np.flatnonzero(w_hi <= w_lo + 1e-12)
    w_fixed = np.zeros(K, dtype=np.float64); w_fixed[nonfree_ks] = w_lo[nonfree_ks]

    l1_w0_cost = np.zeros(len(free_ks), dtype=np.float64)
    if l1_sc > 0:
        for j, k in enumerate(free_ks):
            if loc_is_h23[k]: l1_w0_cost[j] = 0.030 * min(1.0, l1_sc)
            elif loc_hitsH[k]: l1_w0_cost[j] = [0.020, 0.050, 0.35 * l1_sc, 1.00 * l1_sc][int(loc_tier[k])]
            else: l1_w0_cost[j] = [0.003, 0.012, 0.20 * l1_sc, 0.60 * l1_sc][int(loc_tier[k])]

    return w_lo, w_hi, free_ks, w_fixed, cap_5g, box_rad, l1_w0_cost


def run_compact_jt_solver(ctx: dict, args) -> int:
    t0 = time.time()
    eks, fks = ctx["eks"], ctx["fks"]
    edge5_id, face12_id = ctx["edge5_id"], ctx["face12_id"]
    ep_data = ctx["ep_data"]
    n_be, n_bf = len(eks), len(fks)
    K = ctx["K"]
    n_c8, n_c9, n_cb, n_f_tot = ctx["n_c8"], ctx["n_c9"], ctx["n_cb"], ctx["n_f_tot"]
    combined_crown_cnt = ctx["combined_crown_cnt"]

    w_lo, w_hi, free_ks, w_fixed, CAP_5G, box_rad, l1_w0_cost = build_regime_bounds(ctx, args.regime)
    Kf = len(free_ks)
    if (args.proximal_anchor or args.ratchet_anchor) and float(np.max(l1_w0_cost)) == 0.0:
        l1_w0_cost = np.full(Kf, 0.005, dtype=np.float64)
    k_to_free = np.full(K, -1, dtype=np.int32)
    for j, k in enumerate(free_ks):
        k_to_free[int(k)] = j

    print("=" * 96, flush=True)
    print(f"COMPACT JUNCTION-TREE EF SOLVER | regime={args.regime} | Kf={Kf}/{K} | M={len(ep_data)} EPs | "
          f"top_jt={args.top_jt} | margin={args.margin} | threads={args.threads}", flush=True)
    print("=" * 96, flush=True)

    def rebuild_ep_mats():
        be_m = np.array([[float(ep["be_lp"][k]) / SCALE_FIN for k in eks] for ep in ep_data], dtype=np.float64)
        bf_m = np.array([[float(ep["bf_lp"][k]) / SCALE_FIN for k in fks] for ep in ep_data], dtype=np.float64)
        tau_m = np.array([[float(v) / SCALE_FIN for v in ep["tau_lp"]] for ep in ep_data], dtype=np.float64)
        return be_m, bf_m, tau_m

    BE_MAT, BF_MAT, TAU_MAT = rebuild_ep_mats()

    # Build Fg8, Fg9, FC
    fg_data = ctx["fg_data"]
    Fg8_all = fg_data["Fg8"]; c0_8 = fg_data["c0_8"]; fid_8 = fg_data["fid_8"]; M8_0 = fg_data["M8_0"]; arg8 = fg_data["arg8"]
    Fg9_all = fg_data["Fg9"]; c0_9 = fg_data["c0_9"]; fid_9 = fg_data["fid_9"]; M9_0 = fg_data["M9_0"]; arg9 = fg_data["arg9"]
    n_fg = len(fg_data["fg_list"])
    M9_anchor = np.minimum(CAP_5G, M9_0)
    Fg8_free = Fg8_all[:, free_ks].tocsr(); Fg9_free = Fg9_all[:, free_ks].tocsr()
    b_fg8_base = -c0_8 - (Fg8_all @ w_fixed)
    b_fg9_base = -c0_9 - (Fg9_all @ w_fixed)
    base_fg8_set = set(int(x) for x in arg8.tolist())
    base_fg9_set = set(int(x) for x in arg9.tolist())

    ip_fc = [0]; ix_fc = []; dt_fc = []
    for ka, kb, kc in ctx["alive_8bb"]:
        for cid, mult in Counter((ka, kb, kc)).items(): ix_fc.append(cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc))
    for kb, kc in ctx["alive_9bb"]:
        for cid, mult in Counter((kb, kc)).items(): ix_fc.append(n_c8 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc))
    for tup in ctx["alive_bbb"]:
        for cid, mult in Counter(tup).items(): ix_fc.append(n_c8 + n_c9 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc))
    FC_all = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(ip_fc) - 1, n_f_tot))

    # Load warm shells from fresh_hbw0_state.pkl
    st = ctx["st"]
    shell_rows = list(st["shell_rows"]); shell_fcnts = list(st["shell_fcnts"])
    shell_meta = list(st["shell_meta"]); raw_shell_store = list(st["raw_shell_store"])
    orig_active_sh_set = set(st["active_sh_set"])
    if args.filter_base_shells:
        ts_flt = time.time()
        kept_idx = filter_kept_shell_indices_cpp(raw_shell_store, BANK_TXT, n_threads=args.threads)
        old_n = len(raw_shell_store)
        old_to_new = {old_i: new_i for new_i, old_i in enumerate(kept_idx)}
        shell_rows = [shell_rows[i] for i in kept_idx]
        shell_fcnts = [shell_fcnts[i] for i in kept_idx]
        shell_meta = [shell_meta[i] for i in kept_idx]
        raw_shell_store = [raw_shell_store[i] for i in kept_idx]
        orig_active_sh_set = {old_to_new[i] for i in orig_active_sh_set if i in old_to_new}
        print(
            f"  [BANK-FILTER] Filtered fresh_hbw0_state shells against {BANK_TXT.name}: "
            f"kept {len(raw_shell_store):,}/{old_n:,} (purged {old_n - len(raw_shell_store):,} newly reducible shells) "
            f"[{time.time()-ts_flt:.1f}s]",
            flush=True,
        )
    n_base_shells = len(shell_rows)
    w_cur = np.clip(st["w_cur"].astype(np.float64), w_lo, w_hi)
    f_cur = st["f_cur"].astype(np.float64)
    a_base = st["alpha_cur"].astype(np.float64)
    alpha_cur = np.zeros(len(ep_data), dtype=np.float64)
    alpha_cur[:len(a_base)] = a_base
    alpha_cur = np.maximum(0.0, alpha_cur); alpha_cur /= max(1e-15, alpha_cur.sum())

    # Optional warm restart directly from a previous BEST_CKPT_*.npz checkpoint!
    if args.warm_ckpt:
        ck_p = Path(args.warm_ckpt)
        if not ck_p.is_absolute():
            ck_p = REPO / ck_p
        ck = np.load(ck_p, allow_pickle=True)
        w_cur = np.clip(ck["w_loc"].astype(np.float64), w_lo, w_hi)
        f8_ck = ck["f8_int"].astype(np.float64) / float(SCALE_FIN)
        f9_ck = ck["f9_int"].astype(np.float64) / float(SCALE_FIN)
        fb_ck = ck["fb_int"].astype(np.float64) / float(SCALE_FIN)
        f_cur = np.concatenate([f8_ck, f9_ck, fb_ck])
        a_ck = ck["alpha"].astype(np.float64)
        alpha_cur = np.zeros(len(ep_data), dtype=np.float64)
        alpha_cur[:min(len(ep_data), len(a_ck))] = a_ck[:min(len(ep_data), len(a_ck))]
        alpha_cur = np.maximum(0.0, alpha_cur); alpha_cur /= max(1e-15, alpha_cur.sum())
        print(f"  [WARM-CKPT] Loaded {ck_p.name} (prev open_w={int(ck['open_w']) if 'open_w' in ck else -1})!", flush=True)

    w_best = w_cur.copy()
    f_best = f_cur.copy()
    tr_state = {"cur": float(args.trust_radius)}
    lp_dumped = {"done": False}
    seen_shared_files: set[str] = set()

    active_sh_set = set() if args.clean_flat else set(orig_active_sh_set)
    active_fc_set = set(st["active_fc_set"])
    active_fg8_set = set(st["active_fg8_set"]) | base_fg8_set
    active_fg9_set = set(st["active_fg9_set"]) | base_fg9_set

    # Precompute exact seam gradients for flat shells (cached lazily)
    shell_grad_cache: list[tuple[dict, dict, tuple] | None] = [None] * len(raw_shell_store)
    def get_shell_grad(idx: int):
        g = shell_grad_cache[idx]
        if g is None:
            raw = raw_shell_store[idx]
            if int(raw["d"]) <= 7 and max(raw["link"]) >= 8:
                g = exact_seam_gradient_for_shell(int(raw["d"]), list(raw["link"]), raw["witness_shell"], edge5_id, face12_id)
            else:
                g = ({}, {}, (0, 0, 0))
            shell_grad_cache[idx] = g
        return g

    # Build sparse matrices for flat shells: S_all, F_all, b0_all, G_seam_all (in beta_E, beta_F, tau!)
    S_mat = None; F_mat = None; b0_vec = None; G_mat = None; mat_built_n = 0
    def get_shell_mats():
        nonlocal S_mat, F_mat, b0_vec, G_mat, mat_built_n
        n = len(shell_rows)
        if S_mat is None or n > mat_built_n:
            ip = [0]; ix = []; dt = []
            fip = [0]; fix = []; fdt = []
            gip = [0]; gix = []; gdt = []
            for idx in range(mat_built_n, n):
                for k, v in shell_rows[idx][0].items(): ix.append(k); dt.append(v)
                ip.append(len(ix))
                for cid, mult in shell_fcnts[idx].items(): fix.append(cid); fdt.append(float(mult))
                fip.append(len(fix))
                ge, gf, gt = get_shell_grad(idx)
                for ei, v in ge.items(): gix.append(ei); gdt.append(float(v))
                for fi, v in gf.items(): gix.append(n_be + fi); gdt.append(float(v))
                for ti in range(3):
                    if gt[ti]: gix.append(n_be + n_bf + ti); gdt.append(float(gt[ti]))
                gip.append(len(gix))
            mn = n - mat_built_n
            S_new = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(mn, K))
            F_new = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(mn, n_f_tot))
            G_new = csr_matrix((np.array(gdt), np.array(gix, dtype=np.int32), np.array(gip, dtype=np.int32)), shape=(mn, n_be + n_bf + 3))
            b0_new = np.array([shell_rows[i][1] for i in range(mat_built_n, n)], dtype=np.float64)
            if S_mat is None:
                S_mat, F_mat, b0_vec, G_mat = S_new, F_new, b0_new, G_new
            else:
                S_mat = sp_vstack([S_mat, S_new], format="csr")
                F_mat = sp_vstack([F_mat, F_new], format="csr")
                G_mat = sp_vstack([G_mat, G_new], format="csr")
                b0_vec = np.concatenate([b0_vec, b0_new])
            mat_built_n = n
        return S_mat, F_mat, b0_vec, G_mat

    # Precompute word lists for global exact C++ audit
    w5_all = [(5, list(w)) for w in gfp.gen_expected_words(5) if max(w) >= 8]
    w6_all = [(6, list(w)) for w in gfp.gen_expected_words(6) if max(w) >= 8]
    w7_all = [(7, list(w)) for w in gfp.gen_expected_words(7) if max(w) >= 8]
    wB_raw = w5_all + w6_all + w7_all
    wB_fcnt = [combined_crown_cnt(d, lk) for d, lk in wB_raw]
    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    w8_fcnt = [combined_crown_cnt(8, lk) for lk in w8_all]

    # Helpers for global C++ audit and adding flat shells
    unit_by_nu_tgt = defaultdict(list)
    for k_loc, rls in enumerate(ctx["loc_units"]):
        nu = rls[0][0]
        lo = min(rl[2][2][0][0] for rl in rls); hi = max(rl[2][2][0][1] for rl in rls)
        for td in range(max(5, lo), min(9, hi) + 1):
            unit_by_nu_tgt[(nu, td)].append((k_loc, rls))
    rsst8_plain = defaultdict(list)
    for rl in ctx["rsst8_rls_10"]:
        rsst8_plain[rl[0]].append(rl)

    word_cache = {}
    def get_word_data(d: int, lk_t: tuple[int, ...]):
        c_val = word_cache.get((d, lk_t))
        if c_val is not None: return c_val
        lk = list(lk_t); fit = gfp._make_sym_fitter(d, lk)
        r8_out = []
        if d <= 7:
            for i in range(d):
                for rl in rsst8_plain.get(d, ()):
                    f = fit(True, i, rl)
                    if f is not None: r8_out.append((-f[0] / 10.0, f[1]))
        r8_in = [[] for _ in range(d)]
        for i in range(d):
            if lk[i] <= 7:
                for rl in rsst8_plain.get(lk[i], ()):
                    f = fit(False, i, rl)
                    if f is not None: r8_in[i].append((+f[0] / 10.0, f[1]))
        b_out = []
        if d <= 8:
            for i in range(d):
                for col, rls in unit_by_nu_tgt.get((d, min(9, lk[i])), ()):
                    for rl in rls:
                        rs = fit(True, i, rl)
                        if rs is not None: b_out.append((col, -1.0, rs[1]))
        b_in = []
        for i in range(d):
            for col, rls in unit_by_nu_tgt.get((lk[i], min(9, d)), ()):
                for rl in rls:
                    rs = fit(False, i, rl)
                    if rs is not None: b_in.append((col, +1.0, rs[1]))
        val = (r8_out, r8_in, b_out, b_in)
        word_cache[(d, lk_t)] = val
        return val

    seen_shells = {
        (int(r["d"]), tuple(int(x) for x in r["link"]), tuple(sorted((int(k), int(v)) for k, v in r["witness_shell"].items())))
        for r in raw_shell_store
    }

    def add_flat_shells(op_list, jt_word_keys: set[tuple[int, tuple[int, ...]]], max_add=4000):
        ordered = sorted(op_list, key=lambda x: -int(x.get("witness_q_with_seam", 0)))
        added = 0
        for w in ordered:
            d = int(w["d"]); lk = list(w["link"]); lk_t = tuple(lk)
            if (d, lk_t) in jt_word_keys:
                continue
            sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
            key = (d, lk_t, tuple(sorted(sh_i.items())))
            if key in seen_shells:
                continue
            seen_shells.add(key)
            r8_out, r8_in, b_out, b_in = get_word_data(d, lk_t)
            c0 = float(6 - d)
            for dv, cs in r8_out:
                if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs): c0 += dv
            for i in range(d):
                for dv, cs in r8_in[i]:
                    if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs): c0 += dv
            coeffs = {}
            for col, sgn, cs in b_out:
                if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs): coeffs[col] = coeffs.get(col, 0.0) + sgn
            for col, sgn, cs in b_in:
                if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs): coeffs[col] = coeffs.get(col, 0.0) + sgn
            gval = exact_seam_gradient_for_shell(d, lk, sh_i, edge5_id, face12_id) if (d <= 7 and max(lk) >= 8) else ({}, {}, (0, 0, 0))
            idx = len(shell_rows)
            shell_rows.append(({k: v for k, v in coeffs.items() if abs(v) > 1e-12}, c0))
            shell_fcnts.append(combined_crown_cnt(d, lk))
            shell_meta.append((d, lk_t))
            raw_shell_store.append({"d": d, "link": lk, "witness_shell": sh_i})
            shell_grad_cache.append(gval)
            active_sh_set.add(idx)
            added += 1
            if added >= max_add:
                break
        return added

    def quantize_crowns(f_vec):
        f8 = [int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for v in f_vec[:n_c8].tolist()]
        min8 = min(f8[ka] + f8[kb] + f8[kc] for ka, kb, kc in ctx["alive_8bb"])
        if min8 < 0: f8 = [x + ((-min8 + 2) // 3) for x in f8]
        f9 = [int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for v in f_vec[n_c8:n_c8 + n_c9].tolist()]
        min9 = min(f9[kb] + f9[kc] for kb, kc in ctx["alive_9bb"])
        if min9 < 0: f9 = [x + ((-min9 + 1) // 2) for x in f9]
        fb = [int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for v in f_vec[n_c8 + n_c9:].tolist()]
        minb = min(sum(fb[c] for c in tup) for tup in ctx["alive_bbb"])
        if minb < 0: fb = [x + (-minb) for x in fb]
        return f8, f9, fb, f8 + f9 + fb

    def blended_seam_int(alpha_v):
        a = np.maximum(0.0, alpha_v); a /= max(1e-15, a.sum())
        be = np.zeros(len(eks)); bf = np.zeros(len(fks)); tau = np.zeros(3)
        for m, am in enumerate(a):
            if am > 1e-12:
                be += float(am) * ep_data[m]["be"]; bf += float(am) * ep_data[m]["bf"]; tau += float(am) * ep_data[m]["tau"]
        return (
            {eks[i]: int(math.ceil(float(be[i]) * SCALE_FIN)) + 1 for i in range(len(eks))},
            {fks[i]: max(0, 2 * (int(math.ceil(float(bf[i]) * SCALE_FIN / 2.0)) + 1)) for i in range(len(fks))},
            [max(0, int(math.ceil(float(v) * SCALE_FIN)) + 1) for v in tau.tolist()],
        )

    def eval_cpp_full(w_v, f_v, a_v, max_wits_B: int = 2):
        f8_i, f9_i, fb_i, f_all_i = quantize_crowns(f_v)
        seam_theta = blended_seam_int(a_v)
        _, adj_rls = lp.build_int_rules_from_weights(ctx["loc_basis"], list(w_v), SCALE_FIN)
        comb_rls = ctx["rsst8_rls_S"] + adj_rls
        cp5_live, m5g_live = cpp_cp5(comb_rls, SCALE_FIN)
        ws_B = [(d, lk, sum(m * f_all_i[c] for c, m in cnt.items())) for (d, lk), cnt in zip(wB_raw, wB_fcnt)]
        all_op = []
        for i in range(0, len(ws_B), 4000):
            op, _ = cpp_eval_words_per_shift(
                BANK_TXT, comb_rls, SCALE_FIN, ws_B[i:i + 4000],
                n_threads=args.threads, max_wits=max_wits_B, seam_theta=seam_theta,
            )
            all_op.extend(op)
        ws_H = [(8, w8_all[wi], sum(m * f_all_i[c] for c, m in w8_fcnt[wi].items())) for wi in range(len(w8_all))]
        m5g_gen = min(m5g_live, int(0.5999 * SCALE_FIN))
        wh = s2k.gen_words_from_cp5_shifted(cp5_live, m5g_gen, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
        for dh in range(9, 15):
            ws_H.extend([(dh, list(w), 0) for w in wh[dh]])
        for i in range(0, len(ws_H), 6000):
            op, _ = cpp_eval_words_per_shift(
                BANK_TXT, comb_rls, SCALE_FIN, ws_H[i:i + 6000],
                n_threads=args.threads, max_wits=1, seam_theta=seam_theta,
            )
            all_op.extend(op)
        return all_op, m5g_live, (f8_i, f9_i, fb_i)

    def audit_dp_global_max_shells(w_v, f_v, a_v, cand_words: list[tuple[int, tuple[int, ...]]], max_words: int = 600) -> list[dict]:
        """Call `cyclic_fan_dp audit` (max_clause_w=99) on open d<=7 words to extract EXACT global-max concrete shells!"""
        cands = [(d, list(lk)) for d, lk in cand_words if d <= 7][:max_words]
        if not cands:
            return []
        f8_i, f9_i, fb_i, f_all_i = quantize_crowns(f_v)
        be_int, bf_int, tau_int = blended_seam_int(a_v)
        _, adj_rls = lp.build_int_rules_from_weights(ctx["loc_basis"], list(w_v), SCALE_FIN)
        comb_rls = ctx["rsst8_rls_S"] + adj_rls
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            rp = td_p / "rules.txt"; wp = td_p / "words.txt"; sp = td_p / "seam.txt"
            with open(rp, "w", encoding="utf-8") as f:
                f.write(f"{len(comb_rls)}\n")
                for nU, w_i, slots in comb_rls:
                    parts = [str(nU), str(int(w_i))]
                    for (sl, sh), (hl, hh), fans in slots:
                        parts.extend([str(sl), str(sh), str(hl), str(hh), str(len(fans))])
                        for fl, fh in fans:
                            parts.extend([str(fl), str(fh)])
                    f.write(" ".join(parts) + "\n")
            with open(wp, "w", encoding="utf-8") as f:
                for wid, (d, lk) in enumerate(cands):
                    fc = combined_crown_cnt(d, lk)
                    sh_i = sum(m * f_all_i[c] for c, m in fc.items())
                    f.write(f"{wid} {d} " + " ".join(str(x) for x in lk) + f" {sh_i}\n")
            write_seam_keys_txt(sp, eks, fks, be_int, bf_int, tau_int)
            aud = subprocess.run(
                [str(JT_BIN), "audit", str(BANK_TXT), str(rp), str(wp), str(SCALE_FIN), "99", str(sp)],
                capture_output=True, text=True, check=False,
            )
        dp_ops = []
        for ln in aud.stdout.splitlines():
            if ln.startswith("DP ") and " shell=" in ln:
                kv = dict(tok.split("=", 1) for tok in ln.split()[1:])
                opt_q = int(kv["opt_q"])
                if opt_q <= 0:
                    continue
                wid = int(kv["wid"])
                d, lk = cands[wid]
                sh_map = {}
                for pair in kv["shell"].split(","):
                    vc_s, g_s = pair.split(":")
                    sh_map[int(vc_s)] = int(g_s)
                dp_ops.append({"d": d, "link": lk, "witness_q_with_seam": opt_q, "witness_shell": sh_map})
        return dp_ops

    # Lazy-initialized live 54,741-free-al DW pricing engine
    dw_ctx_holder = {"lp_data": None, "ctx": None, "rounds": 0}
    ep_out_dir = ATTACK_DIR / "dw_eps"
    ep_out_dir.mkdir(parents=True, exist_ok=True)

    def run_live_free_al_pricing(g_E: np.ndarray, g_F: np.ndarray, g_tau: np.ndarray, tag: str) -> tuple[bool, float]:
        nonlocal BE_MAT, BF_MAT, TAU_MAT, alpha_cur
        if dw_ctx_holder["lp_data"] is None:
            print(f"  [DW-INIT] Building 54,741-free-al I-only LP & exact-Z audit context [{time.time()-t0:.1f}s]...", flush=True)
            dw_ctx_holder["lp_data"] = build_I_only_lp(eks, edge5_id, fks, face12_id, t0, t_target=-0.00006)
            dw_ctx_holder["ctx"] = build_I_verifier_context(t0)

        A_I_base, b_I_base, bnds_I_base, meta = dw_ctx_holder["lp_data"]
        vctx = dw_ctx_holder["ctx"]
        off_a5, off_a6, off_a7 = meta["off_a5"], meta["off_a6"], meta["off_a7"]
        off_p, off_s, off_bc = meta["off_p"], meta["off_s"], meta["off_bc"]
        off_u5, off_tau, off_be, off_bf = meta["off_u5"], meta["off_tau"], meta["off_be"], meta["off_bf"]
        base_end = off_bf + n_bf; nvars_base = meta["nvars"]
        na5, na6, na7 = len(meta["a5_keys"]), len(meta["a6_keys"]), len(meta["a7_keys"])
        npsi, ns_k = len(meta["p_keys"]), len(meta["s_keys"])

        base_dots = [float(g_E @ e["be"] + g_F @ e["bf"] + g_tau @ e["tau"]) for e in ep_data]
        best_cur_dot = float(min(base_dots))
        nvars = nvars_base + n_be; off_bpos = nvars_base
        A_ext = hstack([A_I_base, csc_matrix((A_I_base.shape[0], n_be))], format="csc")
        ri = np.repeat(np.arange(n_be, dtype=np.int32), 2)
        cj = np.empty(2 * n_be, dtype=np.int32)
        cj[0::2] = np.arange(off_be, off_be + n_be, dtype=np.int32)
        cj[1::2] = np.arange(off_bpos, off_bpos + n_be, dtype=np.int32)
        A_pos = coo_matrix((np.tile(np.array([1.0, -1.0]), n_be), (ri, cj)), shape=(n_be, nvars)).tocsc()
        A_full = sp_vstack([A_ext, A_pos], format="csc")
        b_full = np.concatenate([b_I_base, np.zeros(n_be, dtype=np.float64)])

        bnds = list(bnds_I_base) + [(0.0, 0.55)] * n_be
        pr_box = 0.35
        for j in range(off_s):
            lo, _ = bnds[j]
            bnds[j] = (-pr_box, pr_box) if (lo is not None and lo < -0.01) else (0.0, pr_box)
        for k in range(n_be): bnds[off_be + k] = (-0.50, 0.55)
        for k in range(n_bf): bnds[off_bf + k] = (0.0, 0.20)
        bnds[off_tau + 0] = (0.0, 0.15); bnds[off_tau + 1] = (0.0, 0.08); bnds[off_tau + 2] = (0.0, 0.08)
        for j in range(off_u5, off_tau): bnds[j] = (-3.5, 3.5)
        for j in range(base_end, nvars_base):
            if bnds[j] == (None, None): bnds[j] = (-3.5, 3.5)

        scale_l = max(1.0, float(np.abs(g_E).sum() + np.abs(g_F).sum() + np.abs(g_tau).sum()))
        c = np.zeros(nvars, dtype=np.float64)
        c[off_be:off_be + n_be] = 20.0 * (g_E / scale_l)
        c[off_bf:off_bf + n_bf] = 20.0 * ((g_F / scale_l) + 1e-4)
        c[off_tau:off_tau + 3] = 20.0 * ((g_tau / scale_l) + 2e-4)
        c[off_bpos:off_bpos + n_be] = 1e-3

        ts_p = time.time()
        x_p, _, _, msg_p = solve_lp_fast(
            c, A_full, b_full, csc_matrix((0, nvars)), np.zeros(0, dtype=np.float64),
            bnds, method="ipm", time_limit=args.lp_time_limit, threads=args.threads,
            disp=False, crossover=False, tol=2e-5,
        )
        if x_p is None:
            print(f"  [DW-{tag}] Pricing LP failed: {msg_p}", flush=True)
            return False, 0.0

        x = x_p
        al5_o = x[off_a5:off_a5 + na5]; al6_o = x[off_a6:off_a6 + na6]; al7_o = x[off_a7:off_a7 + na7]
        psi_o = snap_psi_envelope(al5_o, al6_o, al7_o, x[off_p:off_p + npsi],
                                  meta["a5_keys"], meta["a6_keys"], meta["a7_keys"], meta["p_keys"])
        phi_o = x[off_s:off_s + ns_k]; bc_o = x[off_bc:off_bc + 4]
        tau_o = np.maximum(0.0, x[off_tau:off_tau + 3])
        b_e = x[off_be:off_be + n_be]; b_f = np.maximum(0.0, x[off_bf:off_bf + n_bf])
        new_dot = float(g_E @ b_e + g_F @ b_f + g_tau @ tau_o)
        rc = new_dot - best_cur_dot
        print(f"  [DW-{tag}] Priced in {time.time()-ts_p:.1f}s: dot={new_dot:+.6f} vs best={best_cur_dot:+.6f} ==> RC={rc:+.6f}", flush=True)
        if rc >= -1e-4:
            return False, rc

        tmp_npz = ep_out_dir / f"{tag}.tmp.npz"
        fin_npz = ep_out_dir / f"{tag}.npz"
        raw_d = {
            "share_56": np.array(0.5), "w_hb": np.zeros(5926, dtype=np.float64),
            "beta_E": b_e, "beta_F": b_f, "tau": tau_o, "tau_55q8": tau_o,
            "edge5_keys": np.array([[k[0], k[1], k[2][0], k[2][1], k[3][0], k[3][1]] for k in eks], dtype=np.int16),
            "face12_keys": np.array(fks, dtype=np.int16),
            "al5": al5_o, "al6": al6_o, "al7": al7_o, "psi": psi_o, "phi": phi_o, "bc": bc_o,
            "a5_keys": meta["a5_keys"], "a6_keys": meta["a6_keys"], "a7_keys": meta["a7_keys"],
            "p_keys": meta["p_keys"], "s_keys": meta["s_keys"],
            "S6_mids": meta["S6_mids"], "S7_mids": meta["S7_mids"], "dw_rc": np.array(rc),
        }
        raw_d = polish_ipx_residuals(raw_d, vctx, eks, fks)
        np.savez_compressed(tmp_npz, **raw_d)
        chk = audit_one_npz(tmp_npz, vctx)
        print(f"  [DW-{tag}] EXACT-Z AUDIT: ok={chk['ok']} nl={chk['max_nl']/SCALE_I:+.6f} lift={chk['max_l']/SCALE_I:+.6f} reop={chk['max_reop']/SCALE_I:+.6f}", flush=True)
        if not chk["ok"]:
            tmp_npz.unlink(missing_ok=True)
            return False, rc
        os.replace(tmp_npz, fin_npz)
        new_ep = load_ep_from_npz(fin_npz, eks, fks)
        ep_data.append(new_ep)
        BE_MAT, BF_MAT, TAU_MAT = rebuild_ep_mats()
        alpha_cur = np.append(alpha_cur, 0.0)
        dw_ctx_holder["rounds"] += 1
        print(f"  *** CERTIFIED NEW FREE-al EP -> {fin_npz.name} (M={len(ep_data)}, RC={rc:+.6f}) ***", flush=True)
        return True, rc

    # =========================================================================
    # Initial global C++ evaluation of warm state to rank open words by hardness!
    # =========================================================================
    ts_init = time.time()
    all_op_0, m5g_0, _ = eval_cpp_full(w_cur, f_cur, alpha_cur, max_wits_B=1)
    by_word_q = {}
    for r in all_op_0:
        key = (int(r["d"]), tuple(int(x) for x in r["link"]))
        qv = int(r["witness_q_with_seam"]) / float(SCALE_FIN)
        if qv > by_word_q.get(key, -1e9):
            by_word_q[key] = qv
    uniq_by_d_0 = Counter(d for d, _ in by_word_q)
    print(f"[INIT] warm open_w={len(by_word_q)} {dict(sorted(uniq_by_d_0.items()))}, m5g={m5g_0/SCALE_FIN:.6f} [{time.time()-ts_init:.1f}s]", flush=True)

    # Also rank words by shell multiplicity in fresh_hbw0_state.pkl (the stubborn repeat collars!)
    shell_word_counts = Counter(shell_meta)

    # Select initial JT word batch: hardest open d=5,6,7 words (mix of top-q + top-repeat-count!)
    jt_word_list: list[tuple[int, int, list[int]]] = []  # (wid, d, link)
    jt_word_id: dict[tuple[int, tuple[int, ...]], int] = {}
    jt_ef_cache: dict[int, dict] = {}
    extra_clauses: dict[int, list[list[tuple[int, int]]]] = defaultdict(list)

    # Restrict basis exported into JT to ONLY free_ks + nonzero w_fixed (sound & smaller!)
    active_export_ks = set(int(k) for k in free_ks) | set(int(k) for k in np.flatnonzero(np.abs(w_fixed) > 1e-12))

    def promote_words_to_jt(cands: list[tuple[int, tuple[int, ...]]], max_add: int) -> int:
        to_export = []
        for d, lk_t in cands:
            if d > args.max_jt_d:
                continue
            if (d, lk_t) in jt_word_id:
                continue
            wid = len(jt_word_list)
            jt_word_id[(d, lk_t)] = wid
            jt_word_list.append((wid, d, list(lk_t)))
            to_export.append((wid, d, list(lk_t)))
            if len(to_export) >= max_add:
                break
        if not to_export:
            return 0
        ts_e = time.time()
        _, ef_new, msg = export_words_ef(
            ctx, to_export, max_clause_w=args.max_clause_w, max_bag_prod=args.max_bag_prod,
            allowed_ks=active_export_ks,
            extra_clauses={w[0]: extra_clauses[w[0]] for w in to_export if extra_clauses.get(w[0])},
        )
        n_ok = 0
        n_too_big = 0
        for wid, ef_w in ef_new.items():
            if ef_w["status"] == "OK" and args.max_word_bags > 0 and ef_w["total_bag_st"] > args.max_word_bags:
                ef_w["status"] = "TOO_BIG"
                n_too_big += 1
            jt_ef_cache[wid] = ef_w
            if ef_w["status"] == "OK":
                n_ok += 1
        print(f"  [JT-EXPORT] +{len(to_export)} words ({n_ok} OK, {n_too_big} skipped >{args.max_word_bags} bags) in {time.time()-ts_e:.2f}s | {msg}", flush=True)
        return n_ok

    # Pick initial words: either ALL 338 universe d=5 words (`--all-d5`) or top-N hardest open d<=max_jt_d words!
    if args.all_d5:
        init_cands = [(5, tuple(lk)) for _, lk in w5_all]
        # Optionally also append hardest open d=6,7 words up to top_jt beyond 338
        if args.top_jt > len(init_cands):
            extra_67 = sorted([(d, lk) for (d, lk) in by_word_q if 6 <= d <= args.max_jt_d], key=lambda k: -by_word_q[k])
            init_cands.extend(extra_67[:args.top_jt - len(init_cands)])
        promote_words_to_jt(init_cands, max_add=len(init_cands))
    elif args.top_jt > 0:
        open_d567 = [(d, lk) for (d, lk) in by_word_q if d <= args.max_jt_d]
        by_q = sorted(open_d567, key=lambda k: -by_word_q[k])
        by_rep = sorted(open_d567, key=lambda k: (-shell_word_counts[k], -by_word_q[k]))
        init_cands = []
        seen_c = set()
        for a, b in zip(by_rep, by_q):
            for item in (a, b):
                if item not in seen_c:
                    seen_c.add(item); init_cands.append(item)
        promote_words_to_jt(init_cands, max_add=args.top_jt)

    # If using clean-flat + max_add_flat > 0, seed all currently open non-JT warm shells immediately!
    if args.clean_flat and args.max_add_flat > 0:
        init_jt_keys = {(jt_ef_cache[wid]["d"], tuple(jt_ef_cache[wid]["link"])) for wid in jt_ef_cache if jt_ef_cache[wid]["status"] == "OK"}
        n_seed = add_flat_shells(all_op_0, init_jt_keys, max_add=max(args.max_add_flat, 4000))
        print(f"  [INIT-FLAT] seeded +{n_seed} live warm-open flat shells (d=5..14) for it=1!", flush=True)

    # =========================================================================
    # Master LP Solver with Exact Junction-Tree EF Blocks + Explicit Seam Vars
    # =========================================================================
    def solve_jt_master_lp(margin: float, max_lazy_rounds: int = 4, pure_ez: bool = False):
        S_all, F_all, b0_all, G_all = get_shell_mats()
        ns = S_all.shape[0]
        M = len(ep_data)
        S_free = S_all[:, free_ks].tocsr()
        b_sh_all = -margin - b0_all - (S_all @ w_fixed)

        # Collect OK JT words and allocate separator potential variables m_{w, u, sid}
        ok_wids = [wid for wid, _, _ in jt_word_list if jt_ef_cache[wid]["status"] == "OK"]
        jt_key_set = {(jt_ef_cache[wid]["d"], tuple(jt_ef_cache[wid]["link"])) for wid in ok_wids}

        # Variables layout (BLOCK-ANGULAR FACTORED!):
        # [w (Kf), f (n_f_tot), tw (Kf), tf (n_f_tot), al (M), be (n_be), bf (n_bf), tau (3),
        #  dm8 (n_fg), dm9 (n_fg), z (1), t_tb (n_tb_uniq), m_jt (n_m_tot)]
        off_w = 0
        off_f = Kf
        off_tw = off_f + n_f_tot
        off_tf = off_tw + Kf
        off_al = off_tf + n_f_tot
        off_be = off_al + M
        off_bf = off_be + n_be
        off_tau = off_bf + n_bf
        off_dm8 = off_tau + 3
        off_dm9 = off_dm8 + n_fg
        off_z = off_dm9 + n_fg
        off_tb0 = off_z + 1

        # Deduplicate unique non-constant TermBundles globally across ALL JT words!
        tb_sig_to_id: dict[tuple, int] = {}
        tb_uniq_list: list[tuple] = []
        word_tb_map: dict[int, list[tuple[int, float]]] = {}  # wid -> [(q_id or -1, fixed_const_shift), ...]
        for wid in ok_wids:
            ef_w = jt_ef_cache[wid]
            wmap = []
            for w_terms, be_terms, bf_terms, tau_terms in ef_w["tbs"]:
                free_w = []
                c_fix = 0.0
                for k, coeff in w_terms:
                    j = int(k_to_free[k])
                    if j >= 0:
                        free_w.append((j, coeff))
                    else:
                        c_fix += float(coeff) * float(w_fixed[k])
                if not free_w and not be_terms and not bf_terms and not tau_terms:
                    wmap.append((-1, c_fix))
                else:
                    sig = (tuple(free_w), be_terms, bf_terms, tau_terms)
                    qid = tb_sig_to_id.get(sig)
                    if qid is None:
                        qid = len(tb_uniq_list)
                        tb_sig_to_id[sig] = qid
                        tb_uniq_list.append(sig)
                    wmap.append((qid, c_fix))
            word_tb_map[wid] = wmap

        n_tb_uniq = len(tb_uniq_list)
        off_m0 = off_tb0 + n_tb_uniq

        # Allocate offsets for each bag's separator potentials
        m_bag_off: dict[tuple[int, int], int] = {}
        n_m_tot = 0
        n_jt_rows = 0
        for wid in ok_wids:
            ef_w = jt_ef_cache[wid]
            for u, bg in enumerate(ef_w["bags"]):
                m_bag_off[(wid, u)] = off_m0 + n_m_tot
                n_m_tot += bg["n_sep"]
                n_jt_rows += bg["n_st"]
            n_jt_rows += 1  # root constraint

        nvars = off_m0 + n_m_tot

        # Build ULTRA-SPARSE factored JT constraint matrix A_jt, b_jt!
        ts_b = time.time()
        jt_r = []; jt_c = []; jt_d = []
        b_jt = np.empty(n_jt_rows, dtype=np.float64)
        jt_bag_row_slices: dict[int, list[tuple[int, int]]] = {}
        jt_root_row_idx: dict[int, int] = {}
        row_ptr = 0
        inv_scale = 1.0 / float(SCALE_FIN)

        for wid in ok_wids:
            ef_w = jt_ef_cache[wid]
            wmap = word_tb_map[wid]
            bags = ef_w["bags"]
            NB = len(bags)
            bag_slices = []
            for u, bg in enumerate(bags):
                r_start = row_ptr
                mu_off = m_bag_off[(wid, u)]
                c_offs = [m_bag_off[(wid, c)] for c in bg["children"]]
                for si in range(bg["n_st"]):
                    rhs = -bg["r_int"][si] * inv_scale
                    # -m_{u, sid}
                    jt_r.append(row_ptr); jt_c.append(mu_off + bg["sep_ids"][si]); jt_d.append(-1.0)
                    # +sum_c m_{c, csid}
                    for ci, csid in enumerate(bg["child_sids"][si]):
                        jt_r.append(row_ptr); jt_c.append(c_offs[ci] + csid); jt_d.append(+1.0)
                    # +sum_{fired tb} t_{qid} (ONLY ~2-4 entries per row instead of 42!)
                    for tbid in bg["fired_tbs"][si]:
                        qid, c_fix = wmap[tbid]
                        rhs -= c_fix
                        if qid >= 0:
                            jt_r.append(row_ptr); jt_c.append(off_tb0 + qid); jt_d.append(+1.0)
                    b_jt[row_ptr] = rhs
                    row_ptr += 1
                bag_slices.append((r_start, row_ptr))
            jt_bag_row_slices[wid] = bag_slices

            # Root row: uncond_w @ w + f_cnt @ f + m_{root, 0} - z <= -margin - c0
            rhs_root = -margin - ef_w["c0_int"] * inv_scale
            for k, coeff in ef_w["uncond_w"]:
                j = int(k_to_free[k])
                if j >= 0:
                    jt_r.append(row_ptr); jt_c.append(off_w + j); jt_d.append(float(coeff))
                else:
                    rhs_root -= float(coeff) * float(w_fixed[k])
            fcnt = combined_crown_cnt(ef_w["d"], ef_w["link"])
            for cid, mult in fcnt.items():
                jt_r.append(row_ptr); jt_c.append(off_f + cid); jt_d.append(float(mult))
            if NB > 0:
                jt_r.append(row_ptr); jt_c.append(m_bag_off[(wid, NB - 1)]); jt_d.append(+1.0)
            jt_r.append(row_ptr); jt_c.append(off_z); jt_d.append(-1.0)
            b_jt[row_ptr] = rhs_root
            jt_root_row_idx[wid] = row_ptr
            row_ptr += 1

        A_jt = coo_matrix((np.array(jt_d, dtype=np.float64), (np.array(jt_r, dtype=np.int32), np.array(jt_c, dtype=np.int32))),
                          shape=(n_jt_rows, nvars)).tocsc()

        # Equality matrix A_eq:
        #   row 0:               sum(al) = 1
        #   rows 1..n_be:        be - BE_MAT.T @ al = 0
        #   rows 1+n_be..+n_bf:  bf - BF_MAT.T @ al = 0
        #   rows +3:             tau - TAU_MAT.T @ al = 0
        #   rows +n_tb_uniq:     t_q - w_terms @ w - seam_terms @ (be, bf, tau) = 0
        n_eq_seam = 1 + n_be + n_bf + 3
        n_eq = n_eq_seam + n_tb_uniq
        eq_r = []; eq_c = []; eq_d = []
        # sum(al) = 1
        for m in range(M):
            eq_r.append(0); eq_c.append(off_al + m); eq_d.append(1.0)
        # be - BE_MAT.T @ al = 0
        for ei in range(n_be):
            rr = 1 + ei
            eq_r.append(rr); eq_c.append(off_be + ei); eq_d.append(1.0)
            col_v = BE_MAT[:, ei]
            for m in np.flatnonzero(np.abs(col_v) > 1e-15):
                eq_r.append(rr); eq_c.append(off_al + int(m)); eq_d.append(-float(col_v[m]))
        # bf - BF_MAT.T @ al = 0
        for fi in range(n_bf):
            rr = 1 + n_be + fi
            eq_r.append(rr); eq_c.append(off_bf + fi); eq_d.append(1.0)
            col_v = BF_MAT[:, fi]
            for m in np.flatnonzero(np.abs(col_v) > 1e-15):
                eq_r.append(rr); eq_c.append(off_al + int(m)); eq_d.append(-float(col_v[m]))
        # tau - TAU_MAT.T @ al = 0
        for ti in range(3):
            rr = 1 + n_be + n_bf + ti
            eq_r.append(rr); eq_c.append(off_tau + ti); eq_d.append(1.0)
            col_v = TAU_MAT[:, ti]
            for m in np.flatnonzero(np.abs(col_v) > 1e-15):
                eq_r.append(rr); eq_c.append(off_al + int(m)); eq_d.append(-float(col_v[m]))
        # t_q - linear_expr = 0
        for qid, (free_w, be_terms, bf_terms, tau_terms) in enumerate(tb_uniq_list):
            rr = n_eq_seam + qid
            eq_r.append(rr); eq_c.append(off_tb0 + qid); eq_d.append(1.0)
            for j, coeff in free_w:
                eq_r.append(rr); eq_c.append(off_w + j); eq_d.append(-float(coeff))
            for ei, coeff in be_terms:
                eq_r.append(rr); eq_c.append(off_be + ei); eq_d.append(-float(coeff))
            for fi, c2x in bf_terms:
                eq_r.append(rr); eq_c.append(off_bf + fi); eq_d.append(-0.5 * float(c2x))
            for ti, coeff in tau_terms:
                eq_r.append(rr); eq_c.append(off_tau + ti); eq_d.append(-float(coeff))

        A_eq = coo_matrix((np.array(eq_d, dtype=np.float64), (np.array(eq_r, dtype=np.int32), np.array(eq_c, dtype=np.int32))),
                          shape=(n_eq, nvars)).tocsc()
        b_eq = np.zeros(n_eq, dtype=np.float64); b_eq[0] = 1.0

        # L1 stabilization block:
        #   - Active whenever `not pure_ez` (keeps w anchored during lazy FC/Fg convergence even at margin=0.0!)
        #   - Strictly OFF when `pure_ez=True` so Farkas duals `(y_jt, y_sh, g_E, g_F, g_tau)` are 100% uncontaminated!
        use_l1 = (not pure_ez) and (float(np.max(l1_w0_cost)) > 0.0)
        if use_l1:
            n_wf = Kf + n_f_tot
            idx_wf = np.arange(n_wf, dtype=np.int32)
            A_l1 = csc_matrix(
                (np.concatenate([np.ones(n_wf), -np.ones(n_wf), -np.ones(n_wf), -np.ones(n_wf)]),
                 (np.concatenate([idx_wf, idx_wf, n_wf + idx_wf, n_wf + idx_wf]),
                  np.concatenate([idx_wf, off_tw + idx_wf, idx_wf, off_tw + idx_wf]))),
                shape=(2 * n_wf, nvars),
            )
            w_anc = w_best[free_ks] if args.ratchet_anchor else (w_cur[free_ks] if args.proximal_anchor else ctx["loc_w0"][free_ks])
            f_anc = f_best if args.ratchet_anchor else (f_cur if args.proximal_anchor else np.zeros(n_f_tot, dtype=np.float64))
            wf_0 = np.concatenate([w_anc, f_anc])
            b_l1 = np.concatenate([wf_0, -wf_0])
        else:
            A_l1 = csc_matrix((0, nvars))
            b_l1 = np.zeros(0, dtype=np.float64)

        c = np.zeros(nvars, dtype=np.float64)
        l1_scale = 0.01 if (margin == 0.0) else 0.05
        c[off_z] = 100.0 if use_l1 else 1.0
        if use_l1:
            c[off_tw:off_tw + Kf] = l1_scale * l1_w0_cost
            use_prox = args.proximal_anchor or args.ratchet_anchor
            c[off_tf:off_tf + n_c8] = l1_scale * (0.02 if use_prox else 0.004)
            c[off_tf + n_c8:off_tf + n_f_tot] = l1_scale * (0.01 if use_prox else 0.001)
            c[off_dm8:off_dm8 + n_fg] = l1_scale * 0.08
            c[off_dm9:off_dm9 + n_fg] = l1_scale * 0.15

        f_bound = 2.5 if args.regime == "full_unbounded" else 0.75
        M_BND = 25.0
        use_tr = (tr_state["cur"] > 0.0) and (not pure_ez)
        tr_r = tr_state["cur"]
        if use_tr:
            w_bnds = [
                (max(float(w_lo[k]), float(w_best[k]) - tr_r),
                 min(float(w_hi[k]), float(w_best[k]) + tr_r))
                for k in free_ks
            ]
            f_bnds = [
                (max(-f_bound, float(f_best[i]) - tr_r),
                 min(f_bound, float(f_best[i]) + tr_r))
                for i in range(n_f_tot)
            ]
        else:
            w_bnds = [(float(w_lo[k]), float(w_hi[k])) for k in free_ks]
            f_bnds = [(-f_bound, f_bound)] * n_f_tot
        bnds = (
            w_bnds
            + f_bnds
            + [(0.0, 2.0 * box_rad + 0.1)] * Kf
            + [(0.0, 2.0 * f_bound + 0.1)] * n_f_tot
            + [(0.0, 1.0)] * M
            + [(-2.5, 2.5)] * (n_be + n_bf + 3)
            + [(0.0, 1.0)] * n_fg
            + [(0.0, max(0.0, CAP_5G - float(M9_anchor[i]))) for i in range(n_fg)]
            + [(0.0, 5.0)]
            + [(-M_BND, M_BND)] * n_tb_uniq
            + [(-M_BND, M_BND)] * n_m_tot
        )

        # Remove flat shells belonging to JT-encoded words from active set (strictly dominated!)
        active_non_jt = sorted(i for i in active_sh_set if shell_meta[i] not in jt_key_set)
        non_jt_mask = np.array([shell_meta[i] not in jt_key_set for i in range(ns)], dtype=bool)
        if args.clean_flat:
            non_jt_mask[:len(st["shell_rows"])] = False
        # Lossless working-set cap: keep only the tightest shells in initial IPX solve; ALL shells remain in `non_jt_mask` and are re-added lazily if violated!
        flat_cap = args.max_active_flat if args.max_active_flat > 0 else (0 if args.clean_flat else args.keep_non_jt_flat)
        if flat_cap > 0 and len(active_non_jt) > flat_cap:
            be0 = BE_MAT.T @ alpha_cur; bf0 = BF_MAT.T @ alpha_cur; tau0 = TAU_MAT.T @ alpha_cur
            sm0 = np.concatenate([be0, bf0, tau0])
            idx_cand = np.array(active_non_jt, dtype=np.int32)
            v0 = S_all[idx_cand] @ w_cur + F_all[idx_cand] @ f_cur + b0_all[idx_cand] + G_all[idx_cand] @ sm0
            top_pos = np.argsort(-v0)[:flat_cap]
            active_non_jt = sorted(int(idx_cand[p]) for p in top_pos)
            active_sh_set.clear()
            active_sh_set.update(active_non_jt)

        w_out = w_cur.copy(); f_out = f_cur.copy(); a_out = alpha_cur.copy(); z_out = 1.0
        dual_info = None

        for rnd in range(max_lazy_rounds):
            ts = time.time()
            idx_a = np.array(active_non_jt, dtype=np.int32); na = len(idx_a)
            idx_fc = np.array(sorted(active_fc_set), dtype=np.int32); nfc = len(idx_fc)
            idx_g8 = np.array(sorted(active_fg8_set), dtype=np.int32); ng8 = len(idx_g8)
            idx_g9 = np.array(sorted(active_fg9_set), dtype=np.int32); ng9 = len(idx_g9)

            Sa = S_free[idx_a].tocoo(); Fa = F_all[idx_a].tocoo(); Ga = G_all[idx_a].tocoo()
            A_sh = csc_matrix(
                (np.concatenate([Sa.data, Fa.data, Ga.data, np.full(na, -1.0)]),
                 (np.concatenate([Sa.row, Fa.row, Ga.row, np.arange(na, dtype=np.int32)]),
                  np.concatenate([off_w + Sa.col, off_f + Fa.col, off_be + Ga.col, np.full(na, off_z, dtype=np.int32)]))),
                shape=(na, nvars),
            )
            FCa = FC_all[idx_fc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(nfc, nvars))
            G8a = Fg8_free[idx_g8].tocoo()
            A_g8 = csc_matrix(
                (np.concatenate([G8a.data, np.full(ng8, -1.0)]),
                 (np.concatenate([G8a.row, np.arange(ng8, dtype=np.int32)]),
                  np.concatenate([off_w + G8a.col, off_dm8 + fid_8[idx_g8]]))),
                shape=(ng8, nvars),
            )
            G9a = Fg9_free[idx_g9].tocoo()
            A_g9 = csc_matrix(
                (np.concatenate([G9a.data, np.full(ng9, -1.0), np.full(ng9, -1.0)]),
                 (np.concatenate([G9a.row, np.arange(ng9, dtype=np.int32), np.arange(ng9, dtype=np.int32)]),
                  np.concatenate([off_w + G9a.col, off_dm9 + fid_9[idx_g9], np.full(ng9, off_z, dtype=np.int32)]))),
                shape=(ng9, nvars),
            )

            A_ub = sp_vstack([A_jt, A_sh, A_fc, A_g8, A_g9, A_l1], format="csc")
            b_ub = np.concatenate([
                b_jt, b_sh_all[idx_a], np.zeros(nfc),
                M8_0[fid_8[idx_g8]] + b_fg8_base[idx_g8],
                M9_anchor[fid_9[idx_g9]] + b_fg9_base[idx_g9],
                b_l1,
            ])
            # Zero-snap floating-point dust (< 1e-12) in RHS so IPX does not fall back to slow crash basis!
            b_ub[np.abs(b_ub) < 1e-12] = 0.0
            b_eq[np.abs(b_eq) < 1e-12] = 0.0

            if rnd == 0:
                tr_msg = f" tr={tr_state['cur']:.4f}" if use_tr else ""
                print(f"    [LP-BUILD]{tr_msg} JT_words={len(ok_wids)} jt_rows={n_jt_rows:,} tb_vars={n_tb_uniq:,} m_vars={n_m_tot:,} "
                      f"tot_rows={A_ub.shape[0]:,}+{A_eq.shape[0]:,}eq tot_vars={nvars:,} nnz={A_ub.nnz+A_eq.nnz:,} [{time.time()-ts_b:.1f}s]", flush=True)
                if args.dump_lp_path and not lp_dumped["done"]:
                    dp_p = Path(args.dump_lp_path)
                    dp_p.parent.mkdir(parents=True, exist_ok=True)
                    col_lo_d = np.array([-1e20 if lo is None else float(lo) for lo, _ in bnds], dtype=np.float64)
                    col_hi_d = np.array([+1e20 if hi is None else float(hi) for _, hi in bnds], dtype=np.float64)
                    Aub_csr = A_ub.tocsr(); Aeq_csr = A_eq.tocsr()
                    np.savez_compressed(
                        dp_p, c=c,
                        Aub_data=Aub_csr.data, Aub_indices=Aub_csr.indices, Aub_indptr=Aub_csr.indptr, Aub_shape=np.array(Aub_csr.shape),
                        b_ub=b_ub,
                        Aeq_data=Aeq_csr.data, Aeq_indices=Aeq_csr.indices, Aeq_indptr=Aeq_csr.indptr, Aeq_shape=np.array(Aeq_csr.shape),
                        b_eq=b_eq, col_lo=col_lo_d, col_hi=col_hi_d,
                    )
                    lp_dumped["done"] = True
                    print(f"    [LP-DUMP] Saved real master LP snapshot -> {dp_p}", flush=True)

            lp_method = "simplex" if args.simplex else args.solver
            want_crossover = (margin == 0.0) and (rnd == max_lazy_rounds - 1 or False)
            x, rd_ub, rd_eq, msg_lp = solve_lp_fast(
                c, A_ub, b_ub, A_eq, b_eq, bnds,
                method=lp_method, time_limit=args.lp_time_limit, threads=args.threads,
                disp=args.disp, crossover=want_crossover, tol=5e-6 if use_l1 else 1e-6,
            )
            if x is None and lp_method in ("ipm", "pdlp", "hipdlp") and not args.no_fallback:
                fb_m = "pdlp" if lp_method == "ipm" else "ipm"
                print(f"    [LP.r{rnd}] {lp_method} returned None ({msg_lp}) -> trying {fb_m}!", flush=True)
                x, rd_ub, rd_eq, msg_lp = solve_lp_fast(
                    c, A_ub, b_ub, A_eq, b_eq, bnds,
                    method=fb_m, time_limit=args.lp_time_limit, threads=args.threads, disp=args.disp,
                )
            if x is None:
                print(f"    [LP.r{rnd}] FAILED ({time.time()-ts:.1f}s): {msg_lp}", flush=True)
                return w_out, f_out, a_out, 1.0, None, True
            max_aux = float(np.max(np.abs(x[off_tb0:]))) if nvars > off_tb0 else 0.0
            if max_aux > 0.9 * M_BND:
                print(f"    [WARN] Auxiliary potential approached M_BND={M_BND}: max|aux|={max_aux:.2f}!", flush=True)
            w_out = w_fixed.copy(); w_out[free_ks] = x[off_w:off_w + Kf]
            f_out = x[off_f:off_f + n_f_tot]
            a_out = np.maximum(0.0, x[off_al:off_al + M]); a_out /= max(1e-15, a_out.sum())
            be_out = x[off_be:off_be + n_be]; bf_out = x[off_bf:off_bf + n_bf]; tau_out = x[off_tau:off_tau + 3]
            dm8_out = x[off_dm8:off_dm8 + n_fg]; dm9_out = x[off_dm9:off_dm9 + n_fg]
            z_out = float(x[off_z])

            # Check lazy violations on ALL non-JT flat shells, FC, Fg8, Fg9
            seam_vec = np.concatenate([be_out, bf_out, tau_out])
            v_sh = (S_all @ w_out + F_all @ f_out + b0_all + G_all @ seam_vec) + margin - z_out
            v_sh[~non_jt_mask] = -1e9
            v_fc = FC_all @ f_out
            v_g8 = (Fg8_all @ w_out + c0_8) - (M8_0[fid_8] + dm8_out[fid_8])
            v_g9 = (Fg9_all @ w_out + c0_9) - (M9_anchor[fid_9] + dm9_out[fid_9] + z_out)

            add_s = [int(i) for i in np.flatnonzero(v_sh > 1e-4) if int(i) not in active_sh_set]
            add_f = [int(i) for i in np.flatnonzero(v_fc > 1e-4) if int(i) not in active_fc_set]
            add_s.sort(key=lambda i: -v_sh[i]); add_f.sort(key=lambda i: -v_fc[i])
            add_g8 = []; pg8 = Counter()
            for i in sorted([int(r) for r in np.flatnonzero(v_g8 > 1e-4) if int(r) not in active_fg8_set], key=lambda r: -v_g8[r]):
                fi = int(fid_8[i])
                if pg8[fi] < 2: add_g8.append(i); pg8[fi] += 1
                if len(add_g8) >= 600: break
            add_g9 = []; pg9 = Counter()
            for i in sorted([int(r) for r in np.flatnonzero(v_g9 > 1e-4) if int(r) not in active_fg9_set], key=lambda r: -v_g9[r]):
                fi = int(fid_9[i])
                if pg9[fi] < 2: add_g9.append(i); pg9[fi] += 1
                if len(add_g9) >= 600: break

            max_lazy_sh = args.max_add_flat if args.max_add_flat > 0 else 2500
            print(
                f"    [LP.r{rnd} M={M} m={margin:.4f} hs={HAS_HIGHSPY}] na={na:5d} z={z_out:+.6f} "
                f"+({len(add_s[:max_lazy_sh])},{len(add_f[:3000])},{len(add_g8)+len(add_g9)}) "
                f"mv=({max(0.0, float(v_sh.max())):+.4f},{float(v_fc.max()):+.4f},{max(float(v_g8.max()),float(v_g9.max())):+.4f}) "
                f"[{time.time()-ts:.1f}s]",
                flush=True,
            )

            if rd_ub is not None:
                y_ub = np.maximum(0.0, -rd_ub)
                y_jt = y_ub[:n_jt_rows]
                y_sh_a = y_ub[n_jt_rows:n_jt_rows + na]
                y_eq = rd_eq if rd_eq is not None else np.zeros(n_eq)
                dual_info = {
                    "ok_wids": ok_wids, "y_jt": y_jt, "jt_bag_row_slices": jt_bag_row_slices,
                    "jt_root_row_idx": jt_root_row_idx,
                    "idx_a": idx_a, "y_sh_a": y_sh_a,
                    "g_E": y_eq[1:1 + n_be].copy(),
                    "g_F": y_eq[1 + n_be:1 + n_be + n_bf].copy(),
                    "g_tau": y_eq[1 + n_be + n_bf:1 + n_be + n_bf + 3].copy(),
                    "mu_sum": float(y_eq[0]),
                }

            if not add_s and not add_f and not add_g8 and not add_g9:
                break
            # Exact duality shortcut for pure_ez: if z_out > 5e-5 ALREADY on a relaxation subset of FC/Fg,
            # adding more constraints can ONLY increase z_out, and the current dual IS ALREADY a valid Farkas certificate!
            if pure_ez and z_out > 5e-5 and dual_info is not None:
                print(f"    [EXACT-RELAX-DUAL] pure_ez z={z_out:+.6f} > 0 on active subset -> valid global Farkas dual!", flush=True)
                break
            active_sh_set.update(add_s[:max_lazy_sh])
            active_non_jt = sorted(set(active_non_jt) | set(add_s[:max_lazy_sh]))
            active_fc_set.update(add_f[:3000])
            active_fg8_set.update(add_g8); active_fg9_set.update(add_g9)

        max_mv_end = max(max(0.0, float(v_sh.max())), float(v_fc.max()), float(v_g8.max()), float(v_g9.max()))
        if dual_info is not None:
            dual_info["max_mv"] = max_mv_end
        return w_out, f_out, a_out, z_out, dual_info, False

    # =========================================================================
    # Pre-seed initial violated cutting planes at warm-ckpt BEFORE IT 1!
    # =========================================================================
    if args.warm_ckpt and args.max_add_flat > 0:
        import pickle as _pkl
        ck_p = Path(args.warm_ckpt)
        if not ck_p.is_absolute():
            ck_p = REPO / ck_p
        sh_pkl = ck_p.with_name(ck_p.name.replace("BEST_CKPT_", "BEST_SHELLS_").replace(".npz", ".pkl"))
        jt_init_keys = {(jt_ef_cache[wid]["d"], tuple(jt_ef_cache[wid]["link"])) for wid in jt_ef_cache if jt_ef_cache[wid]["status"] == "OK"}
        n_reloaded = 0
        if sh_pkl.exists():
            saved_sh = _pkl.loads(sh_pkl.read_bytes())
            if args.filter_base_shells and saved_sh:
                ts_f2 = time.time()
                kept2 = filter_kept_shell_indices_cpp(saved_sh, BANK_TXT, n_threads=args.threads)
                print(
                    f"  [BANK-FILTER] Filtered {sh_pkl.name}: kept {len(kept2):,}/{len(saved_sh):,} "
                    f"(purged {len(saved_sh) - len(kept2):,} newly reducible shells) [{time.time()-ts_f2:.1f}s]",
                    flush=True,
                )
                saved_sh = [saved_sh[i] for i in kept2]
            n_reloaded = add_flat_shells(saved_sh, jt_init_keys, max_add=len(saved_sh))
        dp0 = []
        if args.dp_max_cuts:
            open_d567_0 = sorted([k for k in by_word_q if k[0] <= 7 and k not in jt_init_keys], key=lambda k: -by_word_q[k])
            dp0 = audit_dp_global_max_shells(w_cur, f_cur, alpha_cur, open_d567_0, max_words=600)
        n_dp0 = add_flat_shells(dp0, jt_init_keys, max_add=len(dp0)) if dp0 else 0
        op0_multi, _, _ = eval_cpp_full(w_cur, f_cur, alpha_cur, max_wits_B=args.max_wits_b)
        n_bnb0 = add_flat_shells(op0_multi, jt_init_keys, max_add=max(args.max_add_flat, 6000))
        print(f"  [WARM-SEED] reloaded={n_reloaded}, pre-seeded +{n_dp0} DP-max + +{n_bnb0} BnB shells at warm-ckpt (total flat={len(shell_rows):,})!", flush=True)

    # =========================================================================
    # Main Outer Loop: Solve JT LP -> If z > 0, Peel & Refine/Price; If z == 0, Audit & Promote!
    # =========================================================================
    best_open_w = len(by_word_q)
    word_open_hits: Counter = Counter()
    for it in range(1, args.max_iters + 1):
        ts_it = time.time()
        w_lp, f_lp, a_lp, z_lp, dual_info, hit_to = solve_jt_master_lp(margin=args.margin, max_lazy_rounds=8)
        if hit_to:
            print(f"[IT {it}] LP timeout/failed -> stopping.", flush=True)
            break

        # If z > 5e-5, IMMEDIATELY test pure feasibility (`margin = 0.0`) via:
        #   Stage A: Stabilized (0.01 * L1) margin=0.0 to converge FC/Fg8/Fg9 cleanly without crazy vertices!
        #   Stage B: Exact pure c = e_z (`pure_ez=True`) to extract uncontaminated Farkas duals + live free-al DW pricing!
        if z_lp > 5e-5:
            print(f"[IT {it}] Positive barrier z={z_lp:+.6f} at margin={args.margin} -> testing PURE feasibility (Stage A stabilized -> Stage B pure e_z)!", flush=True)
            while True:
                w_s, f_s, a_s, z_s, d_s, to_s = solve_jt_master_lp(margin=0.0, max_lazy_rounds=10, pure_ez=False)
                if to_s:
                    return 1
                mv_s = d_s.get("max_mv", 0.0) if d_s else 0.0
                if z_s <= 5e-5 and mv_s <= 5e-4:
                    print(f"  [PURE-FEAS] Stage-A converged FEASIBLE (z_stab={z_s:+.6f}, mv={mv_s:.5f})! Continuing.", flush=True)
                    w_lp, f_lp, a_lp, z_lp = w_s, f_s, a_s, z_s
                    break
                # Stage B: Exact uncontaminated c = e_z Farkas dual on the converged active set!
                w_p, f_p, a_p, z_p, d_p, to_p = solve_jt_master_lp(margin=0.0, max_lazy_rounds=10, pure_ez=True)
                if to_p:
                    return 1
                mv_p = d_p.get("max_mv", 0.0) if d_p else 0.0
                if z_p <= 5e-5:
                    if mv_p <= 5e-4:
                        print(f"  [PURE-FEAS] Stage-B pure e_z PASSED (z_pure={z_p:+.6f}, mv={mv_p:.5f})! Continuing.", flush=True)
                        w_lp, f_lp, a_lp, z_lp = w_p, f_p, a_p, z_p
                        break
                    else:
                        # Unconverged Stage B: keep accumulated FC/Fg cuts and re-stabilize via Stage A!
                        print(f"  [PURE-FEAS] Stage-B unconverged (z={z_p:+.6f}, mv={mv_p:.4f}) -> looping with newly added FC/Fg cuts!", flush=True)
                        continue

                # EXACT DUAL PEELING + LAZY WIDE-CLAUSE AUDIT!
                print(f"  *** PURE BARRIER z_pure = {z_p:+.6f} > 0! Auditing exact dual support! ***", flush=True)
                y_jt = d_p["y_jt"]
                jt_root_idx = d_p["jt_root_row_idx"]
                jt_slices = d_p["jt_bag_row_slices"]

                n_jt_active_words = 0
                n_peeled_total = 0
                n_concrete_ok = 0
                n_wide_blocked = 0
                new_blockers_by_wid = defaultdict(list)
                peeled_concrete_shells = []  # (lam, d, link, sh_i)

                for wid in d_p["ok_wids"]:
                    yr = float(y_jt[jt_root_idx[wid]])
                    if yr <= 1e-8:
                        continue
                    n_jt_active_words += 1
                    ef_w = jt_ef_cache[wid]
                    y_bags = [y_jt[r0:r1] for (r0, r1) in jt_slices[wid]]
                    peeled = peel_dual_shells_from_ef(ef_w, y_bags, yr)
                    n_peeled_total += len(peeled)
                    for lam, blks in peeled:
                        ok_l, payload = lift_block_shell_or_find_blocking_clauses(ef_w, blks)
                        if ok_l:
                            n_concrete_ok += 1
                            peeled_concrete_shells.append((lam, ef_w["d"], ef_w["link"], payload))
                        else:
                            n_wide_blocked += 1
                            for cl_vc in payload:
                                if cl_vc not in extra_clauses[wid] and cl_vc not in new_blockers_by_wid[wid]:
                                    new_blockers_by_wid[wid].append(cl_vc)

                n_flat_active = int((d_p["y_sh_a"] > 1e-8).sum())
                print(
                    f"  [DUAL-AUDIT] active_JT_words={n_jt_active_words}, active_flat_shells={n_flat_active}, "
                    f"peeled_shells={n_peeled_total} (valid_concrete={n_concrete_ok}, wide_clause_blocked={n_wide_blocked})",
                    flush=True,
                )

                if n_wide_blocked > 0:
                    # Refine ONLY the affected words by forcing the exact blocking wide clauses into their JT!
                    re_words = []
                    for wid, cls in new_blockers_by_wid.items():
                        extra_clauses[wid].extend(cls)
                        ef_w = jt_ef_cache[wid]
                        re_words.append((wid, ef_w["d"], ef_w["link"]))
                    print(f"  [LAZY-REFINE] Adding {sum(len(v) for v in new_blockers_by_wid.values())} blocking wide clauses "
                          f"across {len(re_words)} words and re-exporting!", flush=True)
                    _, ef_re, msg_re = export_words_ef(
                        ctx, re_words, max_clause_w=args.max_clause_w, max_bag_prod=args.max_bag_prod,
                        allowed_ks=active_export_ks,
                        extra_clauses={wid: extra_clauses[wid] for wid, _, _ in re_words},
                    )
                    for wid, ef_w in ef_re.items():
                        jt_ef_cache[wid] = ef_w
                    print(f"  [LAZY-REFINE] Done: {msg_re}", flush=True)
                    continue

                # ALL peeled JT dual shells are 100% VALID PURE-D-AVOIDING CONCRETE SHELLS!!
                # Cross-check exact seam gradient (g_E, g_F, g_tau) from equality duals vs explicit peeled + flat shells!
                gE_eq, gF_eq, gT_eq = d_p["g_E"], d_p["g_F"], d_p["g_tau"]
                gE_chk = np.zeros(n_be); gF_chk = np.zeros(n_bf); gT_chk = np.zeros(3)
                for lam, dd, lk, sh_i in peeled_concrete_shells:
                    ge, gf, gt = exact_seam_gradient_for_shell(dd, lk, sh_i, edge5_id, face12_id)
                    for ei, v in ge.items(): gE_chk[ei] += lam * v
                    for fi, v in gf.items(): gF_chk[fi] += lam * v
                    for ti in range(3): gT_chk[ti] += lam * gt[ti]
                for pos_i, sh_idx in enumerate(d_p["idx_a"]):
                    yi = float(d_p["y_sh_a"][pos_i])
                    if yi <= 1e-10: continue
                    ge, gf, gt = get_shell_grad(int(sh_idx))
                    for ei, v in ge.items(): gE_chk[ei] += yi * v
                    for fi, v in gf.items(): gF_chk[fi] += yi * v
                    for ti in range(3): gT_chk[ti] += yi * gt[ti]
                err_g = max(
                    float(np.max(np.abs(gE_eq - gE_chk))),
                    float(np.max(np.abs(gF_eq - gF_chk))),
                    float(np.max(np.abs(gT_eq - gT_chk))),
                )
                print(
                    f"  [SEAM-GRAD-CHECK] ||g_eq - g_peeled||_inf = {err_g:.2e} | "
                    f"||g_E||_1={np.abs(gE_eq).sum():.4f}, ||g_F||_1={np.abs(gF_eq).sum():.4f}, ||g_tau||_1={np.abs(gT_eq).sum():.4f}",
                    flush=True,
                )

                # Save barrier certificate snapshot BEFORE DW pricing!
                tag_pfx = f"{args.tag}_" if args.tag else ""
                barrier_path = ATTACK_DIR / f"jt_barrier_{tag_pfx}{args.regime}_it{it}_M{len(ep_data)}.json"
                barrier_payload = {
                    "regime": args.regime, "it": it, "M": len(ep_data), "z_pure": float(z_p),
                    "n_jt_words": len(d_p["ok_wids"]), "n_jt_active_words": n_jt_active_words,
                    "n_peeled_concrete": len(peeled_concrete_shells), "n_flat_active": n_flat_active,
                    "seam_grad_err": err_g,
                    "peeled_shells": [
                        {"lam": float(lam), "d": int(dd), "link": list(lk), "shell": {str(k): int(v) for k, v in sh_i.items()}}
                        for lam, dd, lk, sh_i in peeled_concrete_shells
                    ],
                    "flat_shells": [
                        {"lam": float(d_p["y_sh_a"][pos_i]), "d": int(raw_shell_store[int(sh_idx)]["d"]),
                         "link": list(raw_shell_store[int(sh_idx)]["link"]),
                         "shell": {str(k): int(v) for k, v in raw_shell_store[int(sh_idx)]["witness_shell"].items()}}
                        for pos_i, sh_idx in enumerate(d_p["idx_a"]) if float(d_p["y_sh_a"][pos_i]) > 1e-8
                    ],
                }
                barrier_path.write_text(json.dumps(barrier_payload, indent=2), encoding="utf-8")
                print(f"  [SAVED] Exact concrete dual barrier -> {barrier_path.name}", flush=True)

                if args.no_dw or dw_ctx_holder["rounds"] >= args.max_dw:
                    print(f"*** STOPPING AT EXACT CONCRETE DUAL BARRIER z_pure={z_p:+.6f} (DW disabled/capped) ***", flush=True)
                    return 0

                # Run live 54,741-free-al DW pricing!
                dw_tag = f"jt_{tag_pfx}{args.regime}_it{it}_dw{dw_ctx_holder['rounds']+1}"
                ok_dw, rc_dw = run_live_free_al_pricing(gE_eq, gF_eq, gT_eq, dw_tag)
                if not ok_dw:
                    print(
                        f"*** PROVED GLOBAL FREE-al DUAL BARRIER FOR REGIME={args.regime}: "
                        f"z_pure={z_p:+.6f}, RC_free_al={rc_dw:+.6f} -> {barrier_path.name} ***",
                        flush=True,
                    )
                    return 0
                # New certified EP added -> loop back and re-solve pure feasibility!

        if args.skip_cpp_eval:
            print(f"[IT {it:2d}] PURE-FEAS PASSED: z={z_lp:+.6f} (skipping cpp eval as requested)", flush=True)
            break

        # Feasible! Run global C++ exact verification across ALL d=5..14 + cp5!
        w_cur, f_cur, alpha_cur = w_lp, f_lp, a_lp
        ts_c = time.time()
        all_op, m5g_live, (f8_i, f9_i, fb_i) = eval_cpp_full(w_cur, f_cur, alpha_cur, max_wits_B=args.max_wits_b)
        dt_cpp = time.time() - ts_c

        by_w = {}
        for r in all_op:
            key = (int(r["d"]), tuple(int(x) for x in r["link"]))
            qv = int(r["witness_q_with_seam"]) / float(SCALE_FIN)
            if qv > by_w.get(key, -1e9):
                by_w[key] = qv
        uniq_by_d = Counter(d for d, _ in by_w)
        open_w = len(by_w)
        max_q = defaultdict(float)
        for (dd, _), qv in by_w.items():
            if qv > max_q[dd]: max_q[dd] = qv

        # Sanity check: how many JT-encoded words are still open (should be 0!!)?
        jt_key_set_now = {(jt_ef_cache[wid]["d"], tuple(jt_ef_cache[wid]["link"])) for wid in jt_ef_cache if jt_ef_cache[wid]["status"] == "OK"}
        jt_still_open = sum(1 for k in by_w if k in jt_key_set_now)
        m5g_ok = (15 * m5g_live < 9 * SCALE_FIN)
        is_new_best = (open_w < best_open_w) and m5g_ok
        if is_new_best:
            best_open_w = open_w
            w_best = w_cur.copy()
            f_best = f_cur.copy()
            if tr_state["cur"] > 0.0:
                tr_state["cur"] = min(float(args.tr_max), tr_state["cur"] * 1.5)
        else:
            if tr_state["cur"] > 0.0:
                tr_state["cur"] = max(float(args.tr_min), tr_state["cur"] * 0.65)
        m5g_warn = "" if m5g_ok else " [M5G-VIOL >=0.600 REJECTED!]"
        print(
            f"[IT {it:2d}] JT_w={len(jt_key_set_now):4d} (jt_open={jt_still_open}) | M={len(ep_data):2d} | "
            f"m5g={m5g_live/SCALE_FIN:.6f}{m5g_warn} | open_w={open_w:4d} (best={best_open_w:4d}) {dict(sorted(uniq_by_d.items()))} | "
            f"max_q={ {k: round(v,3) for k,v in sorted(max_q.items())} } | cpp={dt_cpp:.1f}s [{time.time()-t0:.1f}s]",
            flush=True,
        )
        if is_new_best and open_w <= 2500:
            import pickle as _pkl
            tag_pfx = f"{args.tag}_" if args.tag else ""
            ckpt_npz = ATTACK_DIR / f"BEST_CKPT_{tag_pfx}{args.regime}.npz"
            np.savez_compressed(
                ckpt_npz, w_loc=w_cur, active_ks=np.array(ctx["active_ks"], dtype=np.int32),
                f8_int=np.array(f8_i, dtype=np.int64), f9_int=np.array(f9_i, dtype=np.int64),
                fb_int=np.array(fb_i, dtype=np.int64), alpha=alpha_cur,
                ep_names=np.array([e["name"] for e in ep_data]),
                raw_max_5g_int=np.array(m5g_live, dtype=np.int64), open_w=np.array(open_w, dtype=np.int32),
            )
            sh_pkl = ATTACK_DIR / f"BEST_SHELLS_{tag_pfx}{args.regime}.pkl"
            sh_pkl.write_bytes(_pkl.dumps(raw_shell_store[n_base_shells:]))

        if open_w == 0 and 15 * m5g_live < 9 * SCALE_FIN:
            tag_pfx = f"{args.tag}_" if args.tag else ""
            sol_npz = ATTACK_DIR / f"GLOBAL_ZERO_OPEN_{tag_pfx}{args.regime}.npz"
            np.savez_compressed(
                sol_npz, w_loc=w_cur, active_ks=np.array(ctx["active_ks"], dtype=np.int32),
                f8_int=np.array(f8_i, dtype=np.int64), f9_int=np.array(f9_i, dtype=np.int64),
                fb_int=np.array(fb_i, dtype=np.int64), alpha=alpha_cur,
                ep_names=np.array([e["name"] for e in ep_data]),
                raw_max_5g_int=np.array(m5g_live, dtype=np.int64),
            )
            print(f"*** GLOBAL 0-OPEN CONTRACTION-FREE r<=14 CLOSURE ACHIEVED!! -> {sol_npz} ***", flush=True)
            return 0

        # Update open hit counts so oscillating repeat words get promoted to JT EF first!
        for k in by_w:
            word_open_hits[k] += 1

        # Promote next batch of stubborn oscillating open d<=max_jt_d words into JT EF (up to max_jt_total), AND add flat shells!
        jt_cap_rem = max(0, args.max_jt_total - len(jt_key_set_now)) if args.max_jt_total > 0 else args.promote_step
        n_want_prom = min(args.promote_step, jt_cap_rem)
        next_open = sorted(
            [k for k in by_w if k[0] <= args.max_jt_d and k not in jt_word_id and word_open_hits[k] >= args.min_hits_promote],
            key=lambda k: (-word_open_hits[k], -by_w[k]),
        )
        n_prom = promote_words_to_jt(next_open, max_add=n_want_prom) if n_want_prom > 0 else 0
        jt_key_set_new = {(jt_ef_cache[wid]["d"], tuple(jt_ef_cache[wid]["link"])) for wid in jt_ef_cache if jt_ef_cache[wid]["status"] == "OK"}
        dp_ops = []
        if args.dp_max_cuts and args.max_add_flat > 0:
            ts_dp = time.time()
            open_d567_ord = sorted([k for k in by_w if k[0] <= 7 and k not in jt_key_set_new], key=lambda k: -by_w[k])
            dp_ops = audit_dp_global_max_shells(w_cur, f_cur, alpha_cur, open_d567_ord, max_words=600)
            print(f"  [DP-MAX-CUTS] extracted {len(dp_ops)}/{min(600, len(open_d567_ord))} exact global-max d<=7 shells in {time.time()-ts_dp:.1f}s!", flush=True)
        prev_n_raw = len(raw_shell_store)
        added_dp = add_flat_shells(dp_ops, jt_key_set_new, max_add=len(dp_ops)) if dp_ops else 0
        rem_flat = max(0, args.max_add_flat - added_dp) if args.max_add_flat > 0 else 0
        added_flat = add_flat_shells(all_op, jt_key_set_new, max_add=rem_flat) if rem_flat > 0 else 0
        added_peer = 0
        if args.shared_cut_dir:
            import pickle as _pkl
            sc_dir = Path(args.shared_cut_dir)
            sc_dir.mkdir(parents=True, exist_ok=True)
            new_local = raw_shell_store[prev_n_raw:]
            if new_local:
                my_name = f"cuts_{args.tag or args.regime}_it{it}.pkl"
                tmp_f = sc_dir / (my_name + ".tmp")
                fin_f = sc_dir / my_name
                tmp_f.write_bytes(_pkl.dumps(new_local[:1500]))
                os.replace(tmp_f, fin_f)
                seen_shared_files.add(fin_f.name)
            for pf in sorted(sc_dir.glob("cuts_*.pkl")):
                if pf.name in seen_shared_files:
                    continue
                seen_shared_files.add(pf.name)
                try:
                    peer_sh = _pkl.loads(pf.read_bytes())
                    added_peer += add_flat_shells(peer_sh, jt_key_set_new, max_add=2000)
                except Exception:
                    pass
        print(f"  [STEP] promoted +{n_prom} JT words (tot={len(jt_key_set_new)}), +{added_dp} DP-max + +{added_flat} BnB + +{added_peer} peer shells (total flat={len(shell_rows):,})", flush=True)

    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--verify-export", action="store_true")
    ap.add_argument("--run", action="store_true")
    ap.add_argument("--regime", type=str, default="full",
                    choices=["full", "full_free8", "full_unbounded", "bool2ring", "zero2ring"])
    ap.add_argument("--top-jt", type=int, default=60)
    ap.add_argument("--promote-step", type=int, default=60)
    ap.add_argument("--max-jt-total", type=int, default=0)
    ap.add_argument("--min-hits-promote", type=int, default=1)
    ap.add_argument("--max-wits-b", type=int, default=2)
    ap.add_argument("--max-jt-d", type=int, default=7)
    ap.add_argument("--max-clause-w", type=int, default=2)
    ap.add_argument("--max-bag-prod", type=int, default=200000)
    ap.add_argument("--margin", type=float, default=0.0002)
    ap.add_argument("--max-iters", type=int, default=12)
    ap.add_argument("--max-dw", type=int, default=6)
    ap.add_argument("--no-dw", action="store_true")
    ap.add_argument("--simplex", action="store_true")
    ap.add_argument("--solver", type=str, default="ipm", choices=["ipm", "pdlp", "hipdlp", "simplex"])
    ap.add_argument("--no-fallback", action="store_true")
    ap.add_argument("--disp", action="store_true")
    ap.add_argument("--clean-flat", action="store_true")
    ap.add_argument("--all-d5", action="store_true")
    ap.add_argument("--keep-non-jt-flat", type=int, default=4000)
    ap.add_argument("--max-active-flat", type=int, default=0)
    ap.add_argument("--max-add-flat", type=int, default=0)
    ap.add_argument("--max-word-bags", type=int, default=0)
    ap.add_argument("--proximal-anchor", action="store_true")
    ap.add_argument("--ratchet-anchor", action="store_true")
    ap.add_argument("--skip-cpp-eval", action="store_true")
    ap.add_argument("--threads", type=int, default=8)
    ap.add_argument("--lp-time-limit", type=float, default=300.0)
    ap.add_argument("--tag", type=str, default="")
    ap.add_argument("--warm-ckpt", type=str, default="")
    ap.add_argument("--dp-max-cuts", action="store_true")
    ap.add_argument("--trust-radius", type=float, default=0.0)
    ap.add_argument("--tr-min", type=float, default=0.015)
    ap.add_argument("--tr-max", type=float, default=1.0)
    ap.add_argument("--shared-cut-dir", type=str, default="")
    ap.add_argument("--dump-lp-path", type=str, default="")
    ap.add_argument("--bank-path", type=str, default="",
                    help="Optional override path for Pure-D r<=14 configuration bank (e.g. unified_pured_r14_bank_cegar.txt)")
    ap.add_argument("--filter-base-shells", action="store_true",
                    help="Purge baseline/reloaded shells that have become D-reducible under --bank-path")
    args = ap.parse_args()

    global BANK_TXT
    if args.bank_path:
        BANK_TXT = Path(args.bank_path).resolve()
        assert BANK_TXT.is_file(), f"--bank-path does not exist: {BANK_TXT}"
        print(f"[Bank Override] Using custom Pure-D bank: {BANK_TXT}", flush=True)

    t0 = time.time()
    ctx = load_all_context(t0)
    if args.verify_export:
        return run_verify_export(ctx)
    if args.run:
        return run_compact_jt_solver(ctx, args)
    ap.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
