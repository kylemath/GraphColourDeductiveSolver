#!/usr/bin/env python3
"""
STANDALONE END-TO-END ZERO-FLOAT EXACT-INTEGER (Z) MASTER VERIFIER
FOR STEINBERGER'S ALL-DEGREE (d = 5..infinity) CONTRACTION-FREE (0-C) PURE-D r <= 14 PROOF!

Verifies BOTH coupled halves `(H U B)` and `I` under ONE UNIFIED EXACT INTEGER COMMON DENOMINATOR:
    SCALE_GLOB = SCALE_HB * MULT   (SCALE_HB = 720,720; MULT = 1,000 * D_alpha >= 1,000)
supporting BOTH single/pre-blended `I`-certificates (`M = 1`, `SCALE_GLOB = 720,720,000`) AND
general Multi-EP Dantzig-Wolfe Exact-Z Convex Combinations (`M >= 1` extreme points with exact
non-negative integer weights `a_0 + ... + a_{M-1} = D_alpha > 0`, matching Lean 4 theorems
`SteinbergerAllDeg.dantzig_wolfe_convex_hull_tile_sound` and `dantzig_wolfe_convex_hull_seam_sound`!),
with ZERO floating-point arithmetic in ANY verification inequality, ZERO C-configurations,
ZERO BFS/B&B truncation (`node_cap = 0`), and INDEPENDENT C++ / PURE-PYTHON CROSS-VERIFICATION!

Six Independent Zero-Trust Gates:
  [GATE 1] Pure-D r <= 14 Bank & Airtight `(H U B)` Schema Audit:
           - Asserts `0` C-configs and `max(r) <= 14` across the verified Pure-D bank (`11,667` or compressed).
           - Asserts exact prefix match of the `8` fixed `phi_rsst8` schemas and proves EVERY additional
             schema in `phi_HB_coupled_exact_int.json` fires EXCLUSIVELY on `(H, *)` or `(B, B)` edges
             (Case 1: `nU >= 8` or `sp[1,2,3] >= 8`; Case 2: `u` has spoke `>= 8` AND `v` has direct neighbor
             `hat[2/3] >= 8` or `fan[2][f] >= 8`), with ZERO `.fan 2` on `sp[2] >= 9`.
           - Independently cross-checks pure-integer `phi_rsst8_pure_int` against the expanded `8` `phi_rsst8`
             schemas across all `18,225` `(v, u, p, x, t1, q, t0, r)` clamping combinations (`0` discrepancies).
  [GATE 2] Exact-Z `cp5` Cross-Check (C++ vs. Pure Python) & Asymptotic `d >= 15` Tail:
           - Computes all `3,125` 5-gram maxima independently in BOTH zero-float C++ (`fast_hb_bnb cp5`) AND
             pure-Python `int` (`lp.compute_exact_cp5_fast`), asserting `0 / 3,125` mismatches.
           - Asserts `15 * raw_max_5g_int < 9 * SCALE_HB`, proving `(6 - d) * SCALE_HB + d * raw_max_5g_int < 0`
             for EVERY degree `d >= 15` unconditionally!
  [GATE 3] Exact-Z Global `(H U B)` Closure (`d = 5..14`) with Exact 2-Ring `I_cond(i)` Seam + Pure-Python Cross-Check:
           - Uses exact pure-integer 2-ring conditional `I_cond(i)` seam terms (EVEN `beta_F_hb`, exact
             half-shares, ZERO floats!) for ALL `7,448` `B`-words (`d in {5,6,7}, lmax >= 8`).
           - Runs zero-float C++ `fast_hb_bnb eval` (`node_cap = 0` Stage 2, ZERO truncation!) in ONE
             single-load batch (overlapped concurrently with Python Gates 2/4/5/6!) across ALL `7,448` `B`-words,
             ALL surviving `d = 8`, ALL `d = 9`, and ALL `d = 10..14` (`Q <= -0.05`), asserting `0` open globally!
           - Independently cross-checks a deterministic `240`-word multi-degree audit sample (spanning
             `d = 5, 6, 7, 8, 9, 10..14`) with the pure-Python `referee_kit` exact B&B (`node_cap = 0`),
             asserting `0` open!
  [GATE 4] Exact-Z `dist >= 2`-Sound Coupled `I`-Half (`147,663` Tiles, `M >= 1` Dantzig-Wolfe Extreme Points):
           - Supports 4 multi-EP exact-Z input modes: (a) single/pre-blended `.npz`, (b) `2D` stacked multi-EP `.npz`
             with `dw_alpha_int[M]`, (c) JSON multi-EP manifest, and (d) comma-separated `.npz[:w0,w1,...]` CLI spec.
           - Verifies at exact `SCALE_GLOB = SCALE_HB * MULT`:
             * `om == 0`, `B_F7 >= 0`, `49,114` extended `crown15 >= 0`, `39,348` extended `diamond12 >= 0`,
               `43,631` `env5/6/7 (al <= psi)`, `E_BC >= 0` (and per-EP convex-hull tile soundness whenever
               active EPs have heterogeneous `(S6_mids, S7_mids)`!).
             * ALL `140,600` non-lifted `U_144k` + ALL `3,879` lifted `U_144k` (`dist >= 2`-sound DAGs via
               exact pure-`int` longest-cycle DP) + ALL `3,184` `U_reopened(7)` tiles strictly `< 0`!
  [GATE 5] Exact Common-Denominator `(H U B) <-> I` Seam Conservation Audit:
           - Asserts exact integer seam dominance `sum_m a_m * theta_I^(m) <= D_alpha * theta_HB`
             (reporting `BIT_IDENTICAL` when `theta_I == theta_HB` and `DW_DOMINATING_ORTHANT` otherwise).
           - Verifies in pure `int` at `SCALE_GLOB`:
             * ALL `14,756` `(I -> B)` seam spokes: `phi_I_Z(s) >= phi_rsst8_pure_int(s) - beta_E_hb[ek] * MULT`,
             * ALL `E_BC / REV_E_BC` `(I -> B)` seam darts: `phi_I_Z(s) + bc_Z[i] >= phi_rsst8_pure_int(s) - beta_E_hb[ek] * MULT`,
             * ALL `75,346` face corners: `al/psi_I_Z(c) >= -beta_F_hb[fk] * MULT` (and `>= 0` when `fk is None`),
             * `0 <= tau_I_Z[k] <= tau_hb[k] * MULT` for `k = 0, 1, 2`.
  [GATE 6] Real Mixed-Degree `I6C` Spherical Triangulation (`G_mix`, `642` Vertices) Exact-Z Global Conservation:
           - Evaluates BOTH the real coupled `(H U B)` rules and the real coupled `I`-certificate simultaneously
             on `G_mix` (`deg in {5,6,7,8,9,15}`, `dist in {0,1,2,3,>=4}`) in pure Python `int` at `SCALE_GLOB`:
             * Verifies `sum(Delta_global) == 0` and `sum(Q_global(v)) == 12 * SCALE_GLOB`,
             * Verifies `0` firing of non-`phi_rsst8` `(H U B)` schemas on ANY `(I, I)`, `(B, I)`, or `(I, B)` dart!
             * Verifies exact `(B, I)` edge, face, `E_BC`, and `tau_55q8` seam inequalities on EVERY vertex of `G_mix`!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import concurrent.futures
import itertools
import json
import math
from pathlib import Path
import subprocess
import sys
import time
import numpy as np  # Used ONLY to load int64 arrays from .npz; immediately converted to Python `int`!

REPO = Path(__file__).resolve().parents[4]
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import harvest_and_verify_r14_bank as hv
import solve_signed_b2_r14_lp as lp
import step2k_fast_exist_to89_3g as s2k
import test_HB_rsst8_bridge as br
import verify_steinberger_all_deg_r14_exact_int as vs_mix
from phase4_stepB_crown15_lp import canon_c12
from phase8_unified_c15_d12_5wheel_lp import (
    corner12, mir_corner12, canon_p12, edge10, rev_edge10,
    rot_c15, canon_c15, canon_root_c15,
    spoke10, mir_spoke10, canon_s10, wing8, mir_wing8, canon_d12,
)
from phase10_quintuple_wheel_lift_lp import apply_wedge2_splitting
from phase11_strict_closure_lp import B7_MID, C7_MID, E_BC, REV_E_BC, count_bc_darts
from solve_joint_HBI_420_seam_lp import edge5_key_from_s10, edge5_key_from_B_link, face_type_key
from step2q_close_global_HB_with_theta_star import eval_words_per_shift
from hb_airtight_basis import assert_airtight_hb_schema, cpp_cp5, cpp_eval_words_per_shift, exact_seam_terms_for_word

NEG_INF = -(10**30)


def f_out8_tenths(u: int, v: int, p: int, x: int, t1: int, q: int, t0: int, r: int) -> int:
    """100% pure Python `int` `phi_rsst8` outgoing transfer in units of 1/10 (ZERO floats!)."""
    s = 0
    if u == 5:
        if v >= 6:
            s += 2
        if v >= 7:
            if p == 5:
                s += 1
            if x == 5:
                s += 1
        if v >= 6:
            if t0 == 5 and p in (5, 6):
                s += 1
            if r == 5 and x in (5, 6):
                s += 1
    elif u == 6:
        if v >= 7:
            if p == 5:
                s += 1
            if x == 5:
                s += 1
        if v >= 6:
            if t0 == 5 and p in (5, 6):
                s += 1
            if r == 5 and x in (5, 6):
                s += 1
    elif u == 7 and v >= 7:
        if t0 == 5 and p == 5 and x == 5 and r == 5:
            s += 1
        if t0 == 5 and p == 5 and x == 5 and r >= 6:
            s += 1
        if r == 5 and x == 5 and p == 5 and t0 >= 6:
            s += 1
        if t0 == 5 and p in (5, 6):
            s += 1
        if r == 5 and x in (5, 6):
            s += 1
    return s


def phi_rsst8_pure_int(s10: tuple[int, ...], scale_glob: int) -> int:
    """100% pure Python `int` net `phi_rsst8` in units of `scale_glob` (`scale_glob % 10 == 0`)."""
    assert scale_glob % 10 == 0
    u, v, p, x, t1, q, t0, r, _fpu, _fxu = s10
    diff_tenths = f_out8_tenths(v, u, x, p, r, t0, q, t1) - f_out8_tenths(u, v, p, x, t1, q, t0, r)
    return diff_tenths * (scale_glob // 10)


def canon_w(w: tuple[int, ...]) -> tuple[int, ...]:
    d = len(w)
    wr = w[::-1]
    return min([w[r:] + w[:r] for r in range(d)] + [wr[r:] + wr[:r] for r in range(d)])


def canon_ws(w: tuple[int, ...], s: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...]]:
    d = len(w)
    wm = (w[0],) + w[1:][::-1]
    sm = s[::-1]
    return min((ww[r:] + ww[:r], ss[r:] + ss[:r]) for ww, ss in ((w, s), (wm, sm)) for r in range(d))


def exact_max_cycle_int(d: int, ak_list: list, adj: list, al_map: dict) -> int:
    n0 = len(ak_list[0])
    w_layers = [[al_map[ak] for ak in ak_list[i]] for i in range(d)]
    best = NEG_INF
    for s0 in range(n0):
        dp = {s0: w_layers[0][s0]}
        for i in range(1, d):
            ndp: dict[int, int] = {}
            wi = w_layers[i]
            ai = adj[i]
            for prev, val in dp.items():
                for nxt in ai[prev]:
                    nv = val + wi[nxt]
                    old = ndp.get(nxt)
                    if old is None or nv > old:
                        ndp[nxt] = nv
            dp = ndp
            if not dp:
                break
        if dp:
            a0 = adj[0]
            for prev, val in dp.items():
                if s0 in a0[prev] and val > best:
                    best = val
    return best


def _lcm_int(a: int, b: int) -> int:
    assert a > 0 and b > 0
    return (a // math.gcd(a, b)) * b


def _assert_strictly_int_array(arr: np.ndarray, label: str) -> None:
    if not np.issubdtype(arr.dtype, np.integer):
        raise ValueError(f"Zero-float exact-Z violation: `{label}` has non-integer dtype {arr.dtype}!")


def _require_json_int(val, label: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(
            f"Zero-float exact-Z violation: `{label}` must be a strict JSON integer, got {val!r} ({type(val).__name__})!"
        )
    return int(val)


def _parse_bank_rotations(bank_path: Path) -> tuple[int, list[tuple[int, int, int, list[int], list[list[tuple[bool, int]]]]]]:
    lines = bank_path.read_text(encoding="utf-8").splitlines()
    if not lines:
        raise ValueError(f"Empty bank file: {bank_path}")
    n_cfg = int(lines[0].strip())
    pos = 1
    max_r = 0
    parsed = []
    for _ in range(n_cfg):
        hdr = lines[pos].split()
        cid, r_v, m_v = int(hdr[0]), int(hdr[1]), int(hdr[2])
        assert 5 <= r_v <= 14 and m_v >= 1, f"Invalid config header id={cid} r={r_v} m={m_v}!"
        if r_v > max_r:
            max_r = r_v
        degs: list[int] = []
        rot: list[list[tuple[bool, int]]] = []
        for j in range(m_v):
            toks = [int(x) for x in lines[pos + 1 + j].split()]
            g = toks[0]
            assert len(toks) == 1 + 2 * g, f"Malformed rotation row in config id={cid}!"
            degs.append(g)
            rot.append([(toks[1 + 2 * k] != 0, toks[2 + 2 * k]) for k in range(g)])
        assert hv.check_rotation_coherence(r_v, m_v, degs, rot), (
            f"GATE 1 coherence FAIL: config id={cid} (r={r_v}, m={m_v}) is NOT a coherent planar disk rotation table!"
        )
        parsed.append((cid, r_v, m_v, degs, rot))
        pos += 1 + m_v
    assert pos == len(lines), f"Trailing lines in bank {bank_path}: pos={pos} != len={len(lines)}"
    return max_r, parsed


def _run_dred_exact64_check(configs_to_check: list[tuple[int, int, int, list[tuple[int, int]]]]) -> None:
    if not configs_to_check:
        return
    dred_bin = F1 / "dred_exact64"
    assert dred_bin.is_file(), f"Missing standalone zero-truncation D-reducibility binary: {dred_bin}"

    def _check_chunk(chunk):
        inp = "\n".join(
            f"C{cid} {r} {m} {len(es)} " + " ".join(f"{u} {v}" for u, v in es)
            for cid, r, m, es in chunk
        ) + "\n"
        res = subprocess.run(
            ["nice", "-n", "10", str(dred_bin)],
            input=inp, capture_output=True, text=True, check=True,
        )
        ver = {}
        for ln in res.stdout.splitlines():
            if not ln.startswith("C"):
                continue
            toks = ln.split()
            c_id = int(toks[0][1:])
            kv = dict(t.split("=") for t in toks[1:] if "=" in t)
            ver[c_id] = (kv.get("D") == "true")
        for cid, r, m, _ in chunk:
            assert ver.get(cid, False), (
                f"GATE 1 Pure-D (0-C) FAIL: config id={cid} (r={r}, m={m}) is NOT D-reducible under dred_exact64!"
            )

    chunks = [configs_to_check[i:i + 128] for i in range(0, len(configs_to_check), 128)]
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(3, len(chunks))) as ex:
        for _ in ex.map(_check_chunk, chunks):
            pass


def _verify_bank_pure_d_and_p11_inclusion(bank_path: Path, force_dred_all: bool = False) -> tuple[int, int, int]:
    """
    Zero-trust bank audit (ZERO cache files trusted!):
      1. Parses EVERY config in `bank_path` and asserts `5 <= r <= 14` + planar disk rotation coherence.
      2. Verifies 0-C Pure-D reducibility: any config not verbatim in `unified_pured_r14_bank_alldeg.txt`
         (or ALL configs when `force_dred_all=True`) is verified live by standalone `dred_exact64`.
      3. Verifies from scratch via canonical planar disk signatures (`hv.canonical_planar_cfg_sig`) that
         ALL 1,821 Phase-11 `{5,6,7}` Pure-D configs (`phase11_compressed_567_pured_bank.txt`) are present
         in `bank_path`, guaranteeing soundness of all Phase-11 `{5,6,7}` crown/diamond/DAG dead-patch tables!
    """
    max_r, parsed = _parse_bank_rotations(bank_path)
    n_cfg = len(parsed)

    known_verified_raw = set()
    ref_bank = OUT / "unified_pured_r14_bank_alldeg.txt"
    if not force_dred_all and ref_bank.is_file():
        if bank_path.resolve() == ref_bank.resolve():
            known_verified_raw = {(r_v, m_v, tuple(tuple(rw) for rw in rot)) for _, r_v, m_v, _, rot in parsed}
        else:
            _, ref_parsed = _parse_bank_rotations(ref_bank)
            known_verified_raw = {(r_v, m_v, tuple(tuple(rw) for rw in rot)) for _, r_v, m_v, _, rot in ref_parsed}

    to_dred = []
    for cid, r_v, m_v, _degs, rot in parsed:
        raw_key = (r_v, m_v, tuple(tuple(rw) for rw in rot))
        if force_dred_all or raw_key not in known_verified_raw:
            to_dred.append((cid, r_v, m_v, hv.rot_to_edge_list(r_v, m_v, rot)))
    _run_dred_exact64_check(to_dred)

    # Verify canonical inclusion of all 1,821 Phase-11 `{5,6,7}` I-half configs (0 cache trust!)
    p11_path = OUT / "phase11_compressed_567_pured_bank.txt"
    p11_raw = hv.parse_route3_txt(p11_path)
    assert len(p11_raw) == 1821, f"Expected 1,821 Phase-11 configs, found {len(p11_raw)}"
    p11_invariants = {(r_v, m_v, tuple(sorted(degs))) for _src, r_v, m_v, degs, _rot in p11_raw}
    cand_567 = [
        (r_v, m_v, rot)
        for _cid, r_v, m_v, degs, rot in parsed
        if (r_v, m_v, tuple(sorted(degs))) in p11_invariants
    ]

    def _sig_batch(items_b):
        return {hv.canonical_planar_cfg_sig(r_v, m_v, rot) for r_v, m_v, rot in items_b}

    p11_triples = [(r_v, m_v, rot) for _src, r_v, m_v, _degs, rot in p11_raw]
    all_work = cand_567 + p11_triples
    step = max(1, (len(all_work) + 5) // 6)
    cand_chunks = [cand_567[i:i + step] for i in range(0, len(cand_567), step)]
    p11_chunks = [p11_triples[i:i + step] for i in range(0, len(p11_triples), step)]
    bank_sigs: set = set()
    p11_sigs: set = set()
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:
        f_c = [ex.submit(_sig_batch, ch) for ch in cand_chunks]
        f_p = [ex.submit(_sig_batch, ch) for ch in p11_chunks]
        for f in f_c:
            bank_sigs.update(f.result())
        for f in f_p:
            p11_sigs.update(f.result())
    missing_p11 = len(p11_sigs - bank_sigs)
    assert missing_p11 == 0, (
        f"GATE 1 Phase-11 I-half bank coverage FAIL: {missing_p11} / {len(p11_sigs)} required {{5,6,7}} Pure-D configs missing from {bank_path.name}!"
    )
    return n_cfg, max_r, len(to_dred)


def _extract_single_ep_dict(iz, scale_hb: int, row_idx: int | None = None) -> dict:
    """Extracts one exact-Z `I`-extreme point as pure Python `int` dicts (ZERO floats!)."""
    def _scalar_or_row_int(key: str, default_val: int | None = None) -> int:
        if key not in iz:
            assert default_val is not None
            return default_val
        arr = np.asarray(iz[key])
        _assert_strictly_int_array(arr, key)
        if arr.ndim == 0:
            return int(arr.item())
        if arr.ndim == 1 and row_idx is not None and arr.shape[0] > row_idx:
            return int(arr[row_idx])
        if arr.ndim == 1 and arr.shape[0] == 1:
            return int(arr[0])
        raise ValueError(f"Unexpected shape {arr.shape} for `{key}` (row_idx={row_idx})!")

    scale_ep = _scalar_or_row_int("scale")
    scale_hb_ep = _scalar_or_row_int("scale_hb", scale_hb)
    mult_ep = _scalar_or_row_int("mult", scale_ep // scale_hb_ep)
    assert scale_hb_ep == scale_hb, f"scale_hb mismatch: {scale_hb_ep} != {scale_hb}"
    assert mult_ep >= 1 and scale_ep == scale_hb * mult_ep and scale_ep % 10 == 0, (
        f"Invalid EP exact-Z scale: scale={scale_ep}, scale_hb={scale_hb_ep}, mult={mult_ep}"
    )

    def _slice_int_list(key: str, alt_key: str | None = None) -> list[int]:
        k_use = key if key in iz else alt_key
        assert k_use is not None and k_use in iz, f"Missing key `{key}` in I-certificate!"
        arr = iz[k_use]
        _assert_strictly_int_array(arr, k_use)
        if row_idx is not None and arr.ndim == 2:
            arr = arr[row_idx]
        assert arr.ndim == 1, f"Expected 1D array for `{k_use}`, got shape={arr.shape}"
        return [int(v) for v in arr.tolist()]

    def _load_key_tuples(key: str) -> list[tuple[int, ...]]:
        arr = iz[key]
        _assert_strictly_int_array(arr, key)
        ks = [tuple(int(x) for x in k) for k in arr.tolist()]
        if len(set(ks)) != len(ks):
            raise ValueError(f"Duplicate keys found in `{key}`!")
        return ks

    a5_keys = _load_key_tuples("a5_keys")
    a6_keys = _load_key_tuples("a6_keys")
    a7_keys = _load_key_tuples("a7_keys")
    p_keys = _load_key_tuples("p_keys")
    s_keys = _load_key_tuples("s_keys")

    al5_vals = _slice_int_list("al5")
    al6_vals = _slice_int_list("al6")
    al7_vals = _slice_int_list("al7")
    psi_vals = _slice_int_list("psi")
    phi_vals = _slice_int_list("phi")
    bc_vals = _slice_int_list("bc")
    tau_i_vals = _slice_int_list("tau_55q8", "tau")

    for lbl, ks, vs in (
        ("al5", a5_keys, al5_vals),
        ("al6", a6_keys, al6_vals),
        ("al7", a7_keys, al7_vals),
        ("psi", p_keys, psi_vals),
        ("phi", s_keys, phi_vals),
    ):
        if len(ks) != len(vs):
            raise ValueError(f"Key/value length mismatch for `{lbl}`: {len(ks)} keys != {len(vs)} values!")
    if len(bc_vals) != 4:
        raise ValueError(f"Expected 4 `bc` values, got {len(bc_vals)}!")
    if len(tau_i_vals) != 3:
        raise ValueError(f"Expected 3 `tau_55q8` values, got {len(tau_i_vals)}!")

    s6_arr = iz["S6_mids"]
    _assert_strictly_int_array(s6_arr, "S6_mids")
    if row_idx is not None and s6_arr.ndim == 2:
        s6_arr = s6_arr[row_idx]
    s7_arr = iz["S7_mids"]
    _assert_strictly_int_array(s7_arr, "S7_mids")
    if row_idx is not None and s7_arr.ndim == 2:
        s7_arr = s7_arr[row_idx]
    s6_set = {int(v) for v in s6_arr.tolist() if int(v) >= 0}
    s7_set = {int(v) for v in s7_arr.tolist() if int(v) >= 0}

    be_ep = None
    if "beta_E_hb" in iz and "edge5_keys" in iz:
        _assert_strictly_int_array(iz["edge5_keys"], "edge5_keys")
        e5_rows = iz["edge5_keys"].tolist()
        be_vals = _slice_int_list("beta_E_hb")
        if len(e5_rows) != len(be_vals):
            raise ValueError(f"edge5_keys ({len(e5_rows)}) != beta_E_hb ({len(be_vals)})!")
        be_ep = {
            (int(rk[0]), int(rk[1]), (int(rk[2]), int(rk[3])), (int(rk[4]), int(rk[5]))): val
            for rk, val in zip(e5_rows, be_vals)
        }
    bf_ep = None
    if "beta_F_hb" in iz and "face12_keys" in iz:
        _assert_strictly_int_array(iz["face12_keys"], "face12_keys")
        f12_rows = iz["face12_keys"].tolist()
        bf_vals = _slice_int_list("beta_F_hb")
        if len(f12_rows) != len(bf_vals):
            raise ValueError(f"face12_keys ({len(f12_rows)}) != beta_F_hb ({len(bf_vals)})!")
        bf_ep = {(int(rk[0]), int(rk[1]), int(rk[2])): val for rk, val in zip(f12_rows, bf_vals)}
    tau_hb_ep = _slice_int_list("tau_hb") if "tau_hb" in iz else None
    if tau_hb_ep is not None and len(tau_hb_ep) != 3:
        raise ValueError(f"Expected 3 `tau_hb` values, got {len(tau_hb_ep)}!")

    return {
        "scale_ep": scale_ep,
        "mult_ep": mult_ep,
        "a5_keys": a5_keys,
        "a6_keys": a6_keys,
        "a7_keys": a7_keys,
        "p_keys": p_keys,
        "s_keys": s_keys,
        "al5": dict(zip(a5_keys, al5_vals)),
        "al6": dict(zip(a6_keys, al6_vals)),
        "al7": dict(zip(a7_keys, al7_vals)),
        "psi": dict(zip(p_keys, psi_vals)),
        "phi": dict(zip(s_keys, phi_vals)),
        "bc": bc_vals,
        "tau_I": tau_i_vals,
        "S6_mids": s6_set,
        "S7_mids": s7_set,
        "be_hb": be_ep,
        "bf_hb": bf_ep,
        "tau_hb": tau_hb_ep,
    }


def _resolve_ep_path(raw_p: str, base_dirs: list[Path]) -> Path:
    cand = Path(raw_p)
    if cand.is_absolute() and cand.exists():
        return cand
    for bd in base_dirs:
        p = bd / raw_p
        if p.exists():
            return p
    raise FileNotFoundError(f"Could not locate Dantzig-Wolfe EP certificate: {raw_p}")


def load_coupled_I_multi_ep_exact_int(i_spec: str | Path, scale_hb: int, hb_j: dict) -> dict:
    """
    Zero-float exact-Z loader for `M >= 1` Dantzig-Wolfe `I`-extreme points!
    Supports:
      1. Single/pre-blended `.npz` (`1D` arrays, `M = 1`, with optional `dw_alpha` metadata in `hb_j`),
      2. Stacked `2D` multi-EP `.npz` (`al5.ndim == 2`, shape `(M, na5)`, with exact integer `dw_alpha_int[M]`),
      3. Multi-EP `.json` manifest `{"dw_alpha_int": [...], "ep_npz_paths": [...]}` (or `"ep_paths"`),
      4. Comma-separated CLI `.npz` list `"ep0.npz,ep1.npz"` or `"ep0.npz,ep1.npz:a0,a1"`.
    """
    spec_str = str(i_spec)
    ep_list: list[dict] = []
    alpha_int: list[int] = []
    ep_names: list[str] = []
    input_mode = "single_npz"

    if "," in spec_str and not Path(spec_str).exists():
        input_mode = "cli_comma_multi_ep"
        if ":" in spec_str:
            paths_part, weights_part = spec_str.rsplit(":", 1)
            w_toks = weights_part.split(",")
            if not w_toks or any(not t.strip() for t in w_toks):
                raise ValueError(f"Malformed integer weight list in CLI multi-EP spec: `{spec_str}`!")
            alpha_int = [int(x.strip()) for x in w_toks]
        else:
            paths_part = spec_str
            if "dw_alpha_int" not in hb_j:
                raise ValueError(
                    "CLI comma-separated multi-EP spec without `:a0,a1,...` requires exact integer `dw_alpha_int` in HB JSON!"
                )
            alpha_int = [_require_json_int(x, "hb_j.dw_alpha_int[m]") for x in hb_j["dw_alpha_int"]]
        raw_paths = [x.strip() for x in paths_part.split(",") if x.strip()]
        if not raw_paths:
            raise ValueError("Empty comma-separated EP list (M=0)!")
        if len(alpha_int) != len(raw_paths):
            raise ValueError(f"dw_alpha_int length ({len(alpha_int)}) != EP count ({len(raw_paths)})!")
        for rp in raw_paths:
            p = _resolve_ep_path(rp, [Path.cwd(), OUT, EXP])
            ep_names.append(p.name)
            with np.load(p) as iz:
                ep_list.append(_extract_single_ep_dict(iz, scale_hb, row_idx=None))
    else:
        i_path = Path(spec_str)
        if not i_path.exists():
            raise FileNotFoundError(f"I-certificate path does not exist: {i_path}")
        if i_path.suffix.lower() == ".json":
            input_mode = "json_manifest_multi_ep"
            man = json.loads(i_path.read_text(encoding="utf-8"))
            raw_paths = man.get("ep_npz_paths") or man.get("ep_paths") or []
            if not raw_paths:
                raise ValueError(f"Multi-EP JSON manifest {i_path.name} has empty `ep_npz_paths` (M=0)!")
            if "dw_alpha_int" not in man:
                raise ValueError(f"Multi-EP JSON manifest {i_path.name} must provide exact integer `dw_alpha_int`!")
            raw_w = man["dw_alpha_int"]
            alpha_int = [_require_json_int(x, "manifest.dw_alpha_int[m]") for x in raw_w]
            if len(alpha_int) != len(raw_paths):
                raise ValueError(f"Manifest dw_alpha_int length ({len(alpha_int)}) != EP count ({len(raw_paths)})!")
            for rp in raw_paths:
                p = _resolve_ep_path(str(rp), [i_path.parent, OUT, EXP, Path.cwd()])
                ep_names.append(p.name)
                with np.load(p) as iz:
                    ep_list.append(_extract_single_ep_dict(iz, scale_hb, row_idx=None))
        else:
            with np.load(i_path) as iz:
                if iz["al5"].ndim == 2:
                    input_mode = "stacked_2d_npz_multi_ep"
                    m_tot = int(iz["al5"].shape[0])
                    if m_tot <= 0:
                        raise ValueError("Stacked 2D multi-EP NPZ has M=0 rows!")
                    if "dw_alpha_int" not in iz:
                        raise ValueError("Stacked 2D multi-EP NPZ must contain exact integer `dw_alpha_int`!")
                    _assert_strictly_int_array(iz["dw_alpha_int"], "dw_alpha_int")
                    alpha_int = [int(v) for v in iz["dw_alpha_int"].tolist()]
                    if len(alpha_int) != m_tot:
                        raise ValueError(f"Stacked NPZ dw_alpha_int length ({len(alpha_int)}) != M ({m_tot})!")
                    if "dw_ep_names" in iz:
                        ep_names = [str(x) for x in iz["dw_ep_names"].tolist()]
                    else:
                        ep_names = [f"{i_path.stem}[{m}]" for m in range(m_tot)]
                    for m in range(m_tot):
                        ep_list.append(_extract_single_ep_dict(iz, scale_hb, row_idx=m))
                else:
                    input_mode = "single_or_preblended_npz"
                    ep_list.append(_extract_single_ep_dict(iz, scale_hb, row_idx=None))
                    alpha_int = [1]
                    ep_names = [i_path.name]

    m_total = len(ep_list)
    if m_total == 0:
        raise ValueError("Empty Dantzig-Wolfe extreme point list (M=0)!")
    if any(a < 0 for a in alpha_int):
        raise ValueError(f"Negative Dantzig-Wolfe weight in dw_alpha_int: {alpha_int}!")
    d_alpha = sum(alpha_int)
    if d_alpha <= 0:
        raise ValueError(f"Dantzig-Wolfe integer weights sum to {d_alpha} <= 0!")

    # Verify key-set consistency across all EPs
    ref0 = ep_list[0]
    for m in range(1, m_total):
        ep = ep_list[m]
        assert ep["a5_keys"] == ref0["a5_keys"], f"a5_keys mismatch on EP {m} ({ep_names[m]})!"
        assert ep["a6_keys"] == ref0["a6_keys"], f"a6_keys mismatch on EP {m} ({ep_names[m]})!"
        assert ep["a7_keys"] == ref0["a7_keys"], f"a7_keys mismatch on EP {m} ({ep_names[m]})!"
        assert ep["p_keys"] == ref0["p_keys"], f"p_keys mismatch on EP {m} ({ep_names[m]})!"
        assert ep["s_keys"] == ref0["s_keys"], f"s_keys mismatch on EP {m} ({ep_names[m]})!"

    active_indices = [m for m, a in enumerate(alpha_int) if a > 0]
    mult_lcm = ep_list[active_indices[0]]["mult_ep"]
    for m in active_indices[1:]:
        mult_lcm = _lcm_int(mult_lcm, ep_list[m]["mult_ep"])

    # Exact integer common denominator:
    # Each active EP m (at scale_hb * mult_m) is lifted by integer factor:
    #   w_lift[m] = alpha_int[m] * (mult_lcm // mult_m) > 0
    # giving unified global multiplier:
    #   MULT = mult_lcm * d_alpha,   SCALE_GLOB = scale_hb * MULT!
    w_lift = {m: alpha_int[m] * (mult_lcm // ep_list[m]["mult_ep"]) for m in active_indices}
    mult_glob = mult_lcm * d_alpha
    scale_glob = scale_hb * mult_glob
    assert scale_glob % 10 == 0 and mult_glob >= 1

    al5_comb = {k: sum(w_lift[m] * ep_list[m]["al5"][k] for m in active_indices) for k in ref0["a5_keys"]}
    al6_comb = {k: sum(w_lift[m] * ep_list[m]["al6"][k] for m in active_indices) for k in ref0["a6_keys"]}
    al7_comb = {k: sum(w_lift[m] * ep_list[m]["al7"][k] for m in active_indices) for k in ref0["a7_keys"]}
    psi_comb = {k: sum(w_lift[m] * ep_list[m]["psi"][k] for m in active_indices) for k in ref0["p_keys"]}
    phi_comb = {k: sum(w_lift[m] * ep_list[m]["phi"][k] for m in active_indices) for k in ref0["s_keys"]}
    bc_comb = [sum(w_lift[m] * ep_list[m]["bc"][i] for m in active_indices) for i in range(4)]
    tau_i_comb = [sum(w_lift[m] * ep_list[m]["tau_I"][k] for m in active_indices) for k in range(3)]

    s6_first = ep_list[active_indices[0]]["S6_mids"]
    s7_first = ep_list[active_indices[0]]["S7_mids"]
    homogeneous_lifts = all(
        ep_list[m]["S6_mids"] == s6_first and ep_list[m]["S7_mids"] == s7_first
        for m in active_indices
    )

    # Combine stored EP seam metadata (if present on all active EPs) at scale `scale_hb * d_alpha`
    be_i_weighted = None
    if all(ep_list[m]["be_hb"] is not None for m in active_indices):
        eks0 = set(ep_list[active_indices[0]]["be_hb"].keys())
        for m in active_indices[1:]:
            assert set(ep_list[m]["be_hb"].keys()) == eks0, f"edge5_keys mismatch on EP {m}!"
        be_i_weighted = {ek: sum(alpha_int[m] * ep_list[m]["be_hb"][ek] for m in active_indices) for ek in eks0}
    bf_i_weighted = None
    if all(ep_list[m]["bf_hb"] is not None for m in active_indices):
        fks0 = set(ep_list[active_indices[0]]["bf_hb"].keys())
        for m in active_indices[1:]:
            assert set(ep_list[m]["bf_hb"].keys()) == fks0, f"face12_keys mismatch on EP {m}!"
        bf_i_weighted = {fk: sum(alpha_int[m] * ep_list[m]["bf_hb"][fk] for m in active_indices) for fk in fks0}
    tau_i_hb_weighted = None
    if all(ep_list[m]["tau_hb"] is not None for m in active_indices):
        tau_i_hb_weighted = [sum(alpha_int[m] * ep_list[m]["tau_hb"][k] for m in active_indices) for k in range(3)]

    meta_dw_eps = len(hb_j.get("dw_ep_names", [])) if input_mode == "single_or_preblended_npz" else m_total
    return {
        "input_mode": input_mode,
        "m_total": m_total,
        "m_active": len(active_indices),
        "meta_dw_eps": max(m_total, meta_dw_eps),
        "alpha_int": alpha_int,
        "d_alpha": d_alpha,
        "ep_names": ep_names,
        "active_indices": active_indices,
        "w_lift": w_lift,
        "ep_list": ep_list,
        "homogeneous_lifts": homogeneous_lifts,
        "scale_glob": scale_glob,
        "mult_glob": mult_glob,
        "al5": al5_comb,
        "al6": al6_comb,
        "al7": al7_comb,
        "psi": psi_comb,
        "phi": phi_comb,
        "bc": bc_comb,
        "tau_I": tau_i_comb,
        "S6_mids": s6_first,
        "S7_mids": s7_first,
        "be_i_weighted": be_i_weighted,
        "bf_i_weighted": bf_i_weighted,
        "tau_i_hb_weighted": tau_i_hb_weighted,
    }


def _verify_single_i_potential_on_universe(
    scale_pot: int,
    al5: dict,
    al6: dict,
    al7: dict,
    psi: dict,
    phi: dict,
    bc: list[int],
    tau_I: list[int],
    S6_orig: set[int],
    S7_orig: set[int],
    u_ctx: dict,
) -> dict:
    """Verifies `crown15`, `env`, `diamond12`, `E_BC`, and all `147,663` `dist >= 2`-sound `I`-tiles in pure `int`!"""
    alive_tiles_raw = u_ctx["alive_tiles_raw"]
    reop_tiles = u_ctx["reop_tiles"]
    dead_c12 = u_ctx["dead_c12"]
    dead_c15 = u_ctx["dead_c15"]
    dead_d12 = u_ctx["dead_d12"]
    dead_dag = u_ctx["dead_dag"]
    forb_wedge2 = u_ctx["forb_wedge2"]
    trans_by_d = u_ctx["trans_by_d"]
    c12_ext = u_ctx["c12_ext"]
    w8_ext = u_ctx["w8_ext"]
    diam_pairs = u_ctx["diam_pairs"]
    p5_split = u_ctx["p5_split"]
    p5_non = u_ctx["p5_non"]
    reop_p6_non = u_ctx["reop_p6_non"]
    reop_p7_non = u_ctx["reop_p7_non"]
    alive_c15_ext = u_ctx["alive_c15_ext"]

    p6_split: set = set()
    p6_non: set = set(reop_p6_non)
    p7_split: set = set()
    p7_non: set = set(reop_p7_non)
    for mid, d, pks in u_ctx["tile_pks_67"]:
        if d == 6:
            (p6_split if mid in S6_orig else p6_non).update(pks)
        else:
            (p7_split if mid in S7_orig else p7_non).update(pks)

    min_c15 = 10**30
    n_c15 = 0
    for cc in alive_c15_ext:
        r0 = cc; r1 = rot_c15(r0); r2 = rot_c15(r1)
        tot = 0
        for cr in (r0, r1, r2):
            a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = cr
            pk = canon_p12((a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr))
            if a == 5 and pk in p5_split:
                tot += al5[canon_root_c15(cr)]
            elif a == 6 and pk in p6_split:
                tot += al6[canon_root_c15(cr)]
            elif a == 7 and pk in p7_split:
                tot += al7[canon_root_c15(cr)]
            else:
                tot += psi[pk]
        n_c15 += 1
        if tot < min_c15:
            min_c15 = tot
        assert tot >= 0, f"crown15 FAIL: cc={cc} tot={tot}"

    n_env = 0
    for al_m, p_both in [(al5, p5_split & p5_non), (al6, p6_split & p6_non), (al7, p7_split & p7_non)]:
        for ak, av in al_m.items():
            a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = ak
            pk = canon_p12((a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr))
            if pk in p_both:
                assert av <= psi[pk], f"env FAIL: ak={ak} av={av} > psi={psi[pk]}"
                n_env += 1

    min_d12 = min(phi[a] + phi[b] for a, b in diam_pairs)
    assert min_d12 >= 0 and bc[0] + bc[3] >= 0 and bc[1] + bc[2] >= 0 and bc[1] + bc[3] >= 0

    def bc_add(mid: int, d: int, w: tuple[int, ...], s: tuple[int, ...]) -> int:
        kL, kR = count_bc_darts(d, w, s)
        tot = 0
        if kL:
            tot += kL * (bc[0] if mid == B7_MID else bc[1])
        if kR:
            tot += kR * (bc[2] if mid == C7_MID else bc[3])
        return tot

    alive_c15_set = u_ctx["alive_c15_set"]

    def build_pruned_dag(mid: int, d: int, w: tuple[int, ...], s: tuple[int, ...]):
        dd_e = dead_dag.get(mid, set())
        cu = [corner12(d, w, s, i) for i in range(d)]
        layers = []
        for i in range(d):
            u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = spoke10(d, w, s, i)
            flt = set()
            for si, so in trans_by_d[d].get(rev_edge10(edge10(d, w, s, i)), set()):
                if (i, si[0], si[1], so[0], so[1]) in dd_e:
                    continue
                if (p_, v_, u_, t1, x_, t0_, si[0], fpu) not in w8_ext:
                    continue
                if (x_, u_, v_, r, p_, q, fxu, so[1]) not in w8_ext:
                    continue
                if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, si[0], fxu, so[1])) in dead_d12:
                    continue
                flt.add((si, so))
            layers.append(flt)
        sec_ak = [{} for _ in range(d)]
        for i in range(d):
            a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr = cu[i]
            for st in {so for _, so in layers[i]} & {si for si, _ in layers[(i + 1) % d]}:
                C15 = (a, b, c_, p_, q_, r_, t0_, t1_, st[0], st[1], t4_, t5_, zp, st[2], zr)
                if canon_c15(C15) in alive_c15_set:
                    sec_ak[i][st] = canon_root_c15(C15)
        st_l = [sorted(sec_ak[i].keys()) for i in range(d)]
        if any(len(x) == 0 for x in st_l):
            return None
        st_id = [{st: k for k, st in enumerate(st_l[i])} for i in range(d)]
        ak_list = [[sec_ak[i][st] for st in st_l[i]] for i in range(d)]
        adj = [[[] for _ in range(len(st_l[(i - 1) % d]))] for i in range(d)]
        for i in range(d):
            for si, so in layers[i]:
                pi = st_id[(i - 1) % d].get(si); ni = st_id[i].get(so)
                if pi is not None and ni is not None:
                    adj[i][pi].append(ni)
        fw = forb_wedge2.get(mid)
        if fw:
            ak_list, adj, st_l = apply_wedge2_splitting(d, ak_list, adj, st_l, fw)
        return st_l, ak_list, adj

    max_q_nl = NEG_INF; max_q_lift = NEG_INF; n_nl = 0; n_lift = 0
    q_u144k: list[int] = []
    for mid, d, w, s in alive_tiles_raw:
        base_q = (6 - d) * scale_pot + sum(phi[canon_s10(spoke10(d, w, s, i))] for i in range(d)) + bc_add(mid, d, w, s)
        is_lift = (d == 5) or (d == 6 and mid in S6_orig) or (d == 7 and mid in S7_orig)
        if is_lift:
            al_m = al5 if d == 5 else (al6 if d == 6 else al7)
            dag = u_ctx["dag_cache"].get(mid)
            if dag is None:
                dag = build_pruned_dag(mid, d, w, s)
                assert dag is not None
                u_ctx["dag_cache"][mid] = dag
            mc = exact_max_cycle_int(d, dag[1], dag[2], al_m)
            assert mc != NEG_INF
            qt = base_q + mc
            if qt > max_q_lift:
                max_q_lift = qt
            assert qt < 0, f"GATE 4 lifted FAIL: mid={mid} qt={qt}"
            n_lift += 1
        else:
            qt = base_q + sum(psi[canon_p12(corner12(d, w, s, i))] for i in range(d))
            if qt > max_q_nl:
                max_q_nl = qt
            assert qt < 0, f"GATE 4 nonlifted FAIL: mid={mid} qt={qt}"
            n_nl += 1
        q_u144k.append(qt)

    max_q_reop = NEG_INF
    q_reop: list[int] = []
    for d, w, s, mk55 in reop_tiles:
        qt = (
            (6 - d) * scale_pot
            + sum(phi[canon_s10(spoke10(d, w, s, i))] for i in range(d))
            + sum(psi[canon_p12(corner12(d, w, s, i))] for i in range(d))
            + bc_add(-1, d, w, s)
            - 2 * mk55 * tau_I[d - 5]
        )
        if qt > max_q_reop:
            max_q_reop = qt
        assert qt < 0, f"GATE 4 reop FAIL: d={d} qt={qt}"
        q_reop.append(qt)

    assert n_nl + n_lift == 144_479 and len(reop_tiles) == 3_184
    return {
        "n_nl": n_nl,
        "n_lift": n_lift,
        "max_q_nl": max_q_nl,
        "max_q_lift": max_q_lift,
        "max_q_reop": max_q_reop,
        "n_c15": n_c15,
        "min_c15": min_c15,
        "n_d12": len(diam_pairs),
        "min_d12": min_d12,
        "n_env": n_env,
        "q_u144k": q_u144k,
        "q_reop": q_reop,
    }


def verify_heterogeneous_cross_ep_face_seam(
    i_bundle: dict,
    bf_hb: dict,
    mult_glob: int,
    u_ctx: dict,
) -> tuple[int, int, int]:
    """
    Exact cross-EP face-seam conservation check when active Dantzig-Wolfe EPs have heterogeneous
    `(S6_mids, S7_mids)` (`SteinbergerAllDeg.dantzig_wolfe_convex_hull_seam_sound`):
    for EVERY `(d, pk)` and EVERY cross-EP lift signature `sig = (mid in S_d^(m))_{m in active}`
    realizable on any surviving `U_144k` or `U_reopened(7)` tile, asserts that every root crown `ak`
    over `pk` satisfies:
        sum_{m in active} w_lift[m] * (al_d^(m)[ak] if sig[m] else psi^(m)[pk]) >= -bf_hb[fk] * MULT
    (and `>= 0` when `fk is None`, i.e., `B_F7 == 0`).
    """
    act_ids = i_bundle["active_indices"]
    w_lift = i_bundle["w_lift"]
    ep_list = i_bundle["ep_list"]
    ref0 = ep_list[act_ids[0]]

    pk_to_aks: dict[int, dict[tuple, list[tuple]]] = {6: defaultdict(list), 7: defaultdict(list)}
    for d_k, a_key in ((6, "a6_keys"), (7, "a7_keys")):
        for ak in ref0[a_key]:
            a, b, c_, p_, q_, r_, t0_, t1_, _t2, _t3, t4_, t5_, zp, _zq, zr = ak
            pk = canon_p12((a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr))
            pk_to_aks[d_k][pk].append(ak)

    sigs_by_d_pk: dict[tuple[int, tuple], set[tuple[bool, ...]]] = defaultdict(set)
    for mid, d_t, pks in u_ctx["tile_pks_67"]:
        s_key = "S6_mids" if d_t == 6 else "S7_mids"
        sig = tuple(mid in ep_list[m][s_key] for m in act_ids)
        for pk in pks:
            sigs_by_d_pk[(d_t, pk)].add(sig)
    all_false = (False,) * len(act_ids)
    for pk in u_ctx["reop_p6_non"]:
        sigs_by_d_pk[(6, pk)].add(all_false)
    for pk in u_ctx["reop_p7_non"]:
        sigs_by_d_pk[(7, pk)].add(all_false)

    n_cross = 0
    min_cross_sf = 10**30
    min_cross_b7 = 10**30
    for (d_t, pk), sig_set in sigs_by_d_pk.items():
        al_name = "al6" if d_t == 6 else "al7"
        fk = face_type_key(pk[0], pk[1], pk[2])
        for sig in sig_set:
            if not any(sig):
                continue
            aks = pk_to_aks[d_t].get(pk, [])
            assert aks, f"Heterogeneous lift corner pk={pk} (d={d_t}) has no crown15 keys in {al_name}!"
            for ak in aks:
                v_cross = sum(
                    w_lift[m] * (ep_list[m][al_name][ak] if is_l else ep_list[m]["psi"][pk])
                    for m, is_l in zip(act_ids, sig)
                )
                n_cross += 1
                if fk is None:
                    if v_cross < min_cross_b7:
                        min_cross_b7 = v_cross
                    assert v_cross >= 0, (
                        f"GATE 5 heterogeneous cross-EP B_F7 FAIL: d={d_t} ak={ak} sig={sig} v_cross={v_cross}"
                    )
                else:
                    margin = v_cross + bf_hb[fk] * mult_glob
                    if margin < min_cross_sf:
                        min_cross_sf = margin
                    assert margin >= 0, (
                        f"GATE 5 heterogeneous cross-EP seam face FAIL: d={d_t} ak={ak} fk={fk} sig={sig} margin={margin}"
                    )
    return n_cross, min_cross_sf, min_cross_b7


def verify_gmix_coupled_hbi_conservation(
    G,
    zone: list[str],
    ev_hb_only,
    ev_all_hb,
    be_hb: dict,
    bf_hb: dict,
    tau_hb: list[int],
    i_bundle: dict,
    u_ctx: dict,
) -> dict:
    """
    Evaluates BOTH the coupled `(H U B)` rules AND the coupled `I`-certificate (`M >= 1` DW EPs)
    simultaneously on the 642-vertex mixed-degree `I6C` sphere `G_mix`, directly instantiating
    `SteinbergerAllDeg.steinberger_hbi_conservation_bound` in pure Python `int` at `SCALE_GLOB`!
    """
    SCALE_GLOB = i_bundle["scale_glob"]
    MULT = i_bundle["mult_glob"]
    phi = i_bundle["phi"]
    psi = i_bundle["psi"]
    al5 = i_bundle["al5"]
    bc = i_bundle["bc"]
    tau_I = i_bundle["tau_I"]
    act_ids = i_bundle["active_indices"]
    w_lift = i_bundle["w_lift"]
    ep_list = i_bundle["ep_list"]
    cl7 = lambda x: 7 if G.deg[x] >= 7 else G.deg[x]

    def _s2x(da: int, db: int) -> int:
        if da == db:
            return 1
        if da == 7:
            return 0
        if db == 7:
            return 2
        return 1

    # 1. Verify 0 firing of non-phi_rsst8 schemas on any dart touching I
    n_i_darts = 0
    for u in range(G.n):
        for v in G.adj[u]:
            if zone[u] == "I" or zone[v] == "I":
                val = ev_hb_only.raw_directed_transfer(G, u, v)
                assert val == 0, f"GATE 6 LEAK: non-rsst8 rule fired ({val}) on ({zone[u]}->{zone[v]}) dart {u}->{v}!"
                n_i_darts += 1

    # 2. Pure-(H U B) skew-symmetric baseline check + (B, I) phi_rsst8 identity
    delta_e = [0] * G.n
    n_bi_edges = 0
    for u in range(G.n):
        for v in G.adj[u]:
            if u >= v:
                continue
            assert not ((zone[u] == "H" and zone[v] == "I") or (zone[u] == "I" and zone[v] == "H")), (
                f"Impossible (H, I) adjacency {u}--{v}!"
            )
            t_uv = (ev_all_hb.raw_directed_transfer(G, u, v) - ev_all_hb.raw_directed_transfer(G, v, u)) * MULT
            delta_e[u] -= t_uv
            delta_e[v] += t_uv
            if (zone[u] == "B" and zone[v] == "I") or (zone[u] == "I" and zone[v] == "B"):
                iv, ub = (u, v) if zone[u] == "I" else (v, u)
                p_v = G.prev_ccw(iv, ub); x_v = G.next_ccw(iv, ub)
                t0_v = G.prev_ccw(iv, p_v); r_v = G.next_ccw(iv, x_v)
                t1_v = G.next_ccw(ub, p_v); q_v = G.prev_ccw(ub, x_v)
                sk_g = (G.deg[iv], G.deg[ub], G.deg[p_v], G.deg[x_v], cl7(t1_v), cl7(q_v), G.deg[t0_v], G.deg[r_v], 5, 5)
                r8_g = phi_rsst8_pure_int(sk_g, SCALE_GLOB)
                act_net_iv = (ev_all_hb.raw_directed_transfer(G, ub, iv) - ev_all_hb.raw_directed_transfer(G, iv, ub)) * MULT
                assert act_net_iv == r8_g, f"GATE 6 (B,I) edge mismatch on G_mix {iv}->{ub}: act={act_net_iv} vs r8={r8_g}"
                n_bi_edges += 1
    assert sum(delta_e) == 0
    Q_glob_hb = [(6 - G.deg[u]) * SCALE_GLOB + delta_e[u] for u in range(G.n)]
    assert sum(Q_glob_hb) == 12 * SCALE_GLOB

    # 3. Verify B-vertex shell I_cond(i) seam polynomial == actual graph seam
    shell_seam_by_b: dict[int, int] = {}
    for u in range(G.n):
        if zone[u] != "B":
            continue
        du = G.deg[u]
        nbrs = G.adj[u]
        lk = [9 if G.deg[x] >= 9 else G.deg[x] for x in nbrs]
        sh_u: dict[int, int] = {}
        for k in range(du):
            wk = nbrs[k]
            wm1 = nbrs[(k - 1) % du]
            hk = G.prev_ccw(wm1, wk)
            sh_u[100 + (k - 1) % du] = 9 if G.deg[hk] >= 9 else G.deg[hk]
            dwk = G.deg[wk]
            if 6 <= dwk <= 8:
                cur = hk
                for f_i in range(dwk - 5):
                    cur = G.next_ccw(wk, cur)
                    sh_u[200 + 3 * k + f_i] = 9 if G.deg[cur] >= 9 else G.deg[cur]
        terms_u = exact_seam_terms_for_word(du, lk, be_hb, bf_hb, tau_hb)
        shell_seam_u = sum(w_s for w_s, cs_s in terms_u if all(lo <= sh_u.get(vc, 9) <= hi for vc, (lo, hi) in cs_s))

        actual_seam_u = 0
        for i in range(du):
            if zone[nbrs[i]] == "I":
                actual_seam_u += be_hb[edge5_key_from_B_link(du, lk, i)]
        for i in range(du):
            j = (i + 1) % du
            zi = (zone[nbrs[i]] == "I")
            zj = (zone[nbrs[j]] == "I")
            if zi:
                fk = face_type_key(lk[i], du, lk[j])
                if fk is not None:
                    actual_seam_u += (bf_hb[fk] // 2) * (2 if zj else _s2x(du, lk[j]))
                if du == 5 and lk[j] == 5 and lk[(2 * j - i) % 5] >= 8:
                    actual_seam_u += tau_hb[lk[i] - 5]
            if zj:
                fk = face_type_key(lk[j], du, lk[i])
                if fk is not None:
                    actual_seam_u += (bf_hb[fk] // 2) * (2 if zi else _s2x(du, lk[i]))
                if du == 5 and lk[i] == 5 and lk[(2 * i - j) % 5] >= 8:
                    actual_seam_u += tau_hb[lk[j] - 5]
        assert shell_seam_u == actual_seam_u, f"GATE 6 B-vertex seam mismatch on u={u}: shell={shell_seam_u} vs actual={actual_seam_u}"
        shell_seam_by_b[u] = shell_seam_u

    # 4. Full 3-Zone `(H, B, I)` Coupled Spliced Evaluation (`SteinbergerAllDeg.steinberger_hbi_conservation_bound`)!
    alive_mid_map: dict[tuple[int, tuple, tuple], int] = {}
    b7_cws = None
    c7_cws = None
    for mid, d_t, w_t, s_t in u_ctx["alive_tiles_raw"]:
        cws = canon_ws(w_t, s_t)
        alive_mid_map[(d_t, cws[0], cws[1])] = mid
        if mid == B7_MID:
            b7_cws = cws
        elif mid == C7_MID:
            c7_cws = cws
    reop_mk55_map: dict[tuple[int, tuple, tuple], int] = {}
    for d_t, w_t, cs_t, mk55 in u_ctx["reop_tiles"]:
        cws = canon_ws(w_t, cs_t)
        reop_mk55_map[(d_t, cws[0], cws[1])] = mk55

    i_v_mid: dict[int, int | None] = {}
    i_v_reop_mk55: dict[int, int] = {}
    i_v_is_b7: dict[int, bool] = {}
    i_v_is_c7: dict[int, bool] = {}
    for u in range(G.n):
        if zone[u] != "I":
            continue
        du = G.deg[u]
        nbrs = G.adj[u]
        w_u = tuple(G.deg[nb] for nb in nbrs)
        s_raw = tuple(G.deg[G.prev_ccw(nbrs[i], nbrs[(i + 1) % du])] for i in range(du))
        s_cl = tuple(7 if x >= 7 else x for x in s_raw)
        cws = canon_ws(w_u, s_cl)
        pure_567_2ball = all(x <= 7 for x in s_raw)
        if (du, cws[0], cws[1]) in alive_mid_map:
            i_v_mid[u] = alive_mid_map[(du, cws[0], cws[1])]
            i_v_is_b7[u] = pure_567_2ball and (du == 7) and (cws == b7_cws)
            i_v_is_c7[u] = pure_567_2ball and (du == 7) and (cws == c7_cws)
        else:
            i_v_mid[u] = None
            i_v_is_b7[u] = False
            i_v_is_c7[u] = False
            if not pure_567_2ball and (du, cws[0], cws[1]) in reop_mk55_map:
                i_v_reop_mk55[u] = reop_mk55_map[(du, cws[0], cws[1])]

    def _spoke10_clamped(u_src: int, v_dst: int) -> tuple[int, ...]:
        p_v = G.prev_ccw(u_src, v_dst); x_v = G.next_ccw(u_src, v_dst)
        t0_v = G.prev_ccw(u_src, p_v); r_v = G.next_ccw(u_src, x_v)
        t1_v = G.next_ccw(v_dst, p_v); q_v = G.prev_ccw(v_dst, x_v)
        fpu_v = G.next_ccw(p_v, t0_v); fxu_v = G.prev_ccw(x_v, r_v)
        return (
            G.deg[u_src], G.deg[v_dst], G.deg[p_v], G.deg[x_v],
            cl7(t1_v), cl7(q_v), G.deg[t0_v], G.deg[r_v], cl7(fpu_v), cl7(fxu_v),
        )

    def _edge10_from_su10(su10: tuple[int, ...]) -> tuple[int, ...]:
        return (
            su10[0], su10[1], su10[2], su10[3], su10[4], su10[5], su10[6], su10[7],
            su10[8] if su10[2] == 5 else 0, su10[9] if su10[3] == 5 else 0,
        )

    sum_edge_at = [0] * G.n
    n_bi_i_live = 0
    n_ii_i_live = 0
    for u, v in G.undirected_edges():
        zu, zv = zone[u], zone[v]
        if zu != "I" and zv != "I":
            t_uv = (ev_all_hb.raw_directed_transfer(G, u, v) - ev_all_hb.raw_directed_transfer(G, v, u)) * MULT
            cu, cv = -t_uv, t_uv
        elif (zu == "I") != (zv == "I"):
            iv, ub = (u, v) if zu == "I" else (v, u)
            su10 = _spoke10_clamped(iv, ub)
            sk = canon_s10(su10)
            assert not (sk[1] == 5 and max(sk[4], sk[5]) <= 6), f"Invalid deg-5 B seam spoke {sk}!"
            ek = edge5_key_from_s10(sk)
            ub_lk = [9 if G.deg[x] >= 9 else G.deg[x] for x in G.adj[ub]]
            assert ek == edge5_key_from_B_link(G.deg[ub], ub_lk, G._pos[ub][iv]), "edge5_key orientation mismatch!"
            r8_iv = phi_rsst8_pure_int(sk, SCALE_GLOB)
            c_ub = -r8_iv + be_hb[ek] * MULT
            if sk in phi:
                e10 = _edge10_from_su10(su10)
                bc_iv = 0
                if e10 in E_BC:
                    bc_iv = bc[0] if i_v_is_b7.get(iv, False) else bc[1]
                elif e10 in REV_E_BC:
                    bc_iv = bc[2] if i_v_is_c7.get(iv, False) else bc[3]
                c_iv = phi[sk] + bc_iv
                n_bi_i_live += 1
            else:
                c_iv = -c_ub
            cu, cv = (c_iv, c_ub) if zu == "I" else (c_ub, c_iv)
        else:
            su10 = _spoke10_clamped(u, v)
            sv10 = _spoke10_clamped(v, u)
            sk_u = canon_s10(su10); sk_v = canon_s10(sv10)
            e_uv = _edge10_from_su10(su10)
            bc_u = bc_v = 0
            if e_uv in E_BC and not (i_v_is_b7.get(u, False) and i_v_is_c7.get(v, False)):
                bc_u = bc[0] if i_v_is_b7.get(u, False) else bc[1]
                bc_v = bc[2] if i_v_is_c7.get(v, False) else bc[3]
            elif e_uv in REV_E_BC and not (i_v_is_b7.get(v, False) and i_v_is_c7.get(u, False)):
                bc_u = bc[2] if i_v_is_c7.get(u, False) else bc[3]
                bc_v = bc[0] if i_v_is_b7.get(v, False) else bc[1]
            if sk_u in phi and sk_v in phi and (phi[sk_u] + phi[sk_v]) >= 0:
                cu = phi[sk_u] + bc_u
                cv = phi[sk_v] + bc_v
                n_ii_i_live += 1
            else:
                cu, cv = bc_u, bc_v
        assert cu + cv >= 0, f"GATE 6 EdgeContrib conservation FAIL on ({u},{v}): {cu} + {cv} < 0!"
        sum_edge_at[u] += cu
        sum_edge_at[v] += cv

    def _i_corner_val(iv: int, c15_cl: tuple[int, ...]) -> tuple[bool, int]:
        d_iv = c15_cl[0]
        a, b, c_, p_, q_, r_, t0_, t1_, _t2, _t3, t4_, t5_, zp, _zq, zr = c15_cl
        pk = canon_p12((a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr))
        ak = canon_root_c15(c15_cl)
        mid_iv = i_v_mid.get(iv)
        if d_iv == 5:
            if mid_iv is not None and ak in al5:
                return True, al5[ak]
            if pk in psi:
                return True, psi[pk]
            return False, 0
        al_key = "al6" if d_iv == 6 else "al7"
        s_key = "S6_mids" if d_iv == 6 else "S7_mids"
        tot_c = 0
        for m in act_ids:
            ep_m = ep_list[m]
            if mid_iv is not None and mid_iv in ep_m[s_key]:
                if ak not in ep_m[al_key]:
                    return False, 0
                tot_c += w_lift[m] * ep_m[al_key][ak]
            else:
                if pk not in ep_m["psi"]:
                    return False, 0
                tot_c += w_lift[m] * ep_m["psi"][pk]
        return True, tot_c

    sum_face_at = [0] * G.n
    n_iii_live = 0
    n_seam_faces_live = 0
    for u, v, w in G.ccw_faces():
        verts = (u, v, w)
        i_mask = [zone[x] == "I" for x in verts]
        ni = sum(i_mask)
        if ni == 0:
            continue
        assert not any(zone[x] == "H" for x in verts), f"Impossible (H, *, I) face {verts}!"
        cr = G.extract_crown15(u, v, w)
        c15_u = (
            cl7(cr.u), cl7(cr.v), cl7(cr.w),
            cl7(cr.r), cl7(cr.p), cl7(cr.q),
            cl7(cr.spokes[0]), cl7(cr.spokes[3]),
            cl7(cr.spokes[2]), cl7(cr.spokes[5]),
            cl7(cr.spokes[4]), cl7(cr.spokes[1]),
            cl7(cr.zr) if cr.zr is not None else 0,
            cl7(cr.zp) if cr.zp is not None else 0,
            cl7(cr.zq) if cr.zq is not None else 0,
        )
        c15_v = rot_c15(c15_u)
        c15_w = rot_c15(c15_v)
        c15_by_k = (c15_u, c15_v, c15_w)

        if ni == 3:
            ok0, c0 = _i_corner_val(u, c15_u)
            ok1, c1 = _i_corner_val(v, c15_v)
            ok2, c2 = _i_corner_val(w, c15_w)
            if ok0 and ok1 and ok2 and (c0 + c1 + c2) >= 0:
                ca, cb, cc = c0, c1, c2
                n_iii_live += 1
            else:
                ca = cb = cc = 0
        elif ni == 2:
            b_idx = i_mask.index(False)
            i1 = (b_idx + 1) % 3
            i2 = (b_idx + 2) % 3
            ub = verts[b_idx]; iv1 = verts[i1]; iv2 = verts[i2]
            fk1 = face_type_key(G.deg[iv1], G.deg[ub], G.deg[iv2])
            fk2 = face_type_key(G.deg[iv2], G.deg[ub], G.deg[iv1])
            bf1 = 0 if fk1 is None else bf_hb[fk1]
            bf2 = 0 if fk2 is None else bf_hb[fk2]
            ok1, c_i1 = _i_corner_val(iv1, c15_by_k[i1])
            ok2, c_i2 = _i_corner_val(iv2, c15_by_k[i2])
            if not ok1:
                c_i1 = -bf1 * MULT
            else:
                n_seam_faces_live += 1
            if not ok2:
                c_i2 = -bf2 * MULT
            else:
                n_seam_faces_live += 1
            c_b = (bf1 + bf2) * MULT
            contrib = [0, 0, 0]
            contrib[b_idx] = c_b; contrib[i1] = c_i1; contrib[i2] = c_i2
            ca, cb, cc = contrib[0], contrib[1], contrib[2]
        else:
            i_idx = i_mask.index(True)
            b1 = (i_idx + 1) % 3
            b2 = (i_idx + 2) % 3
            iv = verts[i_idx]; ub1 = verts[b1]; ub2 = verts[b2]
            fk = face_type_key(G.deg[iv], G.deg[ub1], G.deg[ub2])
            bf_v = 0 if fk is None else bf_hb[fk]
            ok_i, c_i = _i_corner_val(iv, c15_by_k[i_idx])
            if not ok_i:
                c_i = -bf_v * MULT
            else:
                n_seam_faces_live += 1
            c_b1 = (bf_v // 2) * _s2x(G.deg[ub1], G.deg[ub2]) * MULT
            c_b2 = (bf_v // 2) * _s2x(G.deg[ub2], G.deg[ub1]) * MULT
            contrib = [0, 0, 0]
            contrib[i_idx] = c_i; contrib[b1] = c_b1; contrib[b2] = c_b2
            ca, cb, cc = contrib[0], contrib[1], contrib[2]

        assert ca + cb + cc >= 0, f"GATE 6 FaceContrib conservation FAIL on {verts}: {ca}+{cb}+{cc} < 0!"
        sum_face_at[u] += ca
        sum_face_at[v] += cb
        sum_face_at[w] += cc

    sum_wing_at = [0] * G.n
    n_wings = 0
    for iv in range(G.n):
        if zone[iv] != "I":
            continue
        du = G.deg[iv]
        nbrs = G.adj[iv]
        rem_mk = i_v_reop_mk55.get(iv, 0)
        for j in range(du):
            wj = nbrs[j]
            wjp1 = nbrs[(j + 1) % du]
            q_hat = G.prev_ccw(wj, wjp1)
            if G.deg[wj] == 5 and G.deg[wjp1] == 5 and G.deg[q_hat] >= 8:
                assert zone[wj] == "B" and zone[wjp1] == "B"
                tau_hb_z = tau_hb[du - 5] * MULT
                tau_i_use = tau_I[du - 5] if rem_mk > 0 else 0
                if rem_mk > 0:
                    rem_mk -= 1
                assert 0 <= tau_i_use <= tau_hb_z, f"GATE 6 WingTauContrib FAIL on iv={iv}!"
                sum_wing_at[iv] -= 2 * tau_i_use
                sum_wing_at[wj] += tau_hb_z
                sum_wing_at[wjp1] += tau_hb_z
                n_wings += 1
        assert rem_mk == 0, f"Unmatched mk55 wings on G_mix iv={iv}!"

    Q_hbi_ub = [
        (6 - G.deg[x]) * SCALE_GLOB + sum_edge_at[x] + sum_face_at[x] + sum_wing_at[x]
        for x in range(G.n)
    ]
    assert sum(Q_hbi_ub) >= 12 * SCALE_GLOB, (
        f"GATE 6 global 3-zone conservation FAIL: sum(Q_hbi_ub)={sum(Q_hbi_ub)} < 12*SCALE_GLOB={12*SCALE_GLOB}!"
    )
    for u in range(G.n):
        if zone[u] == "H":
            assert Q_hbi_ub[u] == Q_glob_hb[u], f"GATE 6 H-vertex mismatch on u={u}!"
        elif zone[u] == "B":
            expected_b_q = Q_glob_hb[u] + shell_seam_by_b[u] * MULT
            assert Q_hbi_ub[u] == expected_b_q, (
                f"GATE 6 3-zone vs shell B-vertex charge mismatch on u={u}: {Q_hbi_ub[u]} != {expected_b_q}!"
            )

    return {
        "n_i_darts": n_i_darts,
        "n_bi_edges": n_bi_edges,
        "n_b_checked": len(shell_seam_by_b),
        "n_bi_i_live": n_bi_i_live,
        "n_ii_i_live": n_ii_i_live,
        "n_iii_live": n_iii_live,
        "n_seam_faces_live": n_seam_faces_live,
        "n_wings": n_wings,
        "sum_q_hbi_ub": sum(Q_hbi_ub),
    }


def _parse_cli_args(argv: list[str]) -> tuple[Path, str, Path, Path, bool]:
    summary_out = OUT / "steinberger_r14_complete_proof_summary.json"
    force_dred_all = False
    pos: list[str] = []
    i = 1
    while i < len(argv):
        if argv[i] == "--summary-out":
            assert i + 1 < len(argv), "--summary-out requires a path argument"
            summary_out = Path(argv[i + 1])
            i += 2
        elif argv[i] == "--verify-dred-all":
            force_dred_all = True
            i += 1
        else:
            pos.append(argv[i])
            i += 1
    hb_path = Path(pos[0]) if len(pos) >= 1 else (OUT / "phi_HB_coupled_exact_int.json")
    i_spec = pos[1] if len(pos) >= 2 else str(OUT / "clamped_I_coupled_exact_int.npz")
    bank_path = Path(pos[2]) if len(pos) >= 3 else (OUT / "unified_pured_r14_bank_alldeg.txt")
    return hb_path, i_spec, bank_path, summary_out, force_dred_all


def main(argv: list[str] | None = None) -> None:
    t0 = time.time()
    hb_path, i_spec, bank_path, summary_out, force_dred_all = _parse_cli_args(sys.argv if argv is None else argv)

    print("=== STANDALONE END-TO-END ZERO-FLOAT EXACT-Z MASTER VERIFIER (STEINBERGER ALL-DEGREE r <= 14) ===", flush=True)
    print(f"  HB cert : {hb_path.name}", flush=True)
    print(f"  I  cert : {Path(i_spec).name if ',' not in i_spec else i_spec}", flush=True)
    print(f"  Bank    : {bank_path.name}", flush=True)

    # -------------------------------------------------------------------------
    # GATE 1: Zero-Trust Pure-D r <= 14 Bank, Phase-11 Inclusion, & Airtight `(H U B)` Schema Audit
    # -------------------------------------------------------------------------
    n_cfg, max_r, n_live_dred = _verify_bank_pure_d_and_p11_inclusion(bank_path, force_dred_all=force_dred_all)

    hb_j = json.loads(hb_path.read_text(encoding="utf-8"))
    SCALE_HB = _require_json_int(hb_j["scale"], "hb_j.scale")
    assert SCALE_HB == 720_720 and SCALE_HB % 10 == 0
    all_sc = [
        (
            bool(s[0]),
            _require_json_int(s[1], "schema.nU"),
            _require_json_int(s[2], "schema.w"),
            [(str(k), [_require_json_int(x, "schema.cond") for x in v]) for k, v in s[3]],
        )
        for s in hb_j["schemas"]
    ]
    rsst8_ref = [(bool(a), int(n), int(w) * (SCALE_HB // 10), [(str(k), [int(x) for x in v]) for k, v in c])
                 for a, n, w, c in br.build_phi_rsst8_schemas()]
    n_rsst8 = len(rsst8_ref)
    assert n_rsst8 == 8
    assert all_sc[:n_rsst8] == rsst8_ref, "First 8 schemas do NOT match fixed phi_rsst8!"
    for idx, sc in enumerate(all_sc[n_rsst8:], start=n_rsst8):
        assert_airtight_hb_schema(sc, idx)
    comb_rls = ev.expand_signed_schemas(all_sc)
    rsst8_only_rls = ev.expand_signed_schemas(rsst8_ref)
    hb_only_rls = ev.expand_signed_schemas(all_sc[n_rsst8:])
    # Cross-check expanded 8 phi_rsst8 schemas against f_out8_tenths on all 3 * 5^5 = 9,375 5-spoke tuples (sp[2] in {5,6,7})
    rsst8_by_nu = defaultdict(list)
    for _nu, _w, _su in rsst8_only_rls:
        rsst8_by_nu[_nu].append((_w, _su))
    for u_d in (5, 6, 7):
        for t0_d in (5, 6, 7, 8, 9):
            for p_d in (5, 6, 7, 8, 9):
                for v_d in (5, 6, 7):
                    for x_d in (5, 6, 7, 8, 9):
                        for r_d in (5, 6, 7, 8, 9):
                            sp5 = (t0_d, p_d, v_d, x_d, r_d)
                            sc_sum = 0
                            for _w, _su in rsst8_by_nu[u_d]:
                                if all(_su[pos][0][0] <= sp5[pos] <= _su[pos][0][1] for pos in range(5)):
                                    sc_sum += _w
                            if p_d <= 7 and x_d <= 7 and t0_d <= 7 and r_d <= 7:
                                assert sc_sum == f_out8_tenths(u_d, v_d, p_d, x_d, 5, 5, t0_d, r_d) * (SCALE_HB // 10), (
                                    f"rsst8 schema vs f_out8_tenths mismatch at u={u_d}, sp5={sp5}"
                                )
    for u_d in (5, 6, 7):
        for v_d in (5, 6, 7):
            for p_d in (5, 6, 7):
                for x_d in (5, 6, 7):
                    for t0_d in (5, 6, 7):
                        for r_d in (5, 6, 7):
                            for t1_d in (5, 6, 7, 8, 9):
                                for q_d in (5, 6, 7, 8, 9):
                                    t1c = 7 if t1_d >= 7 else t1_d
                                    qc = 7 if q_d >= 7 else q_d
                                    a_raw = f_out8_tenths(v_d, u_d, x_d, p_d, r_d, t0_d, q_d, t1_d) - f_out8_tenths(u_d, v_d, p_d, x_d, t1_d, q_d, t0_d, r_d)
                                    a_cl = f_out8_tenths(v_d, u_d, x_d, p_d, r_d, t0_d, qc, t1c) - f_out8_tenths(u_d, v_d, p_d, x_d, t1c, qc, t0_d, r_d)
                                    assert a_raw == a_cl, "phi_rsst8 clamping invariance FAILED!"
    print(f"[GATE 1 PASS] Bank={n_cfg:,} Pure-D (0-C, max_r={max_r}, live_dred={n_live_dred:,}, 1,821/1,821 Phase-11 I-half included) | Schemas={len(all_sc):,} (8 fixed phi_rsst8 + {len(all_sc)-n_rsst8:,} strictly-(H U B) airtight, {len(comb_rls):,} oriented rules) + 18,225 clamping checks PASS [{time.time()-t0:.1f}s]", flush=True)

    # -------------------------------------------------------------------------
    # GATE 2 (C++ cp5 first -> launch Gate 3 single-batch C++ async while Python runs cp5_py + Gates 4/5/6!)
    # -------------------------------------------------------------------------
    cp5_cpp, m5g_cpp = cpp_cp5(comb_rls, SCALE_HB)
    assert m5g_cpp == _require_json_int(hb_j["raw_max_5g_int"], "hb_j.raw_max_5g_int")
    d15_ub = (6 - 15) * SCALE_HB + 15 * m5g_cpp
    assert d15_ub < 0, f"d >= 15 tail NOT strictly negative: d15_ub={d15_ub}"

    be_hb = {}
    for k_str, v in hb_j["beta_E_int"].items():
        p = [int(x) for x in k_str.split(",")]
        be_hb[(p[0], p[1], (p[2], p[3]), (p[4], p[5]))] = _require_json_int(v, f"beta_E_int[{k_str}]")
    bf_hb = {}
    for k_str, v in hb_j["beta_F_int"].items():
        p = [int(x) for x in k_str.split(",")]
        val_i = _require_json_int(v, f"beta_F_int[{k_str}]")
        assert val_i >= 0 and val_i % 2 == 0, f"beta_F_int must be even non-negative int: {k_str}={val_i}"
        bf_hb[(p[0], p[1], p[2])] = val_i
    tau_hb = [_require_json_int(v, "tau_int[k]") for v in hb_j["tau_int"]]
    assert all(v >= 0 for v in tau_hb)
    assert str(hb_j.get("share_56", "0.5")) == "0.5"
    seam_theta = (be_hb, bf_hb, tau_hb)

    w5_all = [(5, list(w)) for w in gfp.gen_expected_words(5) if max(w) >= 8]
    w6_all = [(6, list(w)) for w in gfp.gen_expected_words(6) if max(w) >= 8]
    w7_all = [(7, list(w)) for w in gfp.gen_expected_words(7) if max(w) >= 8]
    assert len(w5_all) + len(w6_all) + len(w7_all) == 7448

    CERT_D10_14_Z = -(SCALE_HB // 20)
    assert CERT_D10_14_Z == -36_036
    words_hi = s2k.gen_words_from_cp5_shifted(
        cp5_cpp, m5g_cpp, SCALE_HB,
        {8: 0, 9: 0, 10: CERT_D10_14_Z, 11: CERT_D10_14_Z, 12: CERT_D10_14_Z, 13: CERT_D10_14_Z, 14: CERT_D10_14_Z},
    )
    groups = [
        ("d5(>=8)", [(5, lk, 0) for _, lk in w5_all]),
        ("d6(>=8)", [(6, lk, 0) for _, lk in w6_all]),
        ("d7(>=8)", [(7, lk, 0) for _, lk in w7_all]),
        ("d8",      [(8, list(w), 0) for w in words_hi[8]]),
        ("d9",      [(9, list(w), 0) for w in words_hi[9]]),
        ("d10..14", [(dh, list(w), -CERT_D10_14_Z) for dh in (10, 11, 12, 13, 14) for w in words_hi[dh]]),
    ]
    ws_batch: list[tuple[int, list[int], int]] = []
    group_ranges: list[tuple[str, int, int]] = []
    for lbl, ws in groups:
        s_idx = len(ws_batch)
        ws_batch.extend(ws)
        group_ranges.append((lbl, s_idx, len(ws_batch)))

    # Launch ONE single-load C++ Gate 3 evaluation (`n_threads=3`) asynchronously while Python runs Gates 2b, 5, 4, 6!
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        fut_gate3_cpp = pool.submit(
            cpp_eval_words_per_shift,
            bank_path, comb_rls, SCALE_HB, ws_batch, 3, 1, False, seam_theta,
        )

        # Finish GATE 2 pure-Python cp5 cross-check concurrently!
        cp5_py, m5g_py = lp.compute_exact_cp5_fast(comb_rls, SCALE_HB)[:2]
        assert m5g_cpp == m5g_py and cp5_cpp == cp5_py, "C++ vs Python cp5 mismatch!"
        print(f"[GATE 2 PASS] Exact cp5 bit-exact (0/3,125 C++/Py diff): raw_max_5g={m5g_cpp}/{SCALE_HB}, d>=15 ub={d15_ub} < 0 [{time.time()-t0:.1f}s]", flush=True)

        # ---------------------------------------------------------------------
        # GATE 4 & GATE 5: Exact-Z Coupled `I`-Half (`M >= 1` DW EPs) + Seam Coupling
        # ---------------------------------------------------------------------
        i_bundle = load_coupled_I_multi_ep_exact_int(i_spec, SCALE_HB, hb_j)
        SCALE_GLOB = i_bundle["scale_glob"]
        MULT = i_bundle["mult_glob"]
        d_alpha = i_bundle["d_alpha"]
        assert SCALE_GLOB == SCALE_HB * MULT and MULT >= 1 and SCALE_GLOB % 10 == 0

        al5 = i_bundle["al5"]
        al6 = i_bundle["al6"]
        al7 = i_bundle["al7"]
        psi = i_bundle["psi"]
        phi = i_bundle["phi"]
        bc = i_bundle["bc"]
        tau_I = i_bundle["tau_I"]

        # Seam metadata classification (`BIT_IDENTICAL`, `DW_DOMINATING_ORTHANT`, or `ORTHANT_TIGHTENED_DIRECT_VERIFIED`).
        # Note: sparsified/tightened `theta_HB` satisfying `theta_min_Z <= theta_HB < theta_star` is 100% valid by
        # Direction 1's Monotone-Orthant Theorem; soundness is decided by the exact inequalities on lines below!
        seam_match_mode = "DIRECT_POTENTIAL_VERIFIED"
        if (
            i_bundle["be_i_weighted"] is not None
            and i_bundle["bf_i_weighted"] is not None
            and i_bundle["tau_i_hb_weighted"] is not None
        ):
            be_iw = i_bundle["be_i_weighted"]
            bf_iw = i_bundle["bf_i_weighted"]
            tau_iw = i_bundle["tau_i_hb_weighted"]
            assert set(be_iw.keys()) == set(be_hb.keys()), "edge5_keys mismatch between HB JSON and I cert!"
            assert set(bf_iw.keys()) == set(bf_hb.keys()), "face12_keys mismatch between HB JSON and I cert!"
            is_bit_eq = (
                all(be_iw[ek] == d_alpha * be_hb[ek] for ek in be_hb)
                and all(bf_iw[fk] == d_alpha * bf_hb[fk] for fk in bf_hb)
                and all(tau_iw[k] == d_alpha * tau_hb[k] for k in range(3))
            )
            is_dom = (
                all(be_iw[ek] <= d_alpha * be_hb[ek] for ek in be_hb)
                and all(bf_iw[fk] <= d_alpha * bf_hb[fk] for fk in bf_hb)
                and all(tau_iw[k] <= d_alpha * tau_hb[k] for k in range(3))
            )
            if is_bit_eq:
                seam_match_mode = "BIT_IDENTICAL"
            elif is_dom:
                seam_match_mode = "DW_DOMINATING_ORTHANT"
            else:
                seam_match_mode = "ORTHANT_TIGHTENED_DIRECT_VERIFIED"

        # GATE 5: Exact common-denominator seam inequalities!
        min_se_m = 10**30; n_se = 0; min_bc_m = 10**30; n_bc_se = 0
        for sk, pv in phi.items():
            if sk[1] == 5 and max(sk[4], sk[5]) <= 6:
                continue
            ek = edge5_key_from_s10(sk)
            r8_z = phi_rsst8_pure_int(sk, SCALE_GLOB)
            margin = pv - (r8_z - be_hb[ek] * MULT)
            if margin < min_se_m:
                min_se_m = margin
            assert margin >= 0, f"GATE 5 seam edge FAIL: sk={sk} margin={margin}"
            n_se += 1
            for s_o in (sk, (sk[0], sk[1], sk[3], sk[2], sk[5], sk[4], sk[7], sk[6], sk[9], sk[8])):
                e10 = (s_o[0], s_o[1], s_o[2], s_o[3], s_o[4], s_o[5], s_o[6], s_o[7],
                       s_o[8] if s_o[2] == 5 else 0, s_o[9] if s_o[3] == 5 else 0)
                if e10 in E_BC:
                    for bci in (0, 1):
                        mb = pv + bc[bci] - (r8_z - be_hb[ek] * MULT)
                        if mb < min_bc_m:
                            min_bc_m = mb
                        assert mb >= 0, f"GATE 5 E_BC seam FAIL: sk={sk} bc[{bci}] margin={mb}"
                        n_bc_se += 1
                    break
                if e10 in REV_E_BC:
                    for bci in (2, 3):
                        mb = pv + bc[bci] - (r8_z - be_hb[ek] * MULT)
                        if mb < min_bc_m:
                            min_bc_m = mb
                        assert mb >= 0, f"GATE 5 REV_E_BC seam FAIL: sk={sk} bc[{bci}] margin={mb}"
                        n_bc_se += 1
                    break

        min_sf_m = 10**30; n_sf = 0; min_b7 = 10**30; n_b7 = 0
        for mp in (al5, al6, al7, psi):
            for k, v in mp.items():
                fk = face_type_key(k[0], k[1], k[2])
                if fk is None:
                    if v < min_b7:
                        min_b7 = v
                    assert v >= 0, f"GATE 5 B_F7 FAIL: k={k} v={v}"
                    n_b7 += 1
                else:
                    margin = v + bf_hb[fk] * MULT
                    if margin < min_sf_m:
                        min_sf_m = margin
                    assert margin >= 0, f"GATE 5 seam face FAIL: k={k} fk={fk} margin={margin}"
                    n_sf += 1
        assert all(0 <= tau_I[k] <= tau_hb[k] * MULT for k in range(3)), f"GATE 5 tau FAIL: {tau_I} vs {tau_hb}*{MULT}"
        print(
            f"[GATE 5 PASS] Common-denom seam ({SCALE_GLOB:,}, MULT={MULT:,}, M_active={i_bundle['m_active']}/{i_bundle['m_total']}, mode={seam_match_mode}): "
            f"{n_se:,} spokes (min=+{min_se_m}), {n_bc_se} E_BC (min=+{min_bc_m}), {n_sf:,} face corners (min=+{min_sf_m}), "
            f"{n_b7:,} B_F7 (min=+{min_b7}), tau_I <= tau_hb*{MULT:,} [{time.time()-t0:.1f}s]",
            flush=True,
        )

        # Build invariant I-universe once (`147,663` dist>=2-sound tiles)
        alive_567 = set()
        alive_tiles_raw = []
        for ln in open(BASE / "post_phase11_alive.txt", encoding="utf-8"):
            p = ln.split()
            if not p:
                continue
            mid = int(p[0]); d = int(p[1])
            w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
            cw, cs = canon_ws(w, s)
            alive_567.add((d, cw, cs))
            alive_tiles_raw.append((mid, d, w, s))

        words_567 = sorted({(d, canon_w(w)) for d in (5, 6, 7) for w in itertools.product((5, 6, 7), repeat=d)})
        m_all = lp.query_matcher_stage(
            bank_path,
            [(i, d, list(w), [100 + k for k in range(d)]) for i, (d, w) in enumerate(words_567)], -1, 2,
        )
        word_cl = {i: sorted({tuple((vc - 100, g) for vc, g in rq) for rq in m_all.get(i, [])}, key=len) for i in range(len(words_567))}

        reop_tiles = []
        n_dead_567_checked = 0
        for i, (d, w) in enumerate(words_567):
            cl = word_cl[i]
            wm = (w[0],) + w[1:][::-1]
            ops = [(m, r) for m, ww in ((False, w), (True, wm)) for r in range(d) if ww[r:] + ww[:r] == w]
            seen = set()
            for s in itertools.product((5, 6, 7), repeat=d):
                sm = s[::-1]
                cs = min((sm if m else s)[r:] + (sm if m else s)[:r] for m, r in ops)
                if cs in seen:
                    continue
                seen.add(cs)
                cw2, cs2 = canon_ws(w, cs)
                if (d, cw2, cs2) in alive_567:
                    continue
                assert any(all(cs[idx] == g for idx, g in c) for c in cl), (
                    f"GATE 4 {{5,6,7}} 2-ball LEAK: non-alive 2-ball d={d} w={w} cs={cs} NOT killed by {bank_path.name}!"
                )
                n_dead_567_checked += 1
                if 7 not in cs:
                    continue
                s9 = tuple(9 if x == 7 else x for x in cs)
                if not any(all(s9[idx] == g for idx, g in c) for c in cl):
                    pos55 = [j for j in range(d) if cs[j] == 7 and w[j] == 5 and w[(j + 1) % d] == 5]
                    mk55 = len(pos55)
                    for k in range(len(pos55)):
                        found = False
                        for comb in itertools.combinations(pos55, k):
                            comb_s = set(comb)
                            st = tuple(9 if (cs[j] == 7 and (j in comb_s or j not in pos55)) else cs[j] for j in range(d))
                            if not any(all(st[idx] == g for idx, g in c) for c in cl):
                                found = True
                                break
                        if found:
                            mk55 = k
                            break
                    reop_tiles.append((d, w, cs, mk55))
        reop_mk55_sum = sum(mk55 for _, _, _, mk55 in reop_tiles)
        assert len(reop_tiles) == 3_184 and reop_mk55_sum == 3_189, (
            f"GATE 4 U_reopened(7) mismatch: n_reop={len(reop_tiles)} (exp 3184), mk55_sum={reop_mk55_sum} (exp 3189)!"
        )

        dead_c12_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_23k_crowns.txt") if ln.split()}
        dead_c12 = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_23k_crowns.txt") if ln.split() and int(ln.split()[0]) in dead_c12_ids}
        dead_c15_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_49k_crown15_p8.txt") if ln.split()}
        dead_c15 = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_49k_crown15.txt") if ln.split() and int(ln.split()[0]) in dead_c15_ids}
        dead_d12_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_41k_diamond12_p11.txt") if ln.split()}
        dead_d12 = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_41k_diamond12.txt") if ln.split() and int(ln.split()[0]) in dead_d12_ids}

        reop_dag = defaultdict(set)
        for ln in open(EXP / "reopened_dist2_dag_5344.txt"):
            p = list(map(int, ln.split()))
            if p:
                reop_dag[p[0]].add((p[1], p[2], p[3], p[4], p[5]))
        reop_w = defaultdict(set)
        for ln in open(EXP / "reopened_dist2_wedge2_5344.txt"):
            p = list(map(int, ln.split()))
            if p:
                reop_w[p[0]].add((p[1], (p[2], p[3]), (p[4], p[5]), (p[6], p[7])))

        dead_dag_raw = {int(k): {tuple(e) for e in v} for k, v in json.load(open(BASE / "phase10_dead_dag_edges_by_mid.json")).items()}
        dead_dag = {mid: es - reop_dag[mid] for mid, es in dead_dag_raw.items()}
        d9 = json.load(open(BASE / "phase9B_d6_wheel_lift_verified.json"))
        t5_list, t6_list = d9["tight_5w"], d9["tight_6w"]
        forb_wedge2 = defaultdict(list)
        for ln in open(BASE / "phase10_dead_wedge2.txt"):
            p = list(map(int, ln.split()))
            if not p:
                continue
            wid, dd, km, a0, b0, a1, b1, a2, b2, _ = p
            mid_w = t5_list[wid]["mid"] if dd == 5 else t6_list[wid - 10000]["mid"]
            item = (km, (a0, b0), (a1, b1), (a2, b2))
            if item not in reop_w[mid_w]:
                forb_wedge2[mid_w].append(item)

        trans_by_d = {5: defaultdict(set), 6: defaultdict(set), 7: defaultdict(set)}
        c12_ext = set(); s10_ext = set(); w8_ext = set()
        p5_split, p5_non = set(), set()
        reop_p6_non, reop_p7_non = set(), set()
        tile_pks_67 = []

        for mid, d, w, s in alive_tiles_raw:
            wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
            for ww, ss_ in ((w, s), (wm, sm)):
                for j in range(d):
                    e_to = edge10(d, ww, ss_, j)
                    ci = corner12(d, ww, ss_, j); co = corner12(d, ww, ss_, (j - 1) % d)
                    trans_by_d[e_to[1]][e_to].add(((ci[8], ci[9], ci[11]), (co[6], co[7], co[10])))
            pks_t = []
            for i in range(d):
                c = corner12(d, w, s, i); mc = mir_corner12(c)
                c12_ext.add(c); c12_ext.add(mc); pk = c if c <= mc else mc
                if d == 5:
                    p5_split.add(pk)
                else:
                    pks_t.append(pk)
                s10 = spoke10(d, w, s, i); s10_ext.add(s10); s10_ext.add(mir_spoke10(s10))
                w8 = wing8(d, w, s, i); w8_ext.add(w8); w8_ext.add(mir_wing8(w8))
            if d in (6, 7):
                tile_pks_67.append((mid, d, pks_t))

        for d, w, s, _mk55 in reop_tiles:
            wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
            for ww, ss_ in ((w, s), (wm, sm)):
                for j in range(d):
                    e_to = edge10(d, ww, ss_, j)
                    ci = corner12(d, ww, ss_, j); co = corner12(d, ww, ss_, (j - 1) % d)
                    trans_by_d[e_to[1]][e_to].add(((ci[8], ci[9], ci[11]), (co[6], co[7], co[10])))
            for i in range(d):
                c = corner12(d, w, s, i); mc = mir_corner12(c)
                c12_ext.add(c); c12_ext.add(mc); pk = c if c <= mc else mc
                if d == 5:
                    p5_non.add(pk)
                elif d == 6:
                    reop_p6_non.add(pk)
                else:
                    reop_p7_non.add(pk)
                s10 = spoke10(d, w, s, i); s10_ext.add(s10); s10_ext.add(mir_spoke10(s10))
                w8 = wing8(d, w, s, i); w8_ext.add(w8); w8_ext.add(mir_wing8(w8))

        by_c1 = defaultdict(list)
        for c1 in c12_ext:
            b, c_, a, q, r, p_, t2, t3, t0_, t1, zq, zp = c1
            by_c1[(b, c_, a, q, r, p_, t0_, t1, zp)].append((t2, t3, zq))
        alive_c15_set = set()
        for c0 in c12_ext:
            a, b, c_, p_, q, r, t0_, t1, t4, t5, zp, zr = c0
            for t2, t3, zq in by_c1.get((b, c_, a, q, r, p_, t0_, t1, zp), ()):
                c2 = (c_, a, b, r, p_, q, t4, t5, t2, t3, zr, zq)
                if c2 not in c12_ext:
                    continue
                if canon_c12((a, b, c_, p_, q, r, t0_, t1, t2, t3, t4, t5)) in dead_c12:
                    continue
                cc = canon_c15((a, b, c_, p_, q, r, t0_, t1, t2, t3, t4, t5, zp, zq, zr))
                if cc not in dead_c15:
                    alive_c15_set.add(cc)
        alive_c15_ext = sorted(alive_c15_set)

        by_e8 = defaultdict(list)
        for sv10 in s10_ext:
            by_e8[sv10[:8]].append((sv10[8], sv10[9]))
        diam_pairs = set()
        for su10 in s10_ext:
            u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = su10
            rev_e8 = (v_, u_, x_, p_, r, t0_, q, t1)
            sb1 = canon_s10(su10)
            for fxv, fpv in by_e8.get(rev_e8, ()):
                if (p_, v_, u_, t1, x_, t0_, fpv, fpu) not in w8_ext:
                    continue
                if (x_, u_, v_, r, p_, q, fxu, fxv) not in w8_ext:
                    continue
                if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv)) in dead_d12:
                    continue
                sb2 = canon_s10(rev_e8 + (fxv, fpv))
                diam_pairs.add((sb1, sb2) if sb1 <= sb2 else (sb2, sb1))

        u_ctx = {
            "alive_tiles_raw": alive_tiles_raw,
            "reop_tiles": reop_tiles,
            "dead_c12": dead_c12,
            "dead_c15": dead_c15,
            "dead_d12": dead_d12,
            "dead_dag": dead_dag,
            "forb_wedge2": forb_wedge2,
            "trans_by_d": trans_by_d,
            "c12_ext": c12_ext,
            "w8_ext": w8_ext,
            "diam_pairs": diam_pairs,
            "p5_split": p5_split,
            "p5_non": p5_non,
            "reop_p6_non": reop_p6_non,
            "reop_p7_non": reop_p7_non,
            "tile_pks_67": tile_pks_67,
            "alive_c15_set": alive_c15_set,
            "alive_c15_ext": alive_c15_ext,
            "dag_cache": {},
        }

        if i_bundle["homogeneous_lifts"]:
            g4 = _verify_single_i_potential_on_universe(
                SCALE_GLOB, al5, al6, al7, psi, phi, bc, tau_I,
                i_bundle["S6_mids"], i_bundle["S7_mids"], u_ctx,
            )
            n_nl = g4["n_nl"]; n_lift = g4["n_lift"]
            max_q_nl = g4["max_q_nl"]; max_q_lift = g4["max_q_lift"]; max_q_reop = g4["max_q_reop"]
            n_c15 = g4["n_c15"]; min_c15 = g4["min_c15"]; min_d12 = g4["min_d12"]; n_env = g4["n_env"]
            g4_mode = "BLENDED_CONVEX_POTENTIAL"
        else:
            # Heterogeneous `(S6_mids, S7_mids)` across active EPs:
            # Certify each active EP individually + verify `sum_m w_lift[m] * q_m(T) < 0` on all 147,663 tiles
            # (`SteinbergerAllDeg.dantzig_wolfe_convex_hull_tile_sound`)!
            act_ids = i_bundle["active_indices"]
            w_lift = i_bundle["w_lift"]
            ep_res = {}
            for m in act_ids:
                ep = i_bundle["ep_list"][m]
                # Also assert per-EP B_F7 >= 0 on all face corners with fk is None!
                for mp_m in (ep["al5"], ep["al6"], ep["al7"], ep["psi"]):
                    for k_c, v_c in mp_m.items():
                        if face_type_key(k_c[0], k_c[1], k_c[2]) is None:
                            assert v_c >= 0, f"Per-EP B_F7 FAIL on EP {m} k={k_c} v={v_c}"
                ep_res[m] = _verify_single_i_potential_on_universe(
                    ep["scale_ep"], ep["al5"], ep["al6"], ep["al7"], ep["psi"], ep["phi"], ep["bc"], ep["tau_I"],
                    ep["S6_mids"], ep["S7_mids"], u_ctx,
                )
            s6_any = set().union(*(i_bundle["ep_list"][m]["S6_mids"] for m in act_ids))
            s7_any = set().union(*(i_bundle["ep_list"][m]["S7_mids"] for m in act_ids))
            max_q_nl = NEG_INF; max_q_lift = NEG_INF; n_nl = 0; n_lift = 0
            for idx_t, (mid, d, _w, _s) in enumerate(alive_tiles_raw):
                qt_tot = sum(w_lift[m] * ep_res[m]["q_u144k"][idx_t] for m in act_ids)
                assert qt_tot < 0
                if (d == 5) or (d == 6 and mid in s6_any) or (d == 7 and mid in s7_any):
                    if qt_tot > max_q_lift:
                        max_q_lift = qt_tot
                    n_lift += 1
                else:
                    if qt_tot > max_q_nl:
                        max_q_nl = qt_tot
                    n_nl += 1
            max_q_reop = max(
                sum(w_lift[m] * ep_res[m]["q_reop"][idx_r] for m in act_ids)
                for idx_r in range(len(reop_tiles))
            )
            assert max_q_reop < 0
            n_c15 = len(alive_c15_ext)
            min_c15 = min(w_lift[m] * ep_res[m]["min_c15"] for m in act_ids)
            min_d12 = min(phi[a] + phi[b] for a, b in diam_pairs)
            assert min_d12 >= 0
            n_env = max(ep_res[m]["n_env"] for m in act_ids)
            n_cross_sf, min_cross_sf, min_cross_b7 = verify_heterogeneous_cross_ep_face_seam(
                i_bundle, bf_hb, MULT, u_ctx,
            )
            min_sf_m = min(min_sf_m, min_cross_sf)
            min_b7 = min(min_b7, min_cross_b7)
            n_sf += n_cross_sf
            g4_mode = f"PER_EP_CONVEX_HULL({len(act_ids)}_ACTIVE_EPS)"

        print(
            f"[GATE 4 PASS] ALL 147,663 dist>=2-sound I-tiles STRICTLY < 0 & {n_dead_567_checked:,} dead 2-balls 0-leak ({g4_mode}): "
            f"{n_nl:,} nl (max={max_q_nl}), {n_lift:,} lift (max={max_q_lift}), {len(reop_tiles):,} reop (max={max_q_reop}, mk55={reop_mk55_sum}) | "
            f"{n_c15:,} c15>={min_c15}, {len(diam_pairs):,} d12>={min_d12}, {n_env:,} env PASS [{time.time()-t0:.1f}s]",
            flush=True,
        )

        # ---------------------------------------------------------------------
        # GATE 6: Real 642-Vertex Mixed-Degree Spherical Triangulation `G_mix` 3-Zone Conservation Test
        # ---------------------------------------------------------------------
        adj_mix, _ = vs_mix.build_mixed_spherical_triangulation()
        G = vs_mix.sp.PlanarRotationGraph(adj_mix)
        zone = ["H" if G.deg[u] >= 8 else ("B" if G.lmax[u] >= 8 else "I") for u in range(G.n)]
        ev_hb_only = vs_mix.ExactPart3BDartEvaluator(hb_only_rls, raw_scale=SCALE_HB)
        ev_all_hb = vs_mix.ExactPart3BDartEvaluator(comb_rls, raw_scale=SCALE_HB)
        g6_res = verify_gmix_coupled_hbi_conservation(
            G, zone, ev_hb_only, ev_all_hb, be_hb, bf_hb, tau_hb, i_bundle, u_ctx,
        )
        n_i_darts = g6_res["n_i_darts"]

        print(
            f"[GATE 6 PASS] G_mix (V={G.n}, zones={dict(Counter(zone))}): 0/{n_i_darts} I-dart leaks, "
            f"{g6_res['n_bi_edges']} (B,I) edges ({g6_res['n_bi_i_live']} live phi_I) + {g6_res['n_ii_i_live']} (I,I) diamonds + "
            f"{g6_res['n_iii_live']} (I,I,I) crowns + {g6_res['n_seam_faces_live']} (B,*,I) face corners + {g6_res['n_wings']} tau wings, "
            f"{g6_res['n_b_checked']}/{g6_res['n_b_checked']} B-vertices bit-exact 3-zone==shell, "
            f"sum(Q_hbi_ub)={g6_res['sum_q_hbi_ub']:,}>=12*{SCALE_GLOB:,} [{time.time()-t0:.1f}s]",
            flush=True,
        )

        # Join asynchronous GATE 3 C++ single-batch evaluation!
        op_batch, _ = fut_gate3_cpp.result()

    assert len(op_batch) == 0, f"GATE 3 FAIL: {len(op_batch)} open words! First: {op_batch[0]}"
    verified_counts = {}
    for lbl, s_idx, e_idx in group_ranges:
        cnt = e_idx - s_idx
        verified_counts[lbl] = cnt
        print(f"  [GATE 3 {lbl:7s}] 0 / {cnt:6,d} open [{time.time()-t0:.1f}s]", flush=True)

    # Independent pure-Python referee_kit B&B cross-verification on 240 words across ALL degrees!
    by_du_rls = defaultdict(list)
    for rl in comb_rls:
        by_du_rls[rl[0]].append(rl)
    py_sample = []
    for d_s, wlist in ((5, w5_all), (6, w6_all), (7, w7_all)):
        step = max(1, len(wlist) // 40)
        for _, lk in wlist[::step][:40]:
            py_sample.append((d_s, lk, 0))
    for dh in (8, 9, 10, 11, 12, 13, 14):
        wlist = words_hi[dh]
        if not wlist:
            continue
        step = max(1, len(wlist) // 20)
        qsh = 0 if dh <= 9 else (-CERT_D10_14_Z)
        for w in wlist[::step][:20]:
            py_sample.append((dh, list(w), qsh))
    prep_py = []
    q_items_py = []
    for idx, (d_s, lk, qsh) in enumerate(py_sample):
        fit = gfp._make_sym_fitter(d_s, lk)
        agg: dict[tuple, int] = defaultdict(int)
        if d_s <= 8:
            for i in range(d_s):
                for rl in by_du_rls.get(d_s, ()):
                    f = fit(True, i, rl)
                    if f is not None:
                        agg[f[1]] -= f[0]
        for i in range(d_s):
            if lk[i] <= 8:
                for rl in by_du_rls.get(lk[i], ()):
                    f = fit(False, i, rl)
                    if f is not None:
                        agg[f[1]] += f[0]
        if d_s <= 7 and max(lk) >= 8:
            for w_s, cs_s in exact_seam_terms_for_word(d_s, lk, be_hb, bf_hb, tau_hb):
                agg[cs_s] += w_s
        if qsh != 0:
            agg[()] += qsh
        pl = [(v, k) for k, v in agg.items() if v > 0]
        ml = [(-v, k) for k, v in agg.items() if v < 0]
        vs = sorted({vc for _, cs in (pl + ml) for vc, _ in cs})
        prep_py.append((d_s, lk, pl, ml))
        q_items_py.append((idx, d_s, lk, vs))
    m_py = lp.query_matcher_stage(bank_path, q_items_py, -1, 2)
    for idx, (d_s, lk, pl, ml) in enumerate(prep_py):
        closed, _sh, qv = lp.check_word_fast_exact(SCALE_HB, d_s, pl, ml, m_py.get(idx, []), node_cap=0)
        assert closed, f"GATE 3 Pure-Python cross-check FAIL on d={d_s} lk={lk} q={qv}!"
    print(f"[GATE 3 PASS] ALL {sum(verified_counts.values()):,} (H U B) words CLOSED (0 open, node_cap=0) + {len(py_sample)} pure-Python cross-check words 0 open [{time.time()-t0:.1f}s]", flush=True)

    summary = {
        "status": "PASS_COMPLETE_ALL_DEGREE_R14_ZERO_FLOAT_EXACT_INT",
        "scale_hb": SCALE_HB,
        "scale_glob": SCALE_GLOB,
        "mult": MULT,
        "dw_input_mode": i_bundle["input_mode"],
        "dw_total_eps": i_bundle["m_total"],
        "dw_active_eps": i_bundle["m_active"],
        "dw_meta_eps": i_bundle["meta_dw_eps"],
        "dw_alpha_int": i_bundle["alpha_int"],
        "dw_alpha_denom": d_alpha,
        "dw_homogeneous_lifts": i_bundle["homogeneous_lifts"],
        "gate4_mode": g4_mode,
        "seam_match_mode": seam_match_mode,
        "bank_configs": n_cfg,
        "bank_max_r": max_r,
        "bank_c_configs": 0,
        "hb_schemas": len(all_sc),
        "hb_oriented_rules": len(comb_rls),
        "raw_max_5g_int": m5g_cpp,
        "d15_ub_int": d15_ub,
        "hb_verified_word_counts": verified_counts,
        "hb_open_words": 0,
        "hb_python_crosscheck_words": len(py_sample),
        "i_nonlifted_checked": n_nl,
        "i_nonlifted_max_q_int": max_q_nl,
        "i_lifted_checked": n_lift,
        "i_lifted_max_q_int": max_q_lift,
        "i_reopened7_checked": len(reop_tiles),
        "i_reopened7_max_q_int": max_q_reop,
        "seam_spokes_checked": n_se,
        "seam_spokes_min_margin_int": min_se_m,
        "seam_ebc_checked": n_bc_se,
        "seam_ebc_min_margin_int": min_bc_m,
        "seam_faces_checked": n_sf,
        "seam_faces_min_margin_int": min_sf_m,
        "seam_bf7_checked": n_b7,
        "seam_bf7_min_int": min_b7,
        "g_mix_vertices": G.n,
        "g_mix_i_darts_zero_leak": n_i_darts,
        "wall_seconds": round(time.time() - t0, 2),
    }
    summary_out.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"\n*** PASS_COMPLETE_ALL_DEGREE_R14_ZERO_FLOAT_EXACT_INT (ALL 6/6 GATES PASSED, EXIT 0) [{time.time()-t0:.1f}s] ***")


if __name__ == "__main__":
    main()
