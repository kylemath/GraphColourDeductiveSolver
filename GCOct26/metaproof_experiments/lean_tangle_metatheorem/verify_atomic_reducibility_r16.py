#!/usr/bin/env python3
"""
Compositional Ring-Arc + Temperley-Lieb Kempe Reducibility Verifier up to r <= 16
& Canonical 91-Atom + 567-Word Gluing AST Exporter for Verified C = 586
=================================================================================
Deliverables 1 & 2 of the Lean 4 Generative Tangle Meta-Theorem Prototype:

1. Reconstructs the MILP-optimal 91-atom prime tangle dictionary of `active_586_drop593.txt`
   (`19` Prime whole configs `P_00..P_18` + `6` Left Caps `L_00..L_05` + `37` (4,4)-strand
   Bimodules `M_00..M_36` + `29` Right Caps `R_00..R_28`, modulo planar mirror involution `tau`).
2. Replaces the `r <= 11` brute-force Catalan enumeration in `compose_ring_arc_ext` with a
   Left-to-Right Sparse Append-Canonical `u64` Partial-Ring State Propagator:
   - Exploits the `q = 4` stabilizer theorem: any partial ring coloring using `>= 3` colors
     already fixes all 4 colors of `S_4` uniquely, requiring ZERO re-canonicalization during
     left-to-right bimodule composition and propagating `O(|Ext(K)|)` sparse states!
   - Applies the purely algebraic Whitney/mirror involution `tau` directly to the `72` canonical
     (`tau = 0`) atom tables (`6 L + 37 M + 29 R`), proving zero extra tables are needed for `tau = 1`.
3. Couples the compositionally synthesized `Ext(K)` set (with ZERO global graph backtracking!)
   to exact Temperley-Lieb non-crossing Kempe closure (`libtl_closure_fast.dylib` + pure-Python
   cross-check on `r <= 11`), verifying ZERO mismatches against `dfast` / `dfast18` (`<= 4` threads)
   across:
   - ALL `211` Composite Pure-D configurations in `C = 586` (`r = 6..14`),
   - ALL `356` Composite C / C_merge configurations in `C = 586` (`309 C` + `47 C_merge`, `r = 8..14`),
   - Compositional 16-Bit Pole-Mask Contractible-Quotient `Ext(K / X)` synthesis across ALL `356`
     Composite C / C_merge configurations (`Ext_atomic(K/X) == Ext_exact(K/X)` bit-for-bit AND
     `Ext_atomic(K/X) & Bad_atomic(K) == empty`, i.e., `leftover == 0` on `356 / 356`!),
   - Scale-Up `r = 15..16` Verification Suite: all `5` `r = 15, 16` composite C-configs in
     `pool_configs.json` (both uncontracted TL closure and 16-bit contracted `Ext(K/X)`) PLUS
     `20` extrapolated `r = 15, 16` `L o M^k o R` composite configurations (including Regime-A
     Pure-D infinite ladders at `r = 15, 16`) generated over the `C = 586` atom dictionary!
4. Quantifies exact certificate compression (72 unoriented prime atom tables vs 567 monolithic
   per-configuration tables) and exports `c586_atomic_ast.json` + `lean_tangle_results.json`.
"""

from collections import Counter, defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
import ctypes
import json
import os
import re
import resource
import subprocess
import sys
import tempfile
import time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

HERE = "/Users/fulkanjou/GCOct26/metaproof_experiments/lean_tangle_metatheorem"
TANGLE_DIR = "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/tangle_induction"
FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
FULLSTACK_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/fullstack_t0"
)
BEAT_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
)
TANGLES_CHIRAL = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/tangles"

POOL_JSON = f"{BEAT_DIR}/data/pool_configs.json"
ACTIVE_586_PATH = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586/active_586_drop593.txt"
DFAST_BIN = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/dfast"
DFAST18_BIN = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/onlogn_sim/work/dfast18"
DYLIB_PATH = os.path.join(HERE, "libtl_closure_fast.dylib")

MAX_WORKERS = 4  # Polite CPU sharing limit (<= 4 threads)

sys.path.insert(0, TANGLE_DIR)
sys.path.insert(1, FAM_CODE)
sys.path.insert(2, FULLSTACK_DIR)
sys.path.insert(3, TANGLES_CHIRAL)

import analyze_tangle_induction as ati  # noqa: E402
from canon import cfg_from_pool, full_code  # noqa: E402
import build_registry as br  # noqa: E402
from tl_tensor_prototype import canonc_u64, run_tl_kempe_closure_from_ext  # noqa: E402


# ============================================================================
# 1. Ctypes Interface to Configuration-Blind Temperley-Lieb Kempe Closure
# ============================================================================


class FastTLClosure:
    def __init__(self, dylib_path):
        self.lib = ctypes.CDLL(dylib_path)
        self.fn = self.lib.tl_kempe_closure_u64
        self.fn.argtypes = [
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.c_size_t,
            ctypes.POINTER(ctypes.c_int64),
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.c_size_t,
        ]
        self.fn.restype = ctypes.c_int

    def run(self, r, ext_u64_set, return_bad_set=False):
        n_ext = len(ext_u64_set)
        ext_arr = (ctypes.c_uint64 * max(1, n_ext))()
        for idx, val in enumerate(ext_u64_set):
            ext_arr[idx] = val
        metrics = (ctypes.c_int64 * 6)()

        if not return_bad_set:
            rc = self.fn(r, ext_arr, n_ext, metrics, None, 0)
            assert rc == 0, f"tl_kempe_closure_u64 failed with code {rc} for r={r}"
            return {
                "classes": int(metrics[0]),
                "ext": int(metrics[1]),
                "reached": int(metrics[2]),
                "bad": int(metrics[3]),
                "depth": int(metrics[4]),
                "D": bool(metrics[5] == 1),
            }

        # Allocate exact upper bound (classes - ext_cnt <= 2,000,000 for r <= 16)
        # First estimate max possible bad classes:
        max_classes = ((3 ** r) + 15) // 24 + 8
        bad_buf = (ctypes.c_uint64 * max_classes)()
        rc = self.fn(r, ext_arr, n_ext, metrics, bad_buf, max_classes)
        assert rc == 0, f"tl_kempe_closure_u64 failed with code {rc} for r={r}"
        bad_cnt = int(metrics[3])
        bad_set = {int(bad_buf[i]) for i in range(bad_cnt)}
        return {
            "classes": int(metrics[0]),
            "ext": int(metrics[1]),
            "reached": int(metrics[2]),
            "bad": bad_cnt,
            "depth": int(metrics[4]),
            "D": bool(metrics[5] == 1),
            "bad_set": bad_set,
        }


# ============================================================================
# 2. Algebraic Mirror Involution tau on Left Caps, Bimodules, and Right Caps
# ============================================================================


def algebraic_tau_left_sol(sol_L):
    arc_tau = {
        tuple(reversed(k_arc)): ati.TRANSPOSE_MASK_12[m12]
        for k_arc, m12 in sol_L["arc_dict"].items()
    }
    v_orb_tau = [sol_L["v_orb"][ati.J_ORB[o]] for o in range(len(ati.OMEGA_ORBITS))]
    (ct1, cb1), amask = sol_L["alt_init"]
    # Wait: alt_init uses b1'=0; re-derive directly from arc_tau for exactness:
    n_ring = sol_L["n_ring"]
    alt_ring = tuple(idx % 2 for idx in range(n_ring))
    alt_phase = ((n_ring - 1) % 2, 0)
    alt_mask = arc_tau.get(alt_ring, 0)
    return {
        "v_orb": v_orb_tau,
        "alt_init": (alt_phase, alt_mask),
        "n_ring": n_ring,
        "arc_dict": arc_tau,
    }


def algebraic_tau_right_sol(sol_R):
    arc_tau = {
        tuple(reversed(k_arc)): ati.TRANSPOSE_MASK_12[m12]
        for k_arc, m12 in sol_R["arc_dict"].items()
    }
    w_orb_tau = [sol_R["w_orb"][ati.J_ORB[o]] for o in range(len(ati.OMEGA_ORBITS))]
    n_ring = sol_R["n_ring"]
    alt_masks = {}
    for ct in (0, 1):
        cb = (ct + n_ring - 1) % 2
        alt_ring = tuple((ct + idx) % 2 for idx in range(n_ring))
        alt_masks[(ct, cb)] = arc_tau.get(alt_ring, 0)
    return {
        "w_orb": w_orb_tau,
        "alt_masks": alt_masks,
        "n_ring": n_ring,
        "arc_dict": arc_tau,
    }


# ============================================================================
# 3. Left-to-Right Sparse Append-Canonical Partial-Ring Propagator (r <= 16+)
# ============================================================================


def prep_sparse_left(sol_L):
    """Store ONLY S_4 first-appearance canonical ring-arc colorings of L."""
    nL = sol_L["n_ring"]
    states = []
    for k_arc, m12 in sol_L["arc_dict"].items():
        if not m12:
            continue
        mp = [-1, -1, -1, -1]
        nx = 0
        is_can = True
        code = 0
        for i, c in enumerate(k_arc):
            if mp[c] < 0:
                if c != nx:
                    is_can = False
                    break
                mp[c] = nx
                nx += 1
            code |= c << (2 * i)
        if is_can:
            states.append((code, nx, k_arc[0], k_arc[-1], m12))
    states.sort()
    return nL, states


def prep_sparse_bimod(op_M):
    """Bucket (4,4)-bimodule local arc extensions by incoming (c_bot, c_top) in {0..3}^2."""
    nt, nb = op_M["n_top"], op_M["n_bot"]
    buckets = defaultdict(list)
    n_canon_arcs = 0
    for (top_t, bot_t), tb in op_M["arc_dict"].items():
        act = 0
        for p1, m2 in enumerate(tb):
            if m2:
                act |= 1 << p1
        if not act:
            continue
        # Count S_4 canonical entries for certificate storage audit
        seq = top_t + bot_t
        mp = [-1, -1, -1, -1]
        nx = 0
        is_can = True
        for c in seq:
            if mp[c] < 0:
                if c != nx:
                    is_can = False
                    break
                mp[c] = nx
                nx += 1
        if is_can:
            n_canon_arcs += 1

        cb, ct = bot_t[-1], top_t[0]
        new_cols = top_t[1:] + bot_t[:-1]
        ext_code = 0
        first_hi = 0
        for i, c in enumerate(new_cols):
            ext_code |= c << (2 * i)
            if first_hi == 0 and c >= 2:
                first_hi = c
        buckets[(cb, ct)].append((ext_code, first_hi, act, tb, bot_t[0], top_t[-1]))
    return nt, nb, dict(buckets), n_canon_arcs


def prep_sparse_right(sol_R):
    """Bucket Right Cap local arc closures by (c_bot, c_top) in {0..3}^2."""
    nR = sol_R["n_ring"]
    buckets = defaultdict(list)
    n_canon_arcs = 0
    for k_arc, m12 in sol_R["arc_dict"].items():
        if not m12:
            continue
        mp = [-1, -1, -1, -1]
        nx = 0
        is_can = True
        for c in k_arc:
            if mp[c] < 0:
                if c != nx:
                    is_can = False
                    break
                mp[c] = nx
                nx += 1
        if is_can:
            n_canon_arcs += 1

        ct, cb = k_arc[0], k_arc[-1]
        mid = k_arc[1:-1]
        ext_code = 0
        first_hi = 0
        for i, c in enumerate(mid):
            ext_code |= c << (2 * i)
            if first_hi == 0 and c >= 2:
                first_hi = c
        buckets[(cb, ct)].append((ext_code, first_hi, m12))
    return nR, dict(buckets), n_canon_arcs


def compose_ring_arc_ext_sparse(prepL, prepMs, prepR):
    """
    Propagate ONLY reachable canonical partial-ring colorings left-to-right across
    L o M_1 o ... o M_k o R. Scales cleanly up to r = 16..18 without materializing
    the full 3 * C_{r-1} / Catalan ring coloring basis!
    Returns (r_tot, ext_u64_set, max_intermediate_states).
    """
    nL, L_states = prepL
    nR, R_buckets, _ = prepR
    r_tot = (nL - 2) + sum((nt + nb - 2) for nt, nb, _, _ in prepMs) + nR

    pos_to_ring = list(range(nL))
    cur_top = nL - 1
    cur_bot = 0
    for nt, nb, _, _ in prepMs:
        for s in range(1, nt):
            pos_to_ring.append((cur_top + s) % r_tot)
        cur_top = (cur_top + nt - 1) % r_tot
        new_bot = (cur_bot - (nb - 1)) % r_tot
        for s in range(nb - 1):
            pos_to_ring.append((new_bot + s) % r_tot)
        cur_bot = new_bot
    for s in range(1, nR - 1):
        pos_to_ring.append((cur_top + s) % r_tot)

    states = L_states
    max_states = len(states)
    cur_len = nL

    for nt, nb, M_buckets, _ in prepMs:
        nxt_states = []
        shift = 2 * cur_len
        add_len = (nt - 1) + (nb - 1)
        for code, nc, cb, ct, m12 in states:
            bkt = M_buckets.get((cb, ct))
            if not bkt:
                continue
            if nc >= 3:
                for ext_code, _, act, tb, ncb, nct in bkt:
                    tmp = m12 & act
                    if not tmp:
                        continue
                    nm = 0
                    while tmp:
                        lsb = tmp & -tmp
                        nm |= tb[lsb.bit_length() - 1]
                        tmp ^= lsb
                    if nm:
                        nxt_states.append((code | (ext_code << shift), 4, ncb, nct, nm))
            else:
                for ext_code, first_hi, act, tb, ncb, nct in bkt:
                    if first_hi == 3:
                        continue
                    tmp = m12 & act
                    if not tmp:
                        continue
                    nm = 0
                    while tmp:
                        lsb = tmp & -tmp
                        nm |= tb[lsb.bit_length() - 1]
                        tmp ^= lsb
                    if nm:
                        n_nc = 3 if first_hi == 2 else 2
                        nxt_states.append((code | (ext_code << shift), n_nc, ncb, nct, nm))
        states = nxt_states
        if len(states) > max_states:
            max_states = len(states)
        cur_len += add_len

    shift = 2 * cur_len
    ring_shifts = [2 * r_idx for r_idx in pos_to_ring]
    ext_u64 = set()
    for code, nc, cb, ct, m12 in states:
        bkt = R_buckets.get((cb, ct))
        if not bkt:
            continue
        for ext_code, first_hi, rm12 in bkt:
            if nc == 2 and first_hi == 3:
                continue
            if m12 & rm12:
                full_app = code | (ext_code << shift)
                cyc = 0
                for app_i, r_sh in enumerate(ring_shifts):
                    cyc |= ((full_app >> (2 * app_i)) & 3) << r_sh
                ext_u64.add(canonc_u64(cyc, r_tot))
    return r_tot, ext_u64, max_states


# ============================================================================
# 4. 16-Bit Pole-Mask Compositional Contractible-Quotient Propagator Ext(K / X)
# ============================================================================
# Allows pole pairs (cu, cv) in {0..3}^2 (bits 0..15: idx = 4*cu + cv) so even
# contractions X touching cut poles or spanning multiple atoms compose left-to-right!


def _solve_marked_atom_16bit(nodes, ring_nodes, pole_in, pole_out, neq_edges, eq_edges):
    """Exact local solver for an atom (L, M_j, or R) carrying local contracted edges X_atom."""
    adj_all = defaultdict(set)
    for u, v in neq_edges | eq_edges:
        adj_all[u].add(v)
        adj_all[v].add(u)
    fixed_prefix = []
    for p in list(pole_in) + list(pole_out):
        if p not in fixed_prefix:
            fixed_prefix.append(p)
    order = ati.greedy_order(adj_all, fixed_prefix, nodes)
    idx_of = {x: i for i, x in enumerate(order)}
    n_tot = len(order)
    cons_prev = [[] for _ in range(n_tot)]
    for u, v in eq_edges:
        iu, iv = idx_of[u], idx_of[v]
        if iu == iv:
            continue
        hi, lo = (iu, iv) if iu > iv else (iv, iu)
        cons_prev[hi].append((lo, True))
    for u, v in neq_edges:
        iu, iv = idx_of[u], idx_of[v]
        if iu == iv:
            # Self-loop on a non-contracted edge => unsatisfiable!
            return {}
        hi, lo = (iu, iv) if iu > iv else (iv, iu)
        cons_prev[hi].append((lo, False))

    ring_pos = [idx_of[rn] for rn in ring_nodes]
    p_in_pos = [idx_of[p] for p in pole_in]
    p_out_pos = [idx_of[p] for p in pole_out]
    col = [0] * n_tot

    if not pole_in:
        # Left Cap: output arc_to_m16
        arc_m16 = defaultdict(int)

        def bt_L(pos):
            if pos == n_tot:
                k_arc = tuple(col[rp] for rp in ring_pos)
                p_bit = 4 * col[p_out_pos[0]] + col[p_out_pos[1]]
                arc_m16[k_arc] |= 1 << p_bit
                return
            for clr in range(4):
                ok = True
                for nb, must_eq in cons_prev[pos]:
                    c_nb = col[nb]
                    if must_eq and c_nb != clr:
                        ok = False
                        break
                    if (not must_eq) and c_nb == clr:
                        ok = False
                        break
                if ok:
                    col[pos] = clr
                    bt_L(pos + 1)

        bt_L(0)
        return dict(arc_m16)

    if not pole_out:
        # Right Cap: output arc_to_m16
        arc_m16 = defaultdict(int)

        def bt_R(pos):
            if pos == n_tot:
                k_arc = tuple(col[rp] for rp in ring_pos)
                p_bit = 4 * col[p_in_pos[0]] + col[p_in_pos[1]]
                arc_m16[k_arc] |= 1 << p_bit
                return
            for clr in range(4):
                ok = True
                for nb, must_eq in cons_prev[pos]:
                    c_nb = col[nb]
                    if must_eq and c_nb != clr:
                        ok = False
                        break
                    if (not must_eq) and c_nb == clr:
                        ok = False
                        break
                if ok:
                    col[pos] = clr
                    bt_R(pos + 1)

        bt_R(0)
        return dict(arc_m16)

    # Bimodule: output arc_to_tb16 (tuple of 16 16-bit masks)
    arc_tb16 = defaultdict(lambda: [0] * 16)

    def bt_M(pos):
        if pos == n_tot:
            k_ring = tuple(col[rp] for rp in ring_pos)
            p1 = 4 * col[p_in_pos[0]] + col[p_in_pos[1]]
            p2 = 4 * col[p_out_pos[0]] + col[p_out_pos[1]]
            arc_tb16[k_ring][p1] |= 1 << p2
            return
        for clr in range(4):
            ok = True
            for nb, must_eq in cons_prev[pos]:
                c_nb = col[nb]
                if must_eq and c_nb != clr:
                    ok = False
                    break
                if (not must_eq) and c_nb == clr:
                    ok = False
                    break
            if ok:
                col[pos] = clr
                bt_M(pos + 1)

    bt_M(0)
    return {kr: tuple(tb) for kr, tb in arc_tb16.items() if any(tb)}


def compose_contracted_ext_16bit(cm, ch, dcuts, cm_eqR_set, cm_eqI_set):
    """
    Decompose (cm, X) across the exact 2-cut spine `ch` into Marked Tangle Atoms
    (L^X, M_1^X, ..., M_k^X, R^X) and propagate 16-bit pole masks left-to-right
    to synthesize Ext_atomic(cm / X) WITHOUT global graph backtracking!
    Also returns `touched_atom_slots` (which positions in [0..k+1] contain >=1 edge of X).
    """
    rlen = cm["ring"]
    touched_slots = set()
    assigned_eqR = set()
    assigned_eqI = set()

    def norm_i(a, b):
        return (a, b) if a < b else (b, a)

    # 1. Marked Left Cap (slot 0)
    d0 = dcuts[ch[0]]
    L_obj = ati.extract_cap_left(cm, d0)
    _, nL, mL, rotL = L_obj
    arcL = [(d0["b"] + s) % rlen for s in range(nL)]
    rmapL = {rv: idx for idx, rv in enumerate(arcL)}
    # Reconstruct exact orderL of interior vertices matching extract_cap_left
    L_int = d0["L_int"]
    irot_ind = {x: [y[1] for y in cm["rot"][x] if y[0] == "I" and y[1] in L_int] for x in L_int}
    orderL = [d0["u"], d0["v"]]
    seen = {d0["u"], d0["v"]}
    q = deque([(d0["u"], d0["v"]), (d0["v"], d0["u"])])
    while q:
        x, frm = q.popleft()
        rx = irot_ind[x]
        k_i = rx.index(frm)
        for w in rx[k_i:] + rx[:k_i]:
            if w not in seen:
                seen.add(w)
                orderL.append(w)
                q.append((w, x))
    imapL = {iv: idx for idx, iv in enumerate(orderL)}

    neq_L, eq_L = set(), set()
    for s in range(nL - 1):
        neq_L.add((("R", s), ("R", s + 1)))
    for u_loc in range(mL):
        u_orig = orderL[u_loc]
        for kind, val in rotL[u_loc]:
            if kind == "I":
                v_orig = orderL[val]
                e_key = norm_i(u_orig, v_orig)
                pair_nodes = (("I", min(u_loc, val)), ("I", max(u_loc, val)))
                if e_key in cm_eqI_set:
                    eq_L.add(pair_nodes)
                    assigned_eqI.add(e_key)
                    touched_slots.add(0)
                else:
                    neq_L.add(pair_nodes)
            else:
                r_orig = arcL[val]
                if (r_orig, u_orig) in cm_eqR_set:
                    eq_L.add((("R", val), ("I", u_loc)))
                    assigned_eqR.add((r_orig, u_orig))
                    touched_slots.add(0)
                else:
                    neq_L.add((("R", val), ("I", u_loc)))
    nodes_L = [("I", 0), ("I", 1)] + [("R", s) for s in range(nL)] + [("I", i) for i in range(2, mL)]
    arc_m16_L = _solve_marked_atom_16bit(
        nodes_L, [("R", s) for s in range(nL)], [], [("I", 0), ("I", 1)], neq_L, eq_L
    )

    # Prepare canonical L states (16-bit mask)
    L_states = []
    for k_arc, m16 in arc_m16_L.items():
        if not m16:
            continue
        mp = [-1, -1, -1, -1]
        nx = 0
        is_can = True
        code = 0
        for i, c in enumerate(k_arc):
            if mp[c] < 0:
                if c != nx:
                    is_can = False
                    break
                mp[c] = nx
                nx += 1
            code |= c << (2 * i)
        if is_can:
            L_states.append((code, nx, k_arc[0], k_arc[-1], m16))

    # 2. Marked Bimodules (slots 1 .. k)
    M_steps = []
    for j in range(len(ch) - 1):
        slot_id = j + 1
        d1, d2 = dcuts[ch[j]], dcuts[ch[j + 1]]
        M_obj = ati.extract_bimodule_exact(cm, d1, d2)
        _, _, nt, nb, mM, (lu1, lv1, lu2, lv2), rotM = M_obj
        top_arc = [(d1["t"] + s) % rlen for s in range(nt)]
        bot_arc = [(d2["b"] + s) % rlen for s in range(nb)]
        M_int = d1["R_int"] & d2["L_int"]
        irot_ind = {x: [y[1] for y in cm["rot"][x] if y[0] == "I" and y[1] in M_int] for x in M_int}
        poles = []
        for p in [d1["u"], d1["v"], d2["u"], d2["v"]]:
            if p not in poles:
                poles.append(p)
        orderM = list(poles)
        seen = set(orderM)
        q = deque([(d1["v"], d1["u"]), (d1["u"], d1["v"])])
        while q:
            x, frm = q.popleft()
            rx = irot_ind[x]
            k_i = rx.index(frm)
            for w in rx[k_i:] + rx[:k_i]:
                if w not in seen:
                    seen.add(w)
                    orderM.append(w)
                    q.append((w, x))

        neq_M, eq_M = set(), set()
        for s in range(nt - 1):
            neq_M.add((("RT", s), ("RT", s + 1)))
        for s in range(nb - 1):
            neq_M.add((("RB", s), ("RB", s + 1)))
        for u_loc in range(mM):
            u_orig = orderM[u_loc]
            for kind, val in rotM[u_loc]:
                if kind == "I":
                    v_orig = orderM[val]
                    e_key = norm_i(u_orig, v_orig)
                    pair_nodes = (("I", min(u_loc, val)), ("I", max(u_loc, val)))
                    if e_key in cm_eqI_set:
                        eq_M.add(pair_nodes)
                        assigned_eqI.add(e_key)
                        touched_slots.add(slot_id)
                    else:
                        neq_M.add(pair_nodes)
                else:
                    r_orig = top_arc[val] if kind == "RT" else bot_arc[val]
                    if (r_orig, u_orig) in cm_eqR_set:
                        eq_M.add(((kind, val), ("I", u_loc)))
                        assigned_eqR.add((r_orig, u_orig))
                        touched_slots.add(slot_id)
                    else:
                        neq_M.add(((kind, val), ("I", u_loc)))

        ring_nodes_M = [("RT", s) for s in range(nt)] + [("RB", s) for s in range(nb)]
        nodes_M = [("I", i) for i in range(mM)] + ring_nodes_M
        arc_tb16 = _solve_marked_atom_16bit(
            nodes_M,
            ring_nodes_M,
            [("I", lu1), ("I", lv1)],
            [("I", lu2), ("I", lv2)],
            neq_M,
            eq_M,
        )
        bkt_M = defaultdict(list)
        for kr, tb16 in arc_tb16.items():
            top_t, bot_t = kr[:nt], kr[nt:]
            act = 0
            for p1, m2 in enumerate(tb16):
                if m2:
                    act |= 1 << p1
            if not act:
                continue
            cb, ct = bot_t[-1], top_t[0]
            new_cols = top_t[1:] + bot_t[:-1]
            ext_code = 0
            first_hi = 0
            for i, c in enumerate(new_cols):
                ext_code |= c << (2 * i)
                if first_hi == 0 and c >= 2:
                    first_hi = c
            bkt_M[(cb, ct)].append((ext_code, first_hi, act, tb16, bot_t[0], top_t[-1]))
        M_steps.append((nt, nb, dict(bkt_M)))

    # 3. Marked Right Cap (slot k + 1)
    slot_R = len(ch)
    dk = dcuts[ch[-1]]
    R_obj = ati.extract_cap_right(cm, dk)
    _, nR, mR, rotR = R_obj
    arcR = [(dk["t"] + s) % rlen for s in range(nR)]
    R_int = dk["R_int"]
    irot_ind = {x: [y[1] for y in cm["rot"][x] if y[0] == "I" and y[1] in R_int] for x in R_int}
    orderR = [dk["u"], dk["v"]]
    seen = {dk["u"], dk["v"]}
    q = deque([(dk["v"], dk["u"]), (dk["u"], dk["v"])])
    while q:
        x, frm = q.popleft()
        rx = irot_ind[x]
        k_i = rx.index(frm)
        for w in rx[k_i:] + rx[:k_i]:
            if w not in seen:
                seen.add(w)
                orderR.append(w)
                q.append((w, x))

    neq_R, eq_R = set(), set()
    for s in range(nR - 1):
        neq_R.add((("R", s), ("R", s + 1)))
    for u_loc in range(mR):
        u_orig = orderR[u_loc]
        for kind, val in rotR[u_loc]:
            if kind == "I":
                v_orig = orderR[val]
                e_key = norm_i(u_orig, v_orig)
                pair_nodes = (("I", min(u_loc, val)), ("I", max(u_loc, val)))
                if e_key in cm_eqI_set:
                    eq_R.add(pair_nodes)
                    assigned_eqI.add(e_key)
                    touched_slots.add(slot_R)
                else:
                    neq_R.add(pair_nodes)
            else:
                r_orig = arcR[val]
                if (r_orig, u_orig) in cm_eqR_set:
                    eq_R.add((("R", val), ("I", u_loc)))
                    assigned_eqR.add((r_orig, u_orig))
                    touched_slots.add(slot_R)
                else:
                    neq_R.add((("R", val), ("I", u_loc)))

    nodes_R = [("I", 0), ("I", 1)] + [("R", s) for s in range(nR)] + [("I", i) for i in range(2, mR)]
    arc_m16_R = _solve_marked_atom_16bit(
        nodes_R, [("R", s) for s in range(nR)], [("I", 0), ("I", 1)], [], neq_R, eq_R
    )
    R_buckets = defaultdict(list)
    for k_arc, m16 in arc_m16_R.items():
        if not m16:
            continue
        ct, cb = k_arc[0], k_arc[-1]
        mid = k_arc[1:-1]
        ext_code = 0
        first_hi = 0
        for i, c in enumerate(mid):
            ext_code |= c << (2 * i)
            if first_hi == 0 and c >= 2:
                first_hi = c
        R_buckets[(cb, ct)].append((ext_code, first_hi, m16))

    assert assigned_eqR == cm_eqR_set, f"Unassigned eqR: {cm_eqR_set - assigned_eqR}"
    assert assigned_eqI == cm_eqI_set, f"Unassigned eqI: {cm_eqI_set - assigned_eqI}"

    # 4. Left-to-right 16-bit sparse propagation
    pos_to_ring = list(range(nL))
    cur_top = nL - 1
    cur_bot = 0
    for nt, nb, _ in M_steps:
        for s in range(1, nt):
            pos_to_ring.append((cur_top + s) % rlen)
        cur_top = (cur_top + nt - 1) % rlen
        new_bot = (cur_bot - (nb - 1)) % rlen
        for s in range(nb - 1):
            pos_to_ring.append((new_bot + s) % rlen)
        cur_bot = new_bot
    for s in range(1, nR - 1):
        pos_to_ring.append((cur_top + s) % rlen)

    states = L_states
    cur_len = nL
    for nt, nb, M_buckets in M_steps:
        nxt_states = []
        shift = 2 * cur_len
        add_len = (nt - 1) + (nb - 1)
        for code, nc, cb, ct, m16 in states:
            bkt = M_buckets.get((cb, ct))
            if not bkt:
                continue
            for ext_code, first_hi, act, tb16, ncb, nct in bkt:
                if nc == 2 and first_hi == 3:
                    continue
                tmp = m16 & act
                if not tmp:
                    continue
                nm = 0
                while tmp:
                    lsb = tmp & -tmp
                    nm |= tb16[lsb.bit_length() - 1]
                    tmp ^= lsb
                if nm:
                    n_nc = 4 if nc >= 3 else (3 if first_hi == 2 else 2)
                    nxt_states.append((code | (ext_code << shift), n_nc, ncb, nct, nm))
        states = nxt_states
        cur_len += add_len

    shift = 2 * cur_len
    ring_shifts = [2 * r_idx for r_idx in pos_to_ring]
    ext_x_glued = set()
    for code, nc, cb, ct, m16 in states:
        bkt = R_buckets.get((cb, ct))
        if not bkt:
            continue
        for ext_code, first_hi, rm16 in bkt:
            if nc == 2 and first_hi == 3:
                continue
            if m16 & rm16:
                full_app = code | (ext_code << shift)
                cyc = 0
                for app_i, r_sh in enumerate(ring_shifts):
                    cyc |= ((full_app >> (2 * app_i)) & 3) << r_sh
                ext_x_glued.add(canonc_u64(cyc, rlen))
    return ext_x_glued, touched_slots


def direct_contracted_ext_glued(cm, b1_offset, cm_eqR_set, cm_eqI_set):
    """Reference ground-truth solver for Ext(cm / X) mapped to glued ring coordinates."""
    rlen, m = cm["ring"], cm["m"]
    adj = defaultdict(set)
    eq_edges = set()
    neq_edges = set()
    for s in range(rlen):
        neq_edges.add((("R", s), ("R", (s + 1) % rlen)))
    for u in range(m):
        for kind, val in cm["rot"][u]:
            if kind == "I":
                a, b = (u, val) if u < val else (val, u)
                if (a, b) in cm_eqI_set:
                    eq_edges.add((("I", a), ("I", b)))
                else:
                    neq_edges.add((("I", a), ("I", b)))
            else:
                if (val, u) in cm_eqR_set:
                    eq_edges.add((("R", val), ("I", u)))
                else:
                    neq_edges.add((("R", val), ("I", u)))
    for u, v in eq_edges | neq_edges:
        adj[u].add(v)
        adj[v].add(u)
    ring_nodes = [("R", (b1_offset + s) % rlen) for s in range(rlen)]
    all_nodes = [("R", 0)] + [rn for rn in ring_nodes if rn != ("R", 0)] + [("I", i) for i in range(m)]
    order = ati.greedy_order(adj, [("R", (b1_offset + 0) % rlen), ("R", (b1_offset + 1) % rlen)], all_nodes)
    idx_of = {x: i for i, x in enumerate(order)}
    n_tot = len(order)
    cons_prev = [[] for _ in range(n_tot)]
    for u, v in eq_edges:
        iu, iv = idx_of[u], idx_of[v]
        if iu != iv:
            cons_prev[max(iu, iv)].append((min(iu, iv), True))
    for u, v in neq_edges:
        iu, iv = idx_of[u], idx_of[v]
        if iu == iv:
            return set()
        cons_prev[max(iu, iv)].append((min(iu, iv), False))

    ring_pos = [idx_of[rn] for rn in ring_nodes]
    col = [0] * n_tot
    col[0], col[1] = 0, 1
    out_set = set()

    def bt(pos):
        if pos == n_tot:
            cyc = 0
            for s, rp in enumerate(ring_pos):
                cyc |= col[rp] << (2 * s)
            out_set.add(canonc_u64(cyc, rlen))
            return
        for clr in range(4):
            ok = True
            for nb, must_eq in cons_prev[pos]:
                c_nb = col[nb]
                if must_eq and c_nb != clr:
                    ok = False
                    break
                if (not must_eq) and c_nb == clr:
                    ok = False
                    break
            if ok:
                col[pos] = clr
                bt(pos + 1)

    bt(2)
    return out_set


# ============================================================================
# 5. Polite External Engine Wrappers (<= 4 Workers)
# ============================================================================


def run_dfast18_polite(kc_lines, workers=MAX_WORKERS):
    """Run compiled C++ `dfast18` across `kc_lines` using at most `workers <= 4` threads."""
    if not kc_lines:
        return {}
    n_w = min(workers, len(kc_lines))
    chunks = [[] for _ in range(n_w)]
    for i, kl in enumerate(kc_lines):
        chunks[i % n_w].append(kl)

    line_re = re.compile(
        r"^(\S+)\s+r=(\d+)\s+m=(\d+)\s+classes=(\d+)\s+ext=(\d+)\s+reached=(\d+)\s+D=(true|false)\s+depth=(\d+)"
    )

    def worker(lines):
        with tempfile.NamedTemporaryFile("w", suffix=".in", dir=HERE, delete=False) as tf:
            for l in lines:
                tf.write(l + "\n")
            fn = tf.name
        try:
            with open(fn, "r") as fin:
                p = subprocess.run([DFAST18_BIN], stdin=fin, capture_output=True, text=True, check=True)
            out = {}
            for ln in p.stdout.splitlines():
                m = line_re.match(ln.strip())
                if m:
                    cls_cnt = int(m.group(4))
                    rch = int(m.group(6))
                    out[m.group(1)] = {
                        "r": int(m.group(2)),
                        "m": int(m.group(3)),
                        "classes": cls_cnt,
                        "ext": int(m.group(5)),
                        "reached": rch,
                        "bad": cls_cnt - rch,
                        "D": m.group(7) == "true",
                        "depth": int(m.group(8)),
                    }
            return out
        finally:
            if os.path.exists(fn):
                os.remove(fn)

    merged = {}
    with ThreadPoolExecutor(max_workers=n_w) as ex:
        for part in ex.map(worker, chunks):
            merged.update(part)
    return merged


# ============================================================================
# 6. Helper Utilities (Stratum & Maximal Non-Crossing Chains)
# ============================================================================


def classify_c_stratum(cfg):
    kind = cfg.get("kind", "?")
    if kind == "D":
        return "Pure_D"
    if kind == "C_merge":
        return "C_merge_folded"
    x_str = cfg.get("X", "-") or "-"
    if "R" in x_str:
        return "C_ring_touch"
    return "C_interior_only"


def enumerate_maximal_noncrossing_chains(dcuts, max_chains=64):
    n_d = len(dcuts)
    if n_d == 0:
        return []
    lt = [[False] * n_d for _ in range(n_d)]
    for a in range(n_d):
        da = dcuts[a]
        for b in range(n_d):
            db = dcuts[b]
            if {da["u"], da["v"]} != {db["u"], db["v"]} and da["L_int"] < db["L_int"] and db["R_int"] < da["R_int"]:
                lt[a][b] = True

    hasse = [[] for _ in range(n_d)]
    has_pred = [False] * n_d
    has_succ = [False] * n_d
    for a in range(n_d):
        for b in range(n_d):
            if lt[a][b]:
                has_succ[a] = True
                has_pred[b] = True
                if not any(lt[a][c] and lt[c][b] for c in range(n_d)):
                    hasse[a].append(b)

    minimal_nodes = [a for a in range(n_d) if not has_pred[a]]
    chains = []

    def dfs(u, path):
        if len(chains) >= max_chains:
            return
        if not has_succ[u]:
            chains.append(list(path))
            return
        for v in hasse[u]:
            path.append(v)
            dfs(v, path)
            path.pop()

    for s in minimal_nodes:
        dfs(s, [s])
        if len(chains) >= max_chains:
            break
    return chains


# ============================================================================
# 7. Main Execution Pipeline
# ============================================================================


def main():
    t_global = time.time()
    os.makedirs(HERE, exist_ok=True)
    print("=== Compositional Tangle Reducibility Verifier (r <= 16) & AST Exporter ===")

    tl_fast = FastTLClosure(DYLIB_PATH)

    raw_pool = json.load(open(POOL_JSON))["configs"]
    by_id = {c["id"]: c for c in raw_pool}
    active_586 = sorted(int(x.strip()) for x in open(ACTIVE_586_PATH) if x.strip())
    assert len(active_586) == 586

    # ------------------------------------------------------------------------
    # Step 1: Decompose C = 586 & Solve Exact MILP for the 91-Atom Dictionary
    # ------------------------------------------------------------------------
    t_s1 = time.time()
    prime_configs = []
    comp_candidates = {}
    tau_partner_L, tau_partner_R, tau_partner_M = {}, {}, {}

    for cid in active_586:
        c = by_id[cid]
        r = cfg_from_pool(c)
        dcuts = ati.get_dir_cuts(c, r)
        if not dcuts:
            prime_configs.append(c)
            continue

        c_mir = ati.mirror_config(c)
        r_mir = cfg_from_pool(c_mir)
        dcuts_mir = ati.get_dir_cuts(c_mir, r_mir)

        cand_list = []
        seen_keys = set()

        for is_mir, cm, dcs in [(False, c, dcuts), (True, c_mir, dcuts_mir)]:
            rlen = cm["ring"]
            cm2 = ati.mirror_config(cm)
            for ch in enumerate_maximal_noncrossing_chains(dcs):
                L_o = ati.extract_cap_left(cm, dcs[ch[0]])
                R_o = ati.extract_cap_right(cm, dcs[ch[-1]])
                L_tau = ati.extract_cap_left(cm2, ati.tau_cut(dcs[ch[0]], rlen))
                R_tau = ati.extract_cap_right(cm2, ati.tau_cut(dcs[ch[-1]], rlen))
                tau_partner_L[L_o] = L_tau
                tau_partner_L[L_tau] = L_o
                tau_partner_R[R_o] = R_tau
                tau_partner_R[R_tau] = R_o

                L_orb = min(L_o, L_tau)
                R_orb = min(R_o, R_tau)

                M_os = []
                M_tau_orbs = []
                for j in range(len(ch) - 1):
                    d1, d2 = dcs[ch[j]], dcs[ch[j + 1]]
                    m_fwd = ati.extract_bimodule_exact(cm, d1, d2)
                    m_tau = ati.extract_bimodule_exact(cm2, ati.tau_cut(d1, rlen), ati.tau_cut(d2, rlen))
                    tau_partner_M[m_fwd] = m_tau
                    tau_partner_M[m_tau] = m_fwd
                    M_os.append(m_fwd)
                    M_tau_orbs.append(min(m_fwd, m_tau))

                ckey = (L_o, tuple(M_os), R_o)
                if ckey in seen_keys:
                    continue
                seen_keys.add(ckey)
                cand_list.append({
                    "is_mir": is_mir,
                    "ch": ch,
                    "dcuts_ref": dcs,
                    "cm_ref": cm,
                    "k": len(M_os),
                    "L_o": L_o,
                    "R_o": R_o,
                    "L_orb": L_orb,
                    "R_orb": R_orb,
                    "M_os": M_os,
                    "M_tau_orbs": tuple(M_tau_orbs),
                })

        cand_list.sort(key=lambda d: (-d["k"], d["L_o"], d["M_os"], d["R_o"]))
        comp_candidates[cid] = cand_list

    # Solve exact MILP matching Experiment 1
    spine_choices = {}
    all_L_set, all_R_set, all_M_set = set(), set(), set()
    for cid, cands in comp_candidates.items():
        dedup = {}
        for d in cands:
            sig = (d["L_orb"], d["R_orb"], frozenset(d["M_tau_orbs"]))
            if sig not in dedup:
                dedup[sig] = d
                all_L_set.add(d["L_orb"])
                all_R_set.add(d["R_orb"])
                all_M_set.update(d["M_tau_orbs"])
        spine_choices[cid] = list(dedup.values())

    L_list, R_list, M_list = sorted(all_L_set), sorted(all_R_set), sorted(all_M_set)
    L_idx = {x: i for i, x in enumerate(L_list)}
    R_idx = {x: i for i, x in enumerate(R_list)}
    M_idx = {x: i for i, x in enumerate(M_list)}

    x_vars = []
    x_off = {}
    for cid in sorted(spine_choices.keys()):
        x_off[cid] = len(x_vars)
        for s_idx in range(len(spine_choices[cid])):
            x_vars.append((cid, s_idx))

    nx, nl, nr, nm = len(x_vars), len(L_list), len(R_list), len(M_list)
    ntot = nx + nl + nr + nm
    c_obj = np.zeros(ntot)
    for idx_x, (cid, s_idx) in enumerate(x_vars):
        c_obj[idx_x] = -1e-4 * spine_choices[cid][s_idx]["k"]
    c_obj[nx:] = 1.0

    rows, cols, vals, lbs, ubs = [], [], [], [], []
    ri = 0
    for cid in sorted(spine_choices.keys()):
        off = x_off[cid]
        s_list = spine_choices[cid]
        for s_idx in range(len(s_list)):
            rows.append(ri); cols.append(off + s_idx); vals.append(1.0)
        lbs.append(1.0); ubs.append(1.0); ri += 1

        l_map, r_map, m_map = defaultdict(list), defaultdict(list), defaultdict(list)
        for s_idx, d in enumerate(s_list):
            l_map[d["L_orb"]].append(s_idx)
            r_map[d["R_orb"]].append(s_idx)
            for m in set(d["M_tau_orbs"]):
                m_map[m].append(s_idx)

        for lo, s_idxs in l_map.items():
            for s_idx in s_idxs:
                rows.append(ri); cols.append(off + s_idx); vals.append(1.0)
            rows.append(ri); cols.append(nx + L_idx[lo]); vals.append(-1.0)
            lbs.append(-np.inf); ubs.append(0.0); ri += 1
        for ro, s_idxs in r_map.items():
            for s_idx in s_idxs:
                rows.append(ri); cols.append(off + s_idx); vals.append(1.0)
            rows.append(ri); cols.append(nx + nl + R_idx[ro]); vals.append(-1.0)
            lbs.append(-np.inf); ubs.append(0.0); ri += 1
        for mo, s_idxs in m_map.items():
            for s_idx in s_idxs:
                rows.append(ri); cols.append(off + s_idx); vals.append(1.0)
            rows.append(ri); cols.append(nx + nl + nr + M_idx[mo]); vals.append(-1.0)
            lbs.append(-np.inf); ubs.append(0.0); ri += 1

    res_milp = milp(
        c=c_obj,
        integrality=np.ones(ntot, dtype=int),
        bounds=Bounds(np.zeros(ntot), np.ones(ntot)),
        constraints=LinearConstraint(csc_matrix((vals, (rows, cols)), shape=(ri, ntot)), lbs, ubs),
    )
    assert res_milp.success
    sol = res_milp.x

    chosen = {}
    opt_L_cnt, opt_R_cnt, opt_M_cnt = Counter(), Counter(), Counter()
    for cid in sorted(spine_choices.keys()):
        off = x_off[cid]
        s_list = spine_choices[cid]
        best_s = max(range(len(s_list)), key=lambda s_idx: sol[off + s_idx])
        d = s_list[best_s]
        chosen[cid] = d
        opt_L_cnt[d["L_orb"]] += 1
        opt_R_cnt[d["R_orb"]] += 1
        for m in d["M_tau_orbs"]:
            opt_M_cnt[m] += 1

    assert len(prime_configs) == 19
    assert len(opt_L_cnt) == 6
    assert len(opt_R_cnt) == 29
    assert len(opt_M_cnt) == 37
    assert len(chosen) == 567
    print(
        f"[Step 1] Reconstructed exact 91-atom dictionary (19 P + 6 L + 37 M + 29 R) "
        f"for 567/586 composites in {time.time() - t_s1:.2f}s."
    )

    # ------------------------------------------------------------------------
    # Step 2: Assign Deterministic Canonical IDs & Solve ONLY the 72 Canonical
    #         (tau = 0) Atom Tables, Deriving tau = 1 Purely Algebraically!
    # ------------------------------------------------------------------------
    t_s2 = time.time()
    P_sorted = sorted(prime_configs, key=lambda c: c["id"])
    L_orbs_sorted = [orb for orb, _ in sorted(opt_L_cnt.items(), key=lambda kv: (-kv[1], kv[0]))]
    M_orbs_sorted = [orb for orb, _ in sorted(opt_M_cnt.items(), key=lambda kv: (-kv[1], kv[0]))]
    R_orbs_sorted = [orb for orb, _ in sorted(opt_R_cnt.items(), key=lambda kv: (-kv[1], kv[0]))]

    P_id_of = {c["id"]: f"P_{i:02d}" for i, c in enumerate(P_sorted)}
    L_id_of = {orb: f"L_{i:02d}" for i, orb in enumerate(L_orbs_sorted)}
    M_id_of = {orb: f"M_{i:02d}" for i, orb in enumerate(M_orbs_sorted)}
    R_id_of = {orb: f"R_{i:02d}" for i, orb in enumerate(R_orbs_sorted)}

    # Solve ONLY the 72 canonical (tau = 0) representatives!
    L_sol_tau0 = {orb: ati.solve_cap_left(orb, keep_arc_dict=True) for orb in L_orbs_sorted}
    R_sol_tau0 = {orb: ati.solve_cap_right(orb, keep_arc_dict=True) for orb in R_orbs_sorted}
    M_sol_tau0 = {}
    for orb in M_orbs_sorted:
        op = ati.solve_bimodule(orb, keep_arc_dict=True)
        k0_86, p_86, nnz_86 = ati.bool_mat_period(op["B_orb"])
        k0_5, p_5, nnz_5 = ati.bool_mat_period(op["B5"])
        rho = ati.spectral_radius(op["T_orb"])
        gamma = rho / (3.0 ** op["dr"]) if op["dr"] >= 0 else 0.0
        op.update({
            "k0_86": k0_86, "p_86": p_86, "nnz_86": nnz_86,
            "k0_5": k0_5, "p_5": p_5, "nnz_5": nnz_5,
            "rho": rho, "gamma": gamma,
        })
        M_sol_tau0[orb] = op

    # Verify algebraic tau conjugation law on EVERY chiral atom in L, M, R!
    tau_verified_L, tau_verified_M, tau_verified_R = 0, 0, 0
    L_prep_by_id_tau = {}
    for orb in L_orbs_sorted:
        aid = L_id_of[orb]
        sol0 = L_sol_tau0[orb]
        L_prep_by_id_tau[(aid, 0)] = prep_sparse_left(sol0)
        sol1_alg = algebraic_tau_left_sol(sol0)
        L_prep_by_id_tau[(aid, 1)] = prep_sparse_left(sol1_alg)
        orb_mir = tau_partner_L[orb]
        sol1_geom = ati.solve_cap_left(orb_mir, keep_arc_dict=True)
        assert sol1_alg["arc_dict"] == sol1_geom["arc_dict"], f"Tau mismatch on {aid}"
        tau_verified_L += 1

    M_prep_by_id_tau = {}
    M_op_by_id_tau = {}
    for orb in M_orbs_sorted:
        aid = M_id_of[orb]
        op0 = M_sol_tau0[orb]
        M_op_by_id_tau[(aid, 0)] = op0
        M_prep_by_id_tau[(aid, 0)] = prep_sparse_bimod(op0)
        op1_alg = ati.algebraic_tau_bimodule_op(op0)
        M_op_by_id_tau[(aid, 1)] = op1_alg
        M_prep_by_id_tau[(aid, 1)] = prep_sparse_bimod(op1_alg)
        orb_mir = tau_partner_M[orb]
        op1_geom = ati.solve_bimodule(orb_mir, keep_arc_dict=True)
        assert op1_alg["arc_dict"] == op1_geom["arc_dict"], f"Tau mismatch on {aid}"
        tau_verified_M += 1

    R_prep_by_id_tau = {}
    for orb in R_orbs_sorted:
        aid = R_id_of[orb]
        sol0 = R_sol_tau0[orb]
        R_prep_by_id_tau[(aid, 0)] = prep_sparse_right(sol0)
        sol1_alg = algebraic_tau_right_sol(sol0)
        R_prep_by_id_tau[(aid, 1)] = prep_sparse_right(sol1_alg)
        orb_mir = tau_partner_R[orb]
        sol1_geom = ati.solve_cap_right(orb_mir, keep_arc_dict=True)
        assert sol1_alg["arc_dict"] == sol1_geom["arc_dict"], f"Tau mismatch on {aid}"
        tau_verified_R += 1

    print(
        f"[Step 2] Solved 72 canonical (tau=0) prime atom tables & verified exact algebraic "
        f"tau-conjugation on ({tau_verified_L} L, {tau_verified_M} M, {tau_verified_R} R) in {time.time() - t_s2:.2f}s!"
    )

    # ------------------------------------------------------------------------
    # Step 3: Verify Compositional Left-to-Right Ext(K) + Temperley-Lieb Kempe
    #         Closure across ALL 567 Composite Configs in C = 586 (r = 6..14)
    # ------------------------------------------------------------------------
    t_s3 = time.time()
    kc_lines_567 = []
    ast_words_567 = {}
    for cid, d in sorted(chosen.items()):
        c = by_id[cid]
        l_id = L_id_of[d["L_orb"]]
        l_tau = 0 if d["L_o"] == d["L_orb"] else 1
        m_ast = []
        for mo, mt in zip(d["M_os"], d["M_tau_orbs"]):
            m_id = M_id_of[mt]
            m_tau = 0 if mo == mt else 1
            m_ast.append(("M", m_id, m_tau))
        r_id = R_id_of[d["R_orb"]]
        r_tau = 0 if d["R_o"] == d["R_orb"] else 1

        word = [("L", l_id, l_tau)] + m_ast + [("R", r_id, r_tau)]
        ast_words_567[cid] = word
        kcl = ati.glue_chain(d["L_o"], d["M_os"], d["R_o"], name=f"c_{cid}")
        kc_lines_567.append(kcl)

    print(f"[Step 3a] Running ground-truth dfast18 across all 567 C=586 composites (workers={MAX_WORKERS})...")
    t_df = time.time()
    df_res_567 = run_dfast18_polite(kc_lines_567, workers=MAX_WORKERS)
    dt_dfast_567 = time.time() - t_df
    print(f"          dfast18 finished 567 configs in {dt_dfast_567:.2f}s.")

    print("[Step 3b] Running compositional left-to-right Ext(K) + TL Kempe closure across all 567 composites...")
    t_comp = time.time()
    pured_tested, pured_mismatches = 0, 0
    c_tested, c_tl_mismatches = 0, 0
    py_tl_crosscheck_r11 = 0
    py_tl_crosscheck_mismatches = 0
    bad_sets_by_cid = {}
    ext_counts_567 = {}
    max_states_by_r = defaultdict(int)
    time_compose_tot = 0.0
    time_tl_tot = 0.0
    per_ring_stats = defaultdict(lambda: {"count": 0, "pured": 0, "c_configs": 0, "mismatches": 0, "max_ext": 0, "max_states": 0})

    for cid in sorted(chosen.items()):
        cid_val, d = cid
        c = by_id[cid_val]
        word = ast_words_567[cid_val]
        _, l_id, l_tau = word[0]
        _, r_id, r_tau = word[-1]
        prepL = L_prep_by_id_tau[(l_id, l_tau)]
        prepMs = [M_prep_by_id_tau[(m_id, m_tau)] for _, m_id, m_tau in word[1:-1]]
        prepR = R_prep_by_id_tau[(r_id, r_tau)]

        tc0 = time.time()
        r_tot, ext_u64, max_st = compose_ring_arc_ext_sparse(prepL, prepMs, prepR)
        time_compose_tot += time.time() - tc0

        need_bad = c["kind"] != "D"
        tt0 = time.time()
        tl_out = tl_fast.run(r_tot, ext_u64, return_bad_set=need_bad)
        time_tl_tot += time.time() - tt0

        # Cross-check Ctypes dylib vs pure-Python TL implementation on ALL r <= 11 configs
        if r_tot <= 11:
            py_out = run_tl_kempe_closure_from_ext(r_tot, ext_u64)
            py_tl_crosscheck_r11 += 1
            if (
                py_out["classes"] != tl_out["classes"]
                or py_out["ext"] != tl_out["ext"]
                or py_out["reached"] != tl_out["reached"]
                or py_out["bad"] != tl_out["bad"]
                or py_out["depth"] != tl_out["depth"]
                or py_out["D"] != tl_out["D"]
            ):
                py_tl_crosscheck_mismatches += 1

        ref = df_res_567[f"c_{cid_val}"]
        mismatch = (
            tl_out["classes"] != ref["classes"]
            or tl_out["ext"] != ref["ext"]
            or tl_out["reached"] != ref["reached"]
            or tl_out["bad"] != ref["bad"]
            or tl_out["depth"] != ref["depth"]
            or tl_out["D"] != ref["D"]
        )

        ext_counts_567[cid_val] = tl_out["ext"]
        max_states_by_r[r_tot] = max(max_states_by_r[r_tot], max_st)
        prs = per_ring_stats[r_tot]
        prs["count"] += 1
        prs["max_ext"] = max(prs["max_ext"], tl_out["ext"])
        prs["max_states"] = max(prs["max_states"], max_st)
        if mismatch:
            prs["mismatches"] += 1

        if c["kind"] == "D":
            pured_tested += 1
            prs["pured"] += 1
            assert tl_out["D"] is True, f"Expected D=True on Pure_D config {cid_val}"
            if mismatch:
                pured_mismatches += 1
        else:
            c_tested += 1
            prs["c_configs"] += 1
            bad_sets_by_cid[cid_val] = tl_out["bad_set"]
            if mismatch:
                c_tl_mismatches += 1

    dt_comp_567 = time.time() - t_comp
    print(
        f"    --> Composite Pure-D verified: {pured_tested} / 211, mismatches = {pured_mismatches}\n"
        f"    --> Composite C/C_merge TL closure verified: {c_tested} / 356, mismatches = {c_tl_mismatches}\n"
        f"    --> Pure-Python vs Ctypes TL cross-check (r <= 11): {py_tl_crosscheck_r11} / 114, mismatches = {py_tl_crosscheck_mismatches}\n"
        f"    --> Total 567 atomic compose time = {time_compose_tot:.2f}s, TL closure time = {time_tl_tot:.2f}s (wall = {dt_comp_567:.2f}s)!"
    )
    assert pured_tested == 211 and pured_mismatches == 0
    assert c_tested == 356 and c_tl_mismatches == 0
    assert py_tl_crosscheck_r11 == 114 and py_tl_crosscheck_mismatches == 0

    # ------------------------------------------------------------------------
    # Step 4: Compositional 16-Bit Pole-Mask Contractible-Quotient C-Reducibility
    #         across ALL 356 Composite C / C_merge Configurations in C = 586
    # ------------------------------------------------------------------------
    print("[Step 4] Verifying 16-bit compositional Ext(K / X) & C-reducibility across ALL 356 composite C/C_merge configs...")
    t_s4 = time.time()
    c_quotient_tested = 0
    c_ext_x_mismatches = 0
    c_leftover_nonzero = 0
    x_atom_span_hist = Counter()
    c_stratum_counts = Counter()

    for cid_val, d in sorted(chosen.items()):
        c = by_id[cid_val]
        if c["kind"] == "D":
            continue
        c_quotient_tested += 1
        c_stratum_counts[classify_c_stratum(c)] += 1
        rlen = c["ring"]
        is_mir = d["is_mir"]
        cm = d["cm_ref"]
        ch = d["ch"]
        dcuts = d["dcuts_ref"]
        b1_off = dcuts[ch[0]]["b"]

        cm_eqR_set = {
            (((-rt) % rlen if is_mir else rt), ia)
            for rt, ia in c.get("eqR", [])
        }
        cm_eqI_set = {
            (ia, ib) if ia < ib else (ib, ia)
            for ia, ib in c.get("eqI", [])
        }

        ext_x_atomic, touched_slots = compose_contracted_ext_16bit(
            cm, ch, dcuts, cm_eqR_set, cm_eqI_set
        )
        ext_x_direct = direct_contracted_ext_glued(cm, b1_off, cm_eqR_set, cm_eqI_set)

        if ext_x_atomic != ext_x_direct:
            c_ext_x_mismatches += 1
        leftover = len(ext_x_atomic & bad_sets_by_cid[cid_val])
        if leftover != 0:
            c_leftover_nonzero += 1
        x_atom_span_hist[len(touched_slots)] += 1

    dt_s4 = time.time() - t_s4
    print(
        f"    --> Verified 356 / 356 composite C/C_merge configs in {dt_s4:.2f}s:\n"
        f"        * Compositional Ext_atomic(K/X) == Ext_direct(K/X) mismatches = {c_ext_x_mismatches} / {c_quotient_tested}\n"
        f"        * Contractible-quotient C-reducibility (leftover == 0) failures = {c_leftover_nonzero} / {c_quotient_tested}\n"
        f"        * X-locality (# of chain atoms touched by X): {dict(sorted(x_atom_span_hist.items()))}"
    )
    assert c_quotient_tested == 356 and c_ext_x_mismatches == 0 and c_leftover_nonzero == 0

    # ------------------------------------------------------------------------
    # Step 5: Explicit r = 15..16 Scale-Up Verification Suite
    #   (a) All 5 r = 15, 16 composite C-configs in pool_configs.json (uncontracted + X)
    #   (b) Extrapolated r = 15, 16 L o M^k o R Pure-D & C words over C = 586 atoms!
    # ------------------------------------------------------------------------
    print("[Step 5] Running explicit r = 15..16 Compositional Scale-Up Verification Suite...")
    t_s5 = time.time()
    r15_16_pool_ids = sorted(c["id"] for c in raw_pool if c["ring"] >= 15)
    assert len(r15_16_pool_ids) == 5

    r15_16_pool_records = []
    r15_16_kc_lines = []
    r15_16_decomps = {}

    for cid_val in r15_16_pool_ids:
        c = by_id[cid_val]
        r_cfg = cfg_from_pool(c)
        dcuts = ati.get_dir_cuts(c, r_cfg)
        chs = enumerate_maximal_noncrossing_chains(dcuts)
        ch = max(chs, key=len)
        Lo = ati.extract_cap_left(c, dcuts[ch[0]])
        Ro = ati.extract_cap_right(c, dcuts[ch[-1]])
        Mos = [ati.extract_bimodule_exact(c, dcuts[ch[j]], dcuts[ch[j + 1]]) for j in range(len(ch) - 1)]
        kcl = ati.glue_chain(Lo, Mos, Ro, name=f"pool_r16_{cid_val}")
        r15_16_kc_lines.append(kcl)
        r15_16_decomps[cid_val] = (c, ch, dcuts, Lo, Mos, Ro)

    # Also build r = 15, 16 L o M^k o R words purely over our C = 586 72-atom dictionary!
    # Select distinct (L_id, M_id, R_id) triples seen in C = 586 with dr >= 1 (prioritizing dr == dm zero-curvature Pure-D ladders!)
    seen_triples = []
    seen_tset = set()
    for cid_val, word in sorted(ast_words_567.items()):
        c = by_id[cid_val]
        if len(word) < 3:
            continue
        l_spec = (word[0][1], word[0][2])
        m_spec = (word[1][1], word[1][2])
        r_spec = (word[-1][1], word[-1][2])
        op_m = M_op_by_id_tau[m_spec]
        if op_m["dr"] <= 0:
            continue
        tkey = (l_spec, m_spec, r_spec)
        if tkey not in seen_tset:
            seen_tset.add(tkey)
            # Prioritize (Pure_D seed, zero curvature dr == dm)
            prio = (0 if c["kind"] == "D" else 1, abs(op_m["dr"] - op_m["dm"]), cid_val)
            seen_triples.append((prio, tkey))
    seen_triples.sort()

    extrap_words_r15_16 = []
    for _, (l_spec, m_spec, r_spec) in seen_triples:
        if len(extrap_words_r15_16) >= 20:
            break
        l_orb = L_orbs_sorted[int(l_spec[0].split("_")[1])]
        L_obj = l_orb if l_spec[1] == 0 else tau_partner_L[l_orb]
        m_orb = M_orbs_sorted[int(m_spec[0].split("_")[1])]
        M_obj = m_orb if m_spec[1] == 0 else tau_partner_M[m_orb]
        r_orb = R_orbs_sorted[int(r_spec[0].split("_")[1])]
        R_obj = r_orb if r_spec[1] == 0 else tau_partner_R[r_orb]

        dr = M_op_by_id_tau[m_spec]["dr"]
        r0 = (L_obj[1] - 2) + R_obj[1]
        for k_rep in range(1, 16):
            rk = r0 + k_rep * dr
            if rk in (15, 16):
                w_name = f"extrap_{l_spec[0]}t{l_spec[1]}_{m_spec[0]}t{m_spec[1]}x{k_rep}_{r_spec[0]}t{r_spec[1]}_r{rk}"
                kcl = ati.glue_chain(L_obj, [M_obj] * k_rep, R_obj, name=w_name)
                extrap_words_r15_16.append((w_name, rk, k_rep, l_spec, m_spec, r_spec, kcl))
                r15_16_kc_lines.append(kcl)
                if len(extrap_words_r15_16) >= 20:
                    break

    df_r15_16 = run_dfast18_polite(r15_16_kc_lines, workers=MAX_WORKERS)

    r15_16_mismatches = 0
    r15_16_c_leftover_failures = 0
    for cid_val in r15_16_pool_ids:
        c, ch, dcuts, Lo, Mos, Ro = r15_16_decomps[cid_val]
        pL = prep_sparse_left(ati.solve_cap_left(Lo, keep_arc_dict=True))
        pMs = [prep_sparse_bimod(ati.solve_bimodule(m, keep_arc_dict=True)) for m in Mos]
        pR = prep_sparse_right(ati.solve_cap_right(Ro, keep_arc_dict=True))

        tc0 = time.time()
        rtot, ext_u64, max_st = compose_ring_arc_ext_sparse(pL, pMs, pR)
        dt_c = time.time() - tc0
        tt0 = time.time()
        tl_out = tl_fast.run(rtot, ext_u64, return_bad_set=True)
        dt_tl = time.time() - tt0

        ref = df_r15_16[f"pool_r16_{cid_val}"]
        mm = (
            tl_out["classes"] != ref["classes"]
            or tl_out["ext"] != ref["ext"]
            or tl_out["reached"] != ref["reached"]
            or tl_out["bad"] != ref["bad"]
            or tl_out["depth"] != ref["depth"]
            or tl_out["D"] != ref["D"]
        )
        if mm:
            r15_16_mismatches += 1

        eqR_set = {(rt, ia) for rt, ia in c.get("eqR", [])}
        eqI_set = {(ia, ib) if ia < ib else (ib, ia) for ia, ib in c.get("eqI", [])}
        ext_x_at, touched = compose_contracted_ext_16bit(c, ch, dcuts, eqR_set, eqI_set)
        leftover = len(ext_x_at & tl_out["bad_set"])
        if leftover != 0:
            r15_16_c_leftover_failures += 1

        r15_16_pool_records.append({
            "id": cid_val,
            "name": c["name"],
            "r": rtot,
            "m": c["m"],
            "k_cuts": len(Mos) + 1,
            "classes": tl_out["classes"],
            "ext": tl_out["ext"],
            "reached": tl_out["reached"],
            "bad": tl_out["bad"],
            "depth": tl_out["depth"],
            "D": tl_out["D"],
            "ext_x_count": len(ext_x_at),
            "c_leftover": leftover,
            "x_touched_atoms": len(touched),
            "max_intermediate_states": max_st,
            "compose_ms": round(dt_c * 1000.0, 2),
            "tl_closure_ms": round(dt_tl * 1000.0, 2),
            "dfast18_exact_match": not mm,
        })

    extrap_records = []
    extrap_pured_true = 0
    for w_name, rk, k_rep, l_spec, m_spec, r_spec, _ in extrap_words_r15_16:
        pL = L_prep_by_id_tau[l_spec]
        pMs = [M_prep_by_id_tau[m_spec]] * k_rep
        pR = R_prep_by_id_tau[r_spec]

        tc0 = time.time()
        rtot, ext_u64, max_st = compose_ring_arc_ext_sparse(pL, pMs, pR)
        dt_c = time.time() - tc0
        tt0 = time.time()
        tl_out = tl_fast.run(rtot, ext_u64, return_bad_set=False)
        dt_tl = time.time() - tt0

        ref = df_r15_16[w_name]
        mm = (
            tl_out["classes"] != ref["classes"]
            or tl_out["ext"] != ref["ext"]
            or tl_out["reached"] != ref["reached"]
            or tl_out["bad"] != ref["bad"]
            or tl_out["depth"] != ref["depth"]
            or tl_out["D"] != ref["D"]
        )
        if mm:
            r15_16_mismatches += 1
        if tl_out["D"]:
            extrap_pured_true += 1

        extrap_records.append({
            "name": w_name,
            "r": rtot,
            "k_repeats": k_rep,
            "word_schema": f"{l_spec[0]}(tau={l_spec[1]}) . {m_spec[0]}(tau={m_spec[1]})^{k_rep} . {r_spec[0]}(tau={r_spec[1]})",
            "classes": tl_out["classes"],
            "ext": tl_out["ext"],
            "reached": tl_out["reached"],
            "bad": tl_out["bad"],
            "depth": tl_out["depth"],
            "D": tl_out["D"],
            "max_intermediate_states": max_st,
            "compose_ms": round(dt_c * 1000.0, 2),
            "tl_closure_ms": round(dt_tl * 1000.0, 2),
            "dfast18_exact_match": not mm,
        })

    dt_s5 = time.time() - t_s5
    print(
        f"    --> Verified {len(r15_16_pool_records)} pool r=15..16 C-configs (leftover==0 on all 5!) + "
        f"{len(extrap_records)} extrapolated r=15..16 words ({extrap_pured_true} Pure-D true at r=15..16!): "
        f"total mismatches = {r15_16_mismatches} in {dt_s5:.2f}s!"
    )
    assert r15_16_mismatches == 0 and r15_16_c_leftover_failures == 0

    # ------------------------------------------------------------------------
    # Step 6: Quantify Exact Certificate Compression & Export c586_atomic_ast.json
    # ------------------------------------------------------------------------
    # Count exact entries in the 72 canonical (tau = 0) atom tables vs monolithic Ext(K) across 567 composites
    atom_L_canon_entries = sum(len(L_prep_by_id_tau[(L_id_of[o], 0)][1]) for o in L_orbs_sorted)
    atom_L_labeled_entries = sum(
        sum(1 for m in L_sol_tau0[o]["arc_dict"].values() if m) for o in L_orbs_sorted
    )
    atom_M_canon_entries = sum(M_prep_by_id_tau[(M_id_of[o], 0)][3] for o in M_orbs_sorted)
    atom_M_labeled_entries = sum(len(M_sol_tau0[o]["arc_dict"]) for o in M_orbs_sorted)
    atom_M_pole_transitions = sum(
        sum(bin(m2).count("1") for tb in M_sol_tau0[o]["arc_dict"].values() for m2 in tb)
        for o in M_orbs_sorted
    )
    atom_M_86orb_nnz = sum(M_sol_tau0[o]["nnz_86"] for o in M_orbs_sorted)

    atom_R_canon_entries = sum(R_prep_by_id_tau[(R_id_of[o], 0)][2] for o in R_orbs_sorted)
    atom_R_labeled_entries = sum(
        sum(1 for m in R_sol_tau0[o]["arc_dict"].values() if m) for o in R_orbs_sorted
    )

    tot_72_canon_entries = atom_L_canon_entries + atom_M_canon_entries + atom_R_canon_entries
    tot_72_labeled_entries = atom_L_labeled_entries + atom_M_labeled_entries + atom_R_labeled_entries

    monolithic_567_ext_entries = sum(ext_counts_567.values())
    monolithic_567_classes_entries = sum(df_res_567[f"c_{cid}"]["classes"] for cid in chosen)
    monolithic_567_labeled_ext = sum(
        ati.predict_ext_via_transfer(
            L_sol_tau0[d["L_orb"]] if d["L_o"] == d["L_orb"] else algebraic_tau_left_sol(L_sol_tau0[d["L_orb"]]),
            [
                M_op_by_id_tau[(M_id_of[mt], 0 if mo == mt else 1)]
                for mo, mt in zip(d["M_os"], d["M_tau_orbs"])
            ],
            R_sol_tau0[d["R_orb"]] if d["R_o"] == d["R_orb"] else algebraic_tau_right_sol(R_sol_tau0[d["R_orb"]]),
        )[1]
        for d in chosen.values()
    )
    total_word_tokens_567 = sum(len(w) for w in ast_words_567.values())

    # Assemble c586_atomic_ast.json
    primes_ast = []
    for c in P_sorted:
        pid = P_id_of[c["id"]]
        primes_ast.append({
            "atom_id": pid,
            "pool_id": c["id"],
            "name": c["name"],
            "kind": c["kind"],
            "stratum": classify_c_stratum(c),
            "ring": c["ring"],
            "m": c["m"],
            "deg": c["deg"],
            "X": c.get("X", "-"),
            "rot": c["rot"],
        })

    left_caps_ast = []
    for orb in L_orbs_sorted:
        aid = L_id_of[orb]
        sol0 = L_sol_tau0[orb]
        _, nL, mL, rotL = orb
        is_achiral = (orb == tau_partner_L[orb])
        left_caps_ast.append({
            "atom_id": aid,
            "usage_in_c586": opt_L_cnt[orb],
            "is_achiral": is_achiral,
            "n_ring_arc": nL,
            "m_local": mL,
            "boundary_strands_out": {
                "t": ["R", nL - 1],
                "u": ["I", 0],
                "v": ["I", 1],
                "b": ["R", 0],
            },
            "canonical_arc_entries": len(L_prep_by_id_tau[(aid, 0)][1]),
            "labeled_arc_entries": sum(1 for m in sol0["arc_dict"].values() if m),
            "nonzero_86orb_support": sum(1 for v in sol0["v_orb"] if v > 0),
            "local_rot": [[list(x) for x in rt] for rt in rotL],
        })

    bimodules_ast = []
    for orb in M_orbs_sorted:
        aid = M_id_of[orb]
        op0 = M_sol_tau0[orb]
        _, btype, nt, nb, mM, (lu1, lv1, lu2, lv2), rotM = orb
        is_achiral = (orb == tau_partner_M[orb])
        bimodules_ast.append({
            "atom_id": aid,
            "usage_in_c586": opt_M_cnt[orb],
            "btype": btype,
            "is_achiral": is_achiral,
            "n_top": nt,
            "n_bot": nb,
            "m_local": mM,
            "delta_r": op0["dr"],
            "delta_m": op0["dm"],
            "delta_beta_curvature": op0["dr"] - op0["dm"],
            "boundary_strands_in": {
                "t1": ["RT", 0],
                "u1": ["I", lu1],
                "v1": ["I", lv1],
                "b1": ["RB", nb - 1],
            },
            "boundary_strands_out": {
                "t2": ["RT", nt - 1],
                "u2": ["I", lu2],
                "v2": ["I", lv2],
                "b2": ["RB", 0],
            },
            "s4_86orb_automaton": {
                "nnz_86x86": op0["nnz_86"],
                "density_pct": round(100.0 * op0["nnz_86"] / (86.0 * 86.0), 3),
                "burn_in_k0": op0["k0_86"],
                "period_p": op0["p_86"],
                "s4_5orb_burn_in_k0": op0["k0_5"],
                "s4_5orb_period_p": op0["p_5"],
                "spectral_radius_rho": round(op0["rho"], 6),
                "extension_density_gamma": round(op0["gamma"], 6),
            },
            "canonical_arc_entries": M_prep_by_id_tau[(aid, 0)][3],
            "labeled_arc_entries": len(op0["arc_dict"]),
            "local_rot": [[list(x) for x in rt] for rt in rotM],
        })

    right_caps_ast = []
    for orb in R_orbs_sorted:
        aid = R_id_of[orb]
        sol0 = R_sol_tau0[orb]
        _, nR, mR, rotR = orb
        is_achiral = (orb == tau_partner_R[orb])
        right_caps_ast.append({
            "atom_id": aid,
            "usage_in_c586": opt_R_cnt[orb],
            "is_achiral": is_achiral,
            "n_ring_arc": nR,
            "m_local": mR,
            "boundary_strands_in": {
                "t": ["R", 0],
                "u": ["I", 0],
                "v": ["I", 1],
                "b": ["R", nR - 1],
            },
            "canonical_arc_entries": R_prep_by_id_tau[(aid, 0)][2],
            "labeled_arc_entries": sum(1 for m in sol0["arc_dict"].values() if m),
            "nonzero_86orb_support": sum(1 for w in sol0["w_orb"] if w > 0),
            "local_rot": [[list(x) for x in rt] for rt in rotR],
        })

    composite_words_ast = []
    for cid_val in sorted(chosen.keys()):
        c = by_id[cid_val]
        d = chosen[cid_val]
        word = ast_words_567[cid_val]
        ref = df_res_567[f"c_{cid_val}"]
        b1_off = d["dcuts_ref"][d["ch"][0]]["b"]
        composite_words_ast.append({
            "pool_id": cid_val,
            "name": c["name"],
            "kind": c["kind"],
            "stratum": classify_c_stratum(c),
            "ring": c["ring"],
            "m": c["m"],
            "k_bimodules": d["k"],
            "global_mirror_flag": 1 if d["is_mir"] else 0,
            "glued_ring0_in_cm": b1_off,
            "X": c.get("X", "-"),
            "ext": ref["ext"],
            "reached": ref["reached"],
            "bad": ref["bad"],
            "depth": ref["depth"],
            "D_reducible": ref["D"],
            "ast_word": [[kind_tag, atom_id, tau_flag] for kind_tag, atom_id, tau_flag in word],
        })

    ast_bundle = {
        "schema_version": "1.0",
        "title": "Canonical 91-Atom Prime Tangle Dictionary & 567-Word Gluing AST for Verified C = 586",
        "summary": {
            "total_c586_configs": 586,
            "prime_whole_configs": len(primes_ast),
            "composite_configs": len(composite_words_ast),
            "left_cap_atoms_tau": len(left_caps_ast),
            "bimodule_atoms_tau": len(bimodules_ast),
            "right_cap_atoms_tau": len(right_caps_ast),
            "total_prime_atoms_tau": len(primes_ast) + len(left_caps_ast) + len(bimodules_ast) + len(right_caps_ast),
            "unoriented_tangle_tables_stored": len(left_caps_ast) + len(bimodules_ast) + len(right_caps_ast),
            "achiral_atoms": {
                "L": sum(1 for x in left_caps_ast if x["is_achiral"]),
                "M": sum(1 for x in bimodules_ast if x["is_achiral"]),
                "R": sum(1 for x in right_caps_ast if x["is_achiral"]),
            },
        },
        "prime_configs": primes_ast,
        "left_caps": left_caps_ast,
        "bimodules": bimodules_ast,
        "right_caps": right_caps_ast,
        "composite_gluing_words": composite_words_ast,
    }

    ast_path = os.path.join(HERE, "c586_atomic_ast.json")
    with open(ast_path, "w") as f:
        json.dump(ast_bundle, f, indent=2)
    ast_bytes = os.path.getsize(ast_path)

    ru = resource.getrusage(resource.RUSAGE_SELF)
    # macOS ru_maxrss is in bytes
    peak_rss_mb = round(ru.ru_maxrss / (1024.0 * 1024.0), 2)
    total_wall_sec = round(time.time() - t_global, 2)

    results_summary = {
        "dictionary_counts": ast_bundle["summary"],
        "algebraic_tau_conjugation_verified": {
            "L_atoms": f"{tau_verified_L}/{len(left_caps_ast)}",
            "M_atoms": f"{tau_verified_M}/{len(bimodules_ast)}",
            "R_atoms": f"{tau_verified_R}/{len(right_caps_ast)}",
            "extra_oriented_tables_needed": 0,
        },
        "c586_compositional_verification": {
            "total_composites_tested": 567,
            "ring_range": [6, 14],
            "composite_pured_tested": pured_tested,
            "composite_pured_dfast_mismatches": pured_mismatches,
            "composite_c_tested": c_tested,
            "composite_c_tl_closure_mismatches": c_tl_mismatches,
            "pure_python_vs_ctypes_r_le_11_checked": py_tl_crosscheck_r11,
            "pure_python_vs_ctypes_mismatches": py_tl_crosscheck_mismatches,
            "per_ring_breakdown": {
                str(r_k): v for r_k, v in sorted(per_ring_stats.items())
            },
        },
        "c586_compositional_c_reducibility_16bit": {
            "composite_c_configs_tested": c_quotient_tested,
            "stratum_breakdown": dict(c_stratum_counts),
            "atomic_ext_K_mod_X_exact_matches": f"{c_quotient_tested - c_ext_x_mismatches}/{c_quotient_tested}",
            "atomic_ext_K_mod_X_mismatches": c_ext_x_mismatches,
            "c_reducible_leftover_zero": f"{c_quotient_tested - c_leftover_nonzero}/{c_quotient_tested}",
            "c_reducible_failures": c_leftover_nonzero,
            "x_locality_atoms_touched_histogram": {
                str(k): v for k, v in sorted(x_atom_span_hist.items())
            },
            "strictly_single_atom_X_count": x_atom_span_hist[1],
            "strictly_single_atom_X_pct": round(100.0 * x_atom_span_hist[1] / c_quotient_tested, 2),
        },
        "r15_r16_scaleup_suite": {
            "pool_r15_r16_configs_tested": len(r15_16_pool_records),
            "extrapolated_r15_r16_words_tested": len(extrap_records),
            "extrapolated_r15_r16_pured_true_count": extrap_pured_true,
            "total_r15_r16_tested": len(r15_16_pool_records) + len(extrap_records),
            "dfast18_mismatches": r15_16_mismatches,
            "pool_r15_r16_c_leftover_failures": r15_16_c_leftover_failures,
            "pool_r15_r16_records": r15_16_pool_records,
            "extrapolated_r15_r16_records": extrap_records,
        },
        "certificate_compression": {
            "prime_72_tangle_atoms": {
                "L_canonical_arc_entries": atom_L_canon_entries,
                "M_canonical_arc_entries": atom_M_canon_entries,
                "R_canonical_arc_entries": atom_R_canon_entries,
                "total_72_canonical_arc_entries": tot_72_canon_entries,
                "total_72_labeled_arc_entries": tot_72_labeled_entries,
                "M_nonzero_pole_transitions": atom_M_pole_transitions,
                "M_86orb_total_nnz": atom_M_86orb_nnz,
                "gluing_ast_567_word_tokens": total_word_tokens_567,
            },
            "monolithic_567_composites": {
                "total_canonical_ext_entries": monolithic_567_ext_entries,
                "total_canonical_ring_classes_evaluated": monolithic_567_classes_entries,
                "total_labeled_ext_entries": monolithic_567_labeled_ext,
            },
            "compression_ratios": {
                "canonical_ext_vs_72_atom_entries": round(
                    monolithic_567_ext_entries / max(1, tot_72_canon_entries), 2
                ),
                "canonical_ring_classes_vs_72_atom_entries": round(
                    monolithic_567_classes_entries / max(1, tot_72_canon_entries), 2
                ),
                "labeled_ext_vs_72_labeled_entries": round(
                    monolithic_567_labeled_ext / max(1, tot_72_labeled_entries), 2
                ),
                "config_count_586_vs_91_atoms": round(586.0 / 91.0, 2),
            },
            "c586_atomic_ast_json_bytes": ast_bytes,
        },
        "performance": {
            "max_workers_used": MAX_WORKERS,
            "c586_atomic_compose_sec": round(time_compose_tot, 3),
            "c586_tl_closure_sec": round(time_tl_tot, 3),
            "c586_dfast18_ref_sec": round(dt_dfast_567, 3),
            "c586_16bit_c_quotient_sec": round(dt_s4, 3),
            "r15_r16_suite_sec": round(dt_s5, 3),
            "total_wall_sec": total_wall_sec,
            "peak_rss_mb": peak_rss_mb,
        },
    }

    res_path = os.path.join(HERE, "lean_tangle_results.json")
    with open(res_path, "w") as f:
        json.dump(results_summary, f, indent=2)

    print("\n=== SUMMARY OF CERTIFICATE COMPRESSION & PERFORMANCE ===")
    print(f"  72 Prime Tangle Atom Canonical Entries : {tot_72_canon_entries:,}")
    print(f"  567 Monolithic Canonical |Ext(K)| Sum  : {monolithic_567_ext_entries:,} ({results_summary['certificate_compression']['compression_ratios']['canonical_ext_vs_72_atom_entries']}x larger)")
    print(f"  567 Monolithic Ring Classes Sum        : {monolithic_567_classes_entries:,} ({results_summary['certificate_compression']['compression_ratios']['canonical_ring_classes_vs_72_atom_entries']}x larger)")
    print(f"  Exported {ast_path} ({ast_bytes:,} bytes)")
    print(f"  Exported {res_path}")
    print(f"  Peak RSS = {peak_rss_mb} MB | Total Wall Time = {total_wall_sec}s")


if __name__ == "__main__":
    main()
