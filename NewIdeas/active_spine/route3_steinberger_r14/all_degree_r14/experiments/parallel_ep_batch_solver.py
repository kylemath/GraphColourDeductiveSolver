#!/usr/bin/env python3
"""
Parallel Multi-Process `I`-Side Extreme-Point Batch Solver & Zero-Float Exact-Z Certifier
(`experiments/parallel_ep_01.npz` .. `experiments/parallel_ep_08.npz`).

Breaks the serial single-direction Dantzig-Wolfe `I`-pricing bottleneck in two parallel 4-worker waves:
  - Wave 1 (4 parallel Full-Bellman-Ford All-54,741-`al`-Free workers, `threads=3` each):
      Assembles the 1.17M x 243k `I`-LP ONCE in parent memory, computes the exact live Master `(H U B)`
      Farkas dual support & partitions bottleneck `B`-shells into disjoint structural clusters, then
      forks 4 parallel HiGHS IPM workers exploring tightened/asymmetric `beta_F` profiles AND distinct
      `(g_E, g_tau)` cluster directions with ALL 54,741 `al5/6/7` variables 100% FREE (`0` template lock!).
  - Wave 2 (4 parallel Expanded-10-Template `beta_F`-Free DW workers, `threads=3` each):
      Injects the 4 brand-new Wave-1 free-`al` extreme points into the convex-`al` template basis
      (`L = 6 + 4 = 10` templates), re-solves the exact Master `(H U B)` pure dual LP to measure the
      exact barrier drop `z_pure`, and prices 4 disjoint cluster directions in parallel with ALL 12
      `beta_F`, ALL 342 `beta_E`, and ALL 3 `tau` 100% FREE!
  - Every generated `experiments/parallel_ep_01..08.npz` has its `(beta_E, beta_F)` tightened to exact
    support and is independently certified in 100% zero-float pure-Python `int` arithmetic across 4
    parallel workers via `parallel_ep_verify_exact_int.py`.

STRICT ISOLATION: writes ONLY to `experiments/parallel_ep_*`; NEVER touches `joint_HBI_ep*_dw.npz`,
`clamped_I_coupled_exact_int.npz`, or `step2u_*`.
"""
from __future__ import annotations

from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
import json
import math
import multiprocessing as mp_lib
from pathlib import Path
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csc_matrix, hstack, vstack

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP)):
    if p not in sys.path:
        sys.path.insert(0, p)

import eval_r14_bank_on_frontier as ev
import generate_from_first_principles as gfp
import solve_signed_b2_r14_lp as lp
import test_HB_rsst8_bridge as br
from phase11_strict_closure_lp import E_BC, REV_E_BC
from solve_clamped_I_fixed_t_seam import phi_rsst8
from solve_joint_HBI_420_seam_lp import edge5_key_from_s10, face_type_key
from run_dantzig_wolfe_hbi import build_I_only_lp
from solve_I_fast_dw_pricing import exact_seam_gradient_for_shell
from solve_I_free_al_cycle_cuts import build_all_3879_lifted_dags, exact_max_cycle_with_path
from step2s_dw_sparse_cg_close_HB import EP_PATHS, SEAM_LP_CUSHION
from step2t_spoke_env_close_global_HB import build_cell_coupled_3g_envelope
from hb_airtight_basis import build_airtight_hb_basis_bb_hat567, exact_seam_terms_for_word
from parallel_ep_verify_exact_int import assert_parallel_ep_path, verify_ep_batch_parallel

SCALE_FIN = 720_720
CERT_D10_14 = -0.050
CAP_5G = 0.5993

# Spawn-initialized read-only structures for clean fresh-process parallel HiGHS workers
_SHARED_FULLBF: dict | None = None
_SHARED_FAST: dict | None = None


def _init_w1_spawn_worker(cache_pkl_str: str) -> None:
    global _SHARED_FULLBF
    import pickle
    with open(cache_pkl_str, "rb") as f:
        _SHARED_FULLBF = pickle.load(f)


def _init_w2_spawn_worker(cache_pkl_str: str) -> None:
    global _SHARED_FAST
    import pickle
    with open(cache_pkl_str, "rb") as f:
        _SHARED_FAST = pickle.load(f)


def safe_read_json_shells(src_path: Path) -> list[dict]:
    for attempt in range(5):
        try:
            return json.loads(src_path.read_text(encoding="utf-8"))
        except Exception:
            if attempt == 4:
                raise
            time.sleep(0.4)
    return []


def tighten_ep_arrays(
    al5: np.ndarray,
    al6: np.ndarray,
    al7: np.ndarray,
    psi: np.ndarray,
    phi: np.ndarray,
    bc: np.ndarray,
    tau: np.ndarray,
    meta: dict,
    eks: list,
    fks: list,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Computes exact tight float `(beta_E, beta_F, tau)` directly from `(al5, al6, al7, psi, phi, bc)`."""
    al5_c = al5.copy()
    al6_c = al6.copy()
    psi_c = psi.copy()
    for arr, ks in ((al5_c, meta["a5_keys"]), (al6_c, meta["a6_keys"]), (psi_c, meta["p_keys"])):
        for i, k in enumerate(ks.tolist()):
            if k[0] in (5, 6) and (k[1] == 7 or k[2] == 7) and arr[i] < 0.0:
                arr[i] = 0.0

    be_t: dict = {ek: None for ek in eks}
    for sk_r, pv in zip(meta["s_keys"].tolist(), phi.tolist()):
        sk = tuple(int(x) for x in sk_r)
        if sk[1] == 5 and max(sk[4], sk[5]) <= 6:
            continue
        ek = edge5_key_from_s10(sk)
        r8 = phi_rsst8(sk)
        req = r8 - float(pv)
        if be_t[ek] is None or req > be_t[ek]:
            be_t[ek] = req
        for s_o in (sk, (sk[0], sk[1], sk[3], sk[2], sk[5], sk[4], sk[7], sk[6], sk[9], sk[8])):
            e10 = (
                s_o[0], s_o[1], s_o[2], s_o[3], s_o[4], s_o[5], s_o[6], s_o[7],
                s_o[8] if s_o[2] == 5 else 0, s_o[9] if s_o[3] == 5 else 0,
            )
            if e10 in E_BC:
                for bci in (0, 1):
                    be_t[ek] = max(be_t[ek], r8 - (float(pv) + float(bc[bci])))
                break
            if e10 in REV_E_BC:
                for bci in (2, 3):
                    be_t[ek] = max(be_t[ek], r8 - (float(pv) + float(bc[bci])))
                break

    be_v = np.array([be_t[ek] if be_t[ek] is not None else 0.0 for ek in eks], dtype=np.float64)
    bf_t = {fk: 0.0 for fk in fks}
    for kk, arr in (("a5_keys", al5_c), ("a6_keys", al6_c), ("a7_keys", al7), ("p_keys", psi_c)):
        for kr, vv in zip(meta[kk].tolist(), arr.tolist()):
            fk = face_type_key(int(kr[0]), int(kr[1]), int(kr[2]))
            if fk is not None and -float(vv) > bf_t[fk]:
                bf_t[fk] = -float(vv)
    bf_v = np.array([bf_t[fk] for fk in fks], dtype=np.float64)
    tau_v = np.maximum(0.0, tau.astype(np.float64))
    return be_v, bf_v, tau_v


def load_all_eps_with_parallel(include_parallel: bool = True) -> tuple[dict, list, list, list[dict]]:
    paths = list(EP_PATHS) + [p for p in sorted(EXP.glob("joint_HBI_ep*_dw.npz")) if p not in EP_PATHS]
    if include_parallel:
        p_eps = sorted(
            p for p in EXP.glob("parallel_ep_0?.npz")
            if not p.name.endswith("_exact_int.npz")
        )
        paths += [p for p in p_eps if p not in paths]
    ref = np.load(paths[0])
    eks = [(int(r[0]), int(r[1]), (int(r[2]), int(r[3])), (int(r[4]), int(r[5]))) for r in ref["edge5_keys"].tolist()]
    fks = [(int(r[0]), int(r[1]), int(r[2])) for r in ref["face12_keys"].tolist()]
    meta_ref = {k: ref[k] for k in ("a5_keys", "a6_keys", "a7_keys", "p_keys", "s_keys")}
    ep_data = []
    for p in paths:
        z = np.load(p)
        be_v, bf_v, tau_v = tighten_ep_arrays(
            z["al5"].astype(np.float64),
            z["al6"].astype(np.float64),
            z["al7"].astype(np.float64),
            z["psi"].astype(np.float64),
            z["phi"].astype(np.float64),
            z["bc"].astype(np.float64),
            z["tau"].astype(np.float64),
            meta_ref,
            eks,
            fks,
        )
        be_lp = {eks[i]: int(math.ceil((float(be_v[i]) + SEAM_LP_CUSHION) * SCALE_FIN)) for i in range(len(eks))}
        bf_lp = {fks[i]: max(0, 2 * int(math.ceil((float(bf_v[i]) + SEAM_LP_CUSHION) * SCALE_FIN / 2.0))) for i in range(len(fks))}
        tau_lp = [max(0, int(math.ceil((float(v) + SEAM_LP_CUSHION) * SCALE_FIN))) for v in tau_v.tolist()]
        ep_data.append({
            "name": p.name,
            "path": p,
            "be": be_v,
            "bf": bf_v,
            "tau": tau_v,
            "be_lp": be_lp,
            "bf_lp": bf_lp,
            "tau_lp": tau_lp,
        })
    return ref, eks, fks, ep_data


class PureMasterDualAnalyzer:
    """Fast reusable Master `(H U B)` pure minimax LP solver (`z_pure`) for exact DW pricing & cluster extraction."""

    def __init__(self, shells: list[dict], eks: list, fks: list):
        t0 = time.time()
        self.shells = shells
        self.eks = eks
        self.fks = fks
        self.edge5_id = {k: i for i, k in enumerate(eks)}
        self.face12_id = {k: i for i, k in enumerate(fks)}
        self.hb_basis, self.hb_w0, _, _ = build_airtight_hb_basis_bb_hat567()
        self.K = len(self.hb_basis)
        unit_rules = lp.expand_basis_unit_rules(self.hb_basis)
        unit_by_nu_tgt = defaultdict(list)
        for k_idx, rls in enumerate(unit_rules):
            nu = rls[0][0]
            sp2_lo = min(rl[2][2][0][0] for rl in rls)
            sp2_hi = max(rl[2][2][0][1] for rl in rls)
            for td in range(max(5, sp2_lo), min(9, sp2_hi) + 1):
                unit_by_nu_tgt[(nu, td)].append((k_idx, rls))
        rsst8_rls_10 = ev.expand_signed_schemas(br.build_phi_rsst8_schemas())
        rsst8_plain = defaultdict(list)
        for rl in rsst8_rls_10:
            rsst8_plain[rl[0]].append(rl)
        self.env9 = build_cell_coupled_3g_envelope(9, self.hb_basis, unit_rules, rsst8_plain)

        word_cache: dict = {}

        def get_wm(d: int, lk_t: tuple[int, ...]):
            c = word_cache.get((d, lk_t))
            if c is not None:
                return c
            lk = list(lk_t)
            fit = gfp._make_sym_fitter(d, lk)
            r8 = []
            if d <= 7:
                for i in range(d):
                    for rl in rsst8_plain.get(d, ()):
                        f = fit(True, i, rl)
                        if f is not None:
                            r8.append((-f[0] / 10.0, f[1]))
            for i in range(d):
                if lk[i] <= 7:
                    for rl in rsst8_plain.get(lk[i], ()):
                        f = fit(False, i, rl)
                        if f is not None:
                            r8.append((+f[0] / 10.0, f[1]))
            bb = []
            if d <= 8:
                for i in range(d):
                    for col, rls in unit_by_nu_tgt.get((d, min(9, lk[i])), ()):
                        for rl in rls:
                            rs = fit(True, i, rl)
                            if rs is not None:
                                bb.append((col, -1.0, rs[1]))
            td_u = min(9, d)
            for i in range(d):
                if lk[i] <= 8:
                    for col, rls in unit_by_nu_tgt.get((lk[i], td_u), ()):
                        for rl in rls:
                            rs = fit(False, i, rl)
                            if rs is not None:
                                bb.append((col, +1.0, rs[1]))
            word_cache[(d, lk_t)] = (r8, bb)
            return r8, bb

        self.ns = len(shells)
        ri, cj, vl, rb = [], [], [], []
        for idx, w in enumerate(shells):
            d = int(w["d"])
            lk = [int(x) for x in w["link"]]
            lk_t = tuple(lk)
            sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
            r8, bb = get_wm(d, lk_t)
            tot = float(6 - d) + sum(val for val, cnds in r8 if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds))
            rd: dict[int, float] = {}
            for col, sgn, cnds in bb:
                if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds):
                    rd[col] = rd.get(col, 0.0) + sgn
            for col, v in rd.items():
                if v != 0.0:
                    ri.append(idx)
                    cj.append(col)
                    vl.append(v)
            rb.append((CERT_D10_14 if d >= 10 else 0.0) - tot)
        self.A_sh_w = csc_matrix((vl, (ri, cj)), shape=(self.ns, self.K))
        self.b_sh = np.array(rb, dtype=np.float64)
        self.ep_seam_col_cache: dict[str, np.ndarray] = {}
        print(f"[MasterDualAnalyzer] Vectorized {self.ns:,} shells x K={self.K:,} in {time.time()-t0:.1f}s", flush=True)

    def _ep_seam_col(self, ep: dict) -> np.ndarray:
        cached = self.ep_seam_col_cache.get(ep["name"])
        if cached is not None:
            return cached
        col = np.zeros(self.ns, dtype=np.float64)
        w_cache: dict = {}
        for idx, w in enumerate(self.shells):
            d = int(w["d"])
            if d > 7:
                continue
            lk = [int(x) for x in w["link"]]
            if max(lk) <= 7:
                continue
            key = (d, tuple(lk))
            terms = w_cache.get(key)
            if terms is None:
                terms = exact_seam_terms_for_word(d, lk, ep["be_lp"], ep["bf_lp"], ep["tau_lp"])
                w_cache[key] = terms
            sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
            s_i = sum(ws for ws, cs in terms if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs))
            col[idx] = s_i / SCALE_FIN
        self.ep_seam_col_cache[ep["name"]] = col
        return col

    def solve_pure_dual(self, ep_data: list[dict]) -> dict:
        t0 = time.time()
        M = len(ep_data)
        K = self.K
        ns = self.ns
        ek9, tg9, _, rows9 = self.env9
        off_al = K
        off_z = K + M
        off_u9 = off_z + 1
        off_m9 = off_u9 + len(ek9)
        nvars = off_m9 + len(tg9)

        sm_mat = np.column_stack([self._ep_seam_col(ep) for ep in ep_data])
        A_sh = hstack([
            self.A_sh_w,
            csc_matrix(sm_mat),
            csc_matrix(np.full((ns, 1), -1.0)),
            csc_matrix((ns, len(ek9) + len(tg9))),
        ], format="csc")

        ri, cj, vl, rb = [], [], [], []
        rs = 0
        for i, k in enumerate(ek9):
            ri.extend([rs, rs]); cj.extend([k, off_u9 + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
        for tid, r8_c, rd in rows9:
            for (kind, iv), val in rd.items():
                ri.append(rs); cj.append(iv if kind == "w" else (off_u9 + iv)); vl.append(val)
            ri.extend([rs, rs]); cj.extend([off_m9 + tid, off_z]); vl.extend([-1.0, -1.0])
            rb.append(-r8_c); rs += 1
        A_env = csc_matrix((vl, (ri, cj)), shape=(rs, nvars))

        A_ub = vstack([A_sh, A_env], format="csc")
        b_ub = np.concatenate([self.b_sh, np.array(rb, dtype=np.float64)])
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))
        b_eq = np.array([1.0], dtype=np.float64)
        bnds = (
            [(float(self.hb_w0[k]) - 3.0, float(self.hb_w0[k]) + 3.0) for k in range(K)]
            + [(0.0, 1.0)] * M
            + [(0.0, None)]
            + [(0.0, None)] * len(ek9)
            + [(None, CAP_5G)] * len(tg9)
        )
        c = np.zeros(nvars, dtype=np.float64)
        c[off_z] = 1.0
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ipm")
        assert res.success, f"Pure Master LP failed: {res.message}"

        z_pure = float(res.x[off_z])
        w_pure = res.x[:K].copy()
        a_pure = np.maximum(0.0, res.x[off_al:off_al + M])
        a_pure /= max(1e-12, a_pure.sum())
        y_sh = -res.ineqlin.marginals[:ns]
        supp_idx = np.flatnonzero(y_sh > 1e-7)

        # Compute exact primal slack on every B-shell so even when z_pure == 0 we identify the tightest B-clusters!
        with np.errstate(all="ignore"):
            sh_lhs = (self.A_sh_w @ w_pure) + sm_mat.dot(a_pure) - self.b_sh
        assert np.all(np.isfinite(sh_lhs)), "Non-finite shell LHS!"
        b_mask = np.array([int(w["d"]) <= 7 and max(w["link"]) >= 8 for w in self.shells], dtype=bool)
        tight_b_idx = np.flatnonzero(b_mask & (sh_lhs >= np.max(sh_lhs[b_mask]) - 0.004))

        def grad_from_weights(idxs: np.ndarray, weights: np.ndarray):
            gE = np.zeros(len(self.eks), dtype=np.float64)
            gF = np.zeros(len(self.fks), dtype=np.float64)
            gT = np.zeros(3, dtype=np.float64)
            wsum = float(np.sum(weights))
            if wsum <= 1e-12:
                return gE, gF, gT
            for idx, wi in zip(idxs.tolist(), (weights / wsum).tolist()):
                w = self.shells[int(idx)]
                d = int(w["d"])
                if d > 7:
                    continue
                lk = [int(x) for x in w["link"]]
                sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
                ge, gf, gt = exact_seam_gradient_for_shell(d, lk, sh_i, self.edge5_id, self.face12_id)
                for ei, v in ge.items():
                    gE[ei] += wi * v
                for fi, v in gf.items():
                    gF[fi] += wi * v
                for ti in range(3):
                    gT[ti] += wi * gt[ti]
            return gE, gF, gT

        if len(supp_idx) > 0 and float(np.sum(y_sh[supp_idx])) > 1e-9:
            base_idx = supp_idx
            base_w = y_sh[supp_idx]
        else:
            base_idx = tight_b_idx
            base_w = np.exp((sh_lhs[tight_b_idx] - np.max(sh_lhs[tight_b_idx])) * 1000.0)

        gE_glob, gF_glob, gT_glob = grad_from_weights(base_idx, base_w)

        # Partition bottleneck B-shells (union of dual support & tight B-shells) into 3 disjoint structural clusters!
        pool_map: dict[int, float] = {}
        for idx, wi in zip(base_idx.tolist(), (base_w / max(1e-12, float(np.sum(base_w)))).tolist()):
            if int(self.shells[int(idx)]["d"]) <= 7:
                pool_map[int(idx)] = pool_map.get(int(idx), 0.0) + float(wi)
        for idx in tight_b_idx.tolist():
            pool_map[int(idx)] = pool_map.get(int(idx), 0.0) + 0.15 / max(1, len(tight_b_idx))

        c_buckets: list[list[tuple[int, float]]] = [[], [], []]
        for idx, wi in pool_map.items():
            w = self.shells[idx]
            d = int(w["d"])
            lk = [int(x) for x in w["link"]]
            has_55 = any(lk[i] == 5 and lk[(i + 1) % d] == 5 for i in range(d))
            if d == 5 and has_55:
                c_buckets[0].append((idx, wi))
            elif d == 5 or (d == 6 and has_55):
                c_buckets[1].append((idx, wi))
            else:
                c_buckets[2].append((idx, wi))

        cluster_grads = []
        for b_idx, b_items in enumerate(c_buckets):
            if b_items:
                idxs_b = np.array([x[0] for x in b_items], dtype=np.int32)
                ws_b = np.array([x[1] for x in b_items], dtype=np.float64)
                ge_b, gf_b, gt_b = grad_from_weights(idxs_b, ws_b)
                # Blend 80% pure cluster + 20% global to keep non-cluster edges controlled
                cluster_grads.append((
                    0.85 * ge_b + 0.15 * gE_glob,
                    0.85 * gf_b + 0.15 * gF_glob,
                    0.85 * gt_b + 0.15 * gT_glob,
                    len(b_items),
                ))
            else:
                cluster_grads.append((gE_glob.copy(), gF_glob.copy(), gT_glob.copy(), 0))

        act_eps = [(m, ep_data[m]["name"], round(float(a_pure[m]), 4)) for m in range(M) if a_pure[m] > 1e-4]
        print(
            f"[MasterDualAnalyzer] M={M} EPs -> z_pure={z_pure:+.7f} ({time.time()-t0:.1f}s) | "
            f"supp={len(supp_idx)}, tight_B={len(tight_b_idx)} | active={act_eps}",
            flush=True,
        )
        return {
            "z_pure": z_pure,
            "alpha": a_pure,
            "active_eps": act_eps,
            "n_supp": int(len(supp_idx)),
            "g_glob": (gE_glob, gF_glob, gT_glob),
            "clusters": cluster_grads,
        }


def _run_fullbf_worker(spec: dict) -> dict:
    """Worker process: solves the exact 1.17M x 243k Full-Bellman-Ford All-54,741-al-Free LP for one cluster/BF spec."""
    assert _SHARED_FULLBF is not None
    t0 = time.time()
    out_name = spec["out_name"]
    out_npz = EXP / out_name
    assert_parallel_ep_path(out_npz)

    A_full = _SHARED_FULLBF["A_full"]
    b_full = _SHARED_FULLBF["b_full"]
    bnds_base = _SHARED_FULLBF["bnds_base"]
    meta = _SHARED_FULLBF["meta"]
    eks = _SHARED_FULLBF["eks"]
    fks = _SHARED_FULLBF["fks"]
    edge5_arr = _SHARED_FULLBF["edge5_arr"]
    face12_arr = _SHARED_FULLBF["face12_arr"]
    ep_cur_summary = _SHARED_FULLBF["ep_cur_summary"]

    n_be = len(eks)
    n_bf = len(fks)
    nvars_I = meta["nvars"]
    off_be, off_bf, off_tau = meta["off_be"], meta["off_bf"], meta["off_tau"]
    off_bmax = nvars_I
    off_bpos = nvars_I + 1
    nvars = nvars_I + 1 + n_be

    g_E = np.array(spec["g_E"], dtype=np.float64)
    g_F = np.array(spec["g_F"], dtype=np.float64)
    g_tau = np.array(spec["g_tau"], dtype=np.float64)
    tau_bonus = np.array(spec["tau_bonus"], dtype=np.float64)
    w_bmax = float(spec["w_bmax"])
    w_bpos = float(spec["w_bpos"])

    c = np.zeros(nvars, dtype=np.float64)
    c[off_be:off_be + n_be] = 25.0 * g_E + 0.004
    c[off_tau:off_tau + 3] = 25.0 * g_tau + tau_bonus
    c[off_bmax] = w_bmax
    c[off_bpos:off_bpos + n_be] = w_bpos

    res = None
    used_bf_label = ""
    for bf_label, bf_vec in spec["bf_candidates"]:
        bnds_w = list(bnds_base)
        for k in range(n_bf):
            v = float(bf_vec[k])
            bnds_w[off_bf + k] = (v, v)
        ts = time.time()
        print(f"  [Wave1 {out_name}] Starting Full-BF IPM ({bf_label}, bf_sum={sum(bf_vec):.4f}, threads=3)...", flush=True)
        res_try = linprog(
            c, A_ub=A_full, b_ub=b_full, bounds=bnds_w,
            method="highs-ipm", options={"disp": True, "threads": 3},
        )
        print(
            f"  [Wave1 {out_name}] HiGHS ({bf_label}) finished in {time.time()-ts:.1f}s: "
            f"status={res_try.status} ({res_try.message})",
            flush=True,
        )
        if res_try.success:
            res = res_try
            used_bf_label = bf_label
            break
    assert res is not None and res.success, f"[{out_name}] All bf_candidates failed!"

    x = res.x
    off_a5, off_a6, off_a7 = meta["off_a5"], meta["off_a6"], meta["off_a7"]
    off_p, off_s, off_bc = meta["off_p"], meta["off_s"], meta["off_bc"]
    na5, na6, na7 = len(meta["a5_keys"]), len(meta["a6_keys"]), len(meta["a7_keys"])
    npsi, ns = len(meta["p_keys"]), len(meta["s_keys"])

    al5_out = x[off_a5:off_a5 + na5].astype(np.float64).copy()
    al6_out = x[off_a6:off_a6 + na6].astype(np.float64).copy()
    al7_out = x[off_a7:off_a7 + na7].astype(np.float64).copy()
    psi_out = x[off_p:off_p + npsi].astype(np.float64).copy()
    phi_out = x[off_s:off_s + ns].astype(np.float64).copy()
    bc_out = x[off_bc:off_bc + 4].astype(np.float64).copy()
    tau_out = np.maximum(0.0, x[off_tau:off_tau + 3].astype(np.float64).copy())

    for arr, ks in ((al5_out, meta["a5_keys"]), (al6_out, meta["a6_keys"]), (psi_out, meta["p_keys"])):
        for i, k in enumerate(ks.tolist()):
            if k[0] in (5, 6) and (k[1] == 7 or k[2] == 7) and arr[i] < 0.0:
                arr[i] = 0.0

    be_tight, bf_tight, tau_tight = tighten_ep_arrays(
        al5_out, al6_out, al7_out, psi_out, phi_out, bc_out, tau_out, meta, eks, fks
    )
    best_cur = min(
        float(g_E @ ep["be"] + g_F @ ep["bf"] + g_tau @ ep["tau"])
        for ep in ep_cur_summary
    )
    new_dot = float(g_E @ be_tight + g_F @ bf_tight + g_tau @ tau_tight)
    rc = new_dot - best_cur

    assert_parallel_ep_path(out_npz)
    np.savez_compressed(
        out_npz,
        share_56=np.array(0.5, dtype=np.float64),
        w_hb=np.zeros(5926, dtype=np.float64),
        beta_E=be_tight,
        beta_F=bf_tight,
        tau=tau_tight,
        tau_55q8=tau_tight,
        edge5_keys=edge5_arr,
        face12_keys=face12_arr,
        al5=al5_out,
        al6=al6_out,
        al7=al7_out,
        psi=psi_out,
        phi=phi_out,
        bc=bc_out,
        a5_keys=meta["a5_keys"],
        a6_keys=meta["a6_keys"],
        a7_keys=meta["a7_keys"],
        p_keys=meta["p_keys"],
        s_keys=meta["s_keys"],
        S6_mids=meta["S6_mids"],
        S7_mids=meta["S7_mids"],
        dw_rc=np.array(rc, dtype=np.float64),
    )
    print(
        f"  [Wave1 DONE {out_name}] bf_profile={used_bf_label} | g^Tth={new_dot:+.6f} (min_cur={best_cur:+.6f}, RC={rc:+.6f}) | "
        f"tau={[round(float(v),5) for v in tau_tight]} | bf_sum={bf_tight.sum():.4f} (max={bf_tight.max():.4f}) | "
        f"be_max={be_tight.max():.4f} [{time.time()-t0:.1f}s]",
        flush=True,
    )
    return {
        "out_name": out_name,
        "wave": 1,
        "solver": "full_bellman_ford_all_54741_al_free",
        "cluster_label": spec["label"],
        "bf_profile": used_bf_label,
        "g_dot_new": round(new_dot, 6),
        "g_dot_prev_min": round(best_cur, 6),
        "dw_rc": round(rc, 6),
        "tau": [round(float(v), 6) for v in tau_tight],
        "bf_sum": round(float(bf_tight.sum()), 6),
        "bf_max": round(float(bf_tight.max()), 6),
        "be_max": round(float(be_tight.max()), 6),
        "be_median": round(float(np.median(be_tight)), 6),
        "wall_seconds": round(time.time() - t0, 2),
    }


def _run_fast_tpl_worker(spec: dict) -> dict:
    """Worker process: solves the Expanded-L-Template (`L=10`) ALL-12-beta_F-FREE + ALL-342-beta_E-FREE + tau-FREE LP."""
    assert _SHARED_FAST is not None
    t0 = time.time()
    out_name = spec["out_name"]
    out_npz = EXP / out_name
    assert_parallel_ep_path(out_npz)

    A_full = _SHARED_FAST["A_full"]
    b_full = _SHARED_FAST["b_full"]
    A_eq = _SHARED_FAST["A_eq"]
    b_eq = _SHARED_FAST["b_eq"]
    bnds_full = _SHARED_FAST["bnds_full"]
    TPL_al = _SHARED_FAST["TPL_al"]
    L = _SHARED_FAST["L"]
    meta = _SHARED_FAST["meta"]
    eks = _SHARED_FAST["eks"]
    fks = _SHARED_FAST["fks"]
    edge5_arr = _SHARED_FAST["edge5_arr"]
    face12_arr = _SHARED_FAST["face12_arr"]
    ep_cur_summary = _SHARED_FAST["ep_cur_summary"]
    offs = _SHARED_FAST["offs"]

    n_be = len(eks)
    n_bf = len(fks)
    nvars = A_full.shape[1]
    new_be, new_bf, new_tau = offs["new_be"], offs["new_bf"], offs["new_tau"]
    new_p, new_s, new_bc, off_bpos = offs["new_p"], offs["new_s"], offs["new_bc"], offs["off_bpos"]

    g_E = np.array(spec["g_E"], dtype=np.float64)
    g_F = np.array(spec["g_F"], dtype=np.float64)
    g_tau = np.array(spec["g_tau"], dtype=np.float64)

    c = np.zeros(nvars, dtype=np.float64)
    c[new_be:new_be + n_be] = 10.0 * g_E
    c[new_bf:new_bf + n_bf] = 10.0 * g_F + float(spec.get("bf_reg", 0.01))
    c[new_tau:new_tau + 3] = 10.0 * g_tau + np.array(spec.get("tau_reg", [0.02, 0.01, 0.03]), dtype=np.float64)
    c[off_bpos:off_bpos + n_be] = float(spec.get("bpos_reg", 0.005))

    ts = time.time()
    print(f"  [Wave2 {out_name}] Starting L={L} Free-beta_F DW IPM ({spec['label']}, threads=3)...", flush=True)
    res = linprog(
        c, A_ub=A_full, b_ub=b_full, A_eq=A_eq, b_eq=b_eq, bounds=bnds_full,
        method="highs-ipm", options={"disp": True, "threads": 3},
    )
    print(f"  [Wave2 {out_name}] HiGHS finished in {time.time()-ts:.1f}s: status={res.status} ({res.message})", flush=True)
    assert res.success, f"[{out_name}] Wave2 LP failed: {res.message}"

    x = res.x
    lam = np.maximum(0.0, x[:L]); lam /= max(1e-12, lam.sum())
    al_full_out = (TPL_al @ lam).copy()
    na5, na6, na7 = len(meta["a5_keys"]), len(meta["a6_keys"]), len(meta["a7_keys"])
    npsi, ns = len(meta["p_keys"]), len(meta["s_keys"])

    al5_out = al_full_out[:na5].copy()
    al6_out = al_full_out[na5:na5 + na6].copy()
    al7_out = al_full_out[na5 + na6:].copy()
    psi_out = x[new_p:new_p + npsi].astype(np.float64).copy()
    phi_out = x[new_s:new_s + ns].astype(np.float64).copy()
    bc_out = x[new_bc:new_bc + 4].astype(np.float64).copy()
    tau_out = np.maximum(0.0, x[new_tau:new_tau + 3].astype(np.float64).copy())

    for arr, ks in ((al5_out, meta["a5_keys"]), (al6_out, meta["a6_keys"]), (psi_out, meta["p_keys"])):
        for i, k in enumerate(ks.tolist()):
            if k[0] in (5, 6) and (k[1] == 7 or k[2] == 7) and arr[i] < 0.0:
                arr[i] = 0.0

    be_tight, bf_tight, tau_tight = tighten_ep_arrays(
        al5_out, al6_out, al7_out, psi_out, phi_out, bc_out, tau_out, meta, eks, fks
    )
    best_cur = min(
        float(g_E @ ep["be"] + g_F @ ep["bf"] + g_tau @ ep["tau"])
        for ep in ep_cur_summary
    )
    new_dot = float(g_E @ be_tight + g_F @ bf_tight + g_tau @ tau_tight)
    rc = new_dot - best_cur

    assert_parallel_ep_path(out_npz)
    np.savez_compressed(
        out_npz,
        share_56=np.array(0.5, dtype=np.float64),
        w_hb=np.zeros(5926, dtype=np.float64),
        beta_E=be_tight,
        beta_F=bf_tight,
        tau=tau_tight,
        tau_55q8=tau_tight,
        edge5_keys=edge5_arr,
        face12_keys=face12_arr,
        al5=al5_out,
        al6=al6_out,
        al7=al7_out,
        psi=psi_out,
        phi=phi_out,
        bc=bc_out,
        a5_keys=meta["a5_keys"],
        a6_keys=meta["a6_keys"],
        a7_keys=meta["a7_keys"],
        p_keys=meta["p_keys"],
        s_keys=meta["s_keys"],
        S6_mids=meta["S6_mids"],
        S7_mids=meta["S7_mids"],
        dw_rc=np.array(rc, dtype=np.float64),
    )
    print(
        f"  [Wave2 DONE {out_name}] lam={[round(float(v),3) for v in lam]} | g^Tth={new_dot:+.6f} "
        f"(min_cur={best_cur:+.6f}, RC={rc:+.6f}) | tau={[round(float(v),5) for v in tau_tight]} | "
        f"bf_sum={bf_tight.sum():.4f} | be_max={be_tight.max():.4f} [{time.time()-t0:.1f}s]",
        flush=True,
    )
    return {
        "out_name": out_name,
        "wave": 2,
        "solver": f"expanded_L{L}_convex_al_free_betaF_betaE_tau",
        "cluster_label": spec["label"],
        "lam": [round(float(v), 4) for v in lam],
        "g_dot_new": round(new_dot, 6),
        "g_dot_prev_min": round(best_cur, 6),
        "dw_rc": round(rc, 6),
        "tau": [round(float(v), 6) for v in tau_tight],
        "bf_sum": round(float(bf_tight.sum()), 6),
        "bf_max": round(float(bf_tight.max()), 6),
        "be_max": round(float(be_tight.max()), 6),
        "be_median": round(float(np.median(be_tight)), 6),
        "wall_seconds": round(time.time() - t0, 2),
    }


def main() -> None:
    global _SHARED_FULLBF, _SHARED_FAST
    t0 = time.time()
    print("=== PARALLEL MULTI-PROCESS I-EXTREME-POINT BATCH SOLVER (4 PARALLEL WORKERS) ===", flush=True)

    # 1. Snapshot coupled shells safely into experiments/parallel_ep_coupled_shells.json
    shells_src = EXP / "step2u_clean_coupled_shells.json"
    shells = safe_read_json_shells(shells_src)
    par_shells_path = EXP / "parallel_ep_coupled_shells.json"
    assert_parallel_ep_path(par_shells_path)
    par_shells_path.write_text(json.dumps(shells), encoding="utf-8")

    # 2. Load baseline EPs (without any parallel_ep_0?.npz yet) and compute exact Master pure dual + 3 disjoint clusters
    _, eks, fks, ep_base = load_all_eps_with_parallel(include_parallel=False)
    M0 = len(ep_base)
    analyzer = PureMasterDualAnalyzer(shells, eks, fks)
    dual0 = analyzer.solve_pure_dual(ep_base)
    z_pure_0 = dual0["z_pure"]
    gE_glob, gF_glob, gT_glob = dual0["g_glob"]

    # 3. Assemble 1.17M x 243k I-ONLY LP ONCE in parent memory before forking 4 Wave-1 workers!
    edge5_id = {k: i for i, k in enumerate(eks)}
    face12_id = {k: i for i, k in enumerate(fks)}
    n_be, n_bf = len(eks), len(fks)
    A_I, b_I, bnds_I, meta = build_I_only_lp(eks, edge5_id, fks, face12_id, t0)
    nvars_I = meta["nvars"]
    off_be, off_bf, off_tau = meta["off_be"], meta["off_bf"], meta["off_tau"]
    base_end = off_bf + n_bf

    bnds_base = list(bnds_I)
    for k in range(n_be):
        bnds_base[off_be + k] = (-0.40, 0.45)
    bnds_base[off_tau + 0] = (0.0, 0.15)
    bnds_base[off_tau + 1] = (0.0, 0.08)
    bnds_base[off_tau + 2] = (0.0, 0.08)
    for j in range(nvars_I):
        lo, hi = bnds_base[j]
        cap = 2.0 if j < base_end else 1.5
        if lo is None or hi is None:
            bnds_base[j] = (-cap if lo is None else lo, cap if hi is None else hi)

    n_extra = 1 + n_be
    A_I_ext = hstack([A_I, csc_matrix((A_I.shape[0], n_extra))], format="csc")
    ri_m, cj_m, vl_m = [], [], []
    row_m = 0
    for k in range(n_be):
        ri_m.extend([row_m, row_m]); cj_m.extend([off_be + k, nvars_I]); vl_m.extend([1.0, -1.0]); row_m += 1
        ri_m.extend([row_m, row_m]); cj_m.extend([off_be + k, nvars_I + 1 + k]); vl_m.extend([1.0, -1.0]); row_m += 1
    A_mm = coo_matrix((vl_m, (ri_m, cj_m)), shape=(row_m, nvars_I + n_extra)).tocsc()
    A_full_bf = vstack([A_I_ext, A_mm], format="csc")
    b_full_bf = np.concatenate([b_I, np.zeros(row_m, dtype=np.float64)])
    bnds_base_ext = bnds_base + [(0.0, 0.45)] + [(0.0, 0.45)] * n_be

    edge5_arr = np.array([[k[0], k[1], k[2][0], k[2][1], k[3][0], k[3][1]] for k in eks], dtype=np.int16)
    face12_arr = np.array(fks, dtype=np.int16)
    ref5926 = np.load(EXP / "joint_HBI_5926_coupled.npz")
    bf_ref_map = {tuple(int(x) for x in k): float(v) for k, v in zip(ref5926["face12_keys"].tolist(), ref5926["beta_F"].tolist())}
    bf_100 = [bf_ref_map[fk] for fk in fks]
    bf_095 = [0.95 * bf_ref_map[fk] for fk in fks]
    bf_094 = [0.94 * bf_ref_map[fk] for fk in fks]
    bf_097 = [0.97 * bf_ref_map[fk] for fk in fks]
    # Asymmetric g_F-tilted profile: shrinks high-g_F faces (5,5,5), (5,5,6), (7,5,5), (7,5,6), (7,5,7)
    asym_map = {
        (5, 5, 5): 0.034, (5, 5, 6): 0.052, (5, 6, 6): 0.044,
        (6, 5, 5): 0.044, (6, 5, 6): 0.037, (6, 6, 6): 0.038,
        (7, 5, 5): 0.080, (7, 5, 6): 0.070, (7, 5, 7): 0.070,
        (7, 6, 6): 0.085, (7, 6, 7): 0.076, (7, 7, 7): 0.066,
    }
    bf_asym = [asym_map[fk] for fk in fks]

    _SHARED_FULLBF = {
        "A_full": A_full_bf,
        "b_full": b_full_bf,
        "bnds_base": bnds_base_ext,
        "meta": meta,
        "eks": eks,
        "fks": fks,
        "edge5_arr": edge5_arr,
        "face12_arr": face12_arr,
        "ep_cur_summary": [{"be": ep["be"], "bf": ep["bf"], "tau": ep["tau"]} for ep in ep_base],
    }

    c0_gE, c0_gF, c0_gT, c0_n = dual0["clusters"][0]
    c1_gE, c1_gF, c1_gT, c1_n = dual0["clusters"][1]
    c2_gE, c2_gF, c2_gT, c2_n = dual0["clusters"][2]

    wave1_specs = [
        {
            "out_name": "parallel_ep_01.npz",
            "label": "global_dual_tight_bf095_low_tau",
            "bf_candidates": [("bf_0.95x", bf_095), ("bf_0.97x", bf_097), ("bf_1.00x", bf_100)],
            "g_E": gE_glob.tolist(),
            "g_F": gF_glob.tolist(),
            "g_tau": gT_glob.tolist(),
            "tau_bonus": [12.0, 2.0, 24.0],
            "w_bmax": 1.6,
            "w_bpos": 0.03,
        },
        {
            "out_name": "parallel_ep_02.npz",
            "label": f"cluster0_d5_55pair_asym_bf_n{c0_n}",
            "bf_candidates": [("bf_asym_high_gF", bf_asym), ("bf_0.95x", bf_095), ("bf_0.97x", bf_097)],
            "g_E": c0_gE.tolist(),
            "g_F": c0_gF.tolist(),
            "g_tau": c0_gT.tolist(),
            "tau_bonus": [16.0, 2.0, 28.0],
            "w_bmax": 1.4,
            "w_bpos": 0.03,
        },
        {
            "out_name": "parallel_ep_03.npz",
            "label": f"cluster1_d5_d6_55_bf094_n{c1_n}",
            "bf_candidates": [("bf_0.94x", bf_094), ("bf_0.97x", bf_097), ("bf_1.00x", bf_100)],
            "g_E": c1_gE.tolist(),
            "g_F": c1_gF.tolist(),
            "g_tau": c1_gT.tolist(),
            "tau_bonus": [10.0, 2.0, 18.0],
            "w_bmax": 1.8,
            "w_bpos": 0.03,
        },
        {
            "out_name": "parallel_ep_04.npz",
            "label": f"cluster2_d6_d7_minimax_be_bf100_n{c2_n}",
            "bf_candidates": [("bf_1.00x", bf_100)],
            "g_E": c2_gE.tolist(),
            "g_F": c2_gF.tolist(),
            "g_tau": c2_gT.tolist(),
            "tau_bonus": [12.0, 2.0, 22.0],
            "w_bmax": 3.0,
            "w_bpos": 0.035,
        },
    ]

    import pickle
    w1_cache = EXP / "parallel_ep_w1_cache.pkl"
    assert_parallel_ep_path(w1_cache)
    with open(w1_cache, "wb") as f:
        pickle.dump(_SHARED_FULLBF, f, protocol=pickle.HIGHEST_PROTOCOL)
    _SHARED_FULLBF = None  # Free parent copy before spawning 4 clean worker processes!

    print(f"\n=== LAUNCHING WAVE 1: 4 PARALLEL FULL-BF ALL-54,741-al-FREE WORKERS (spawn, threads=3) [{time.time()-t0:.1f}s] ===", flush=True)
    ts_w1 = time.time()
    ctx = mp_lib.get_context("spawn")
    try:
        with ProcessPoolExecutor(
            max_workers=4, mp_context=ctx, initializer=_init_w1_spawn_worker, initargs=(str(w1_cache),)
        ) as pool:
            wave1_res = list(pool.map(_run_fullbf_worker, wave1_specs))
    finally:
        if w1_cache.exists():
            w1_cache.unlink()
    dt_w1 = time.time() - ts_w1
    print(f"=== WAVE 1 SOLVED 4 FULL-BF EPs IN PARALLEL IN {dt_w1:.1f}s -> RUNNING EXACT-Z VERIFICATION ===", flush=True)

    w1_paths = [EXP / s["out_name"] for s in wave1_specs]
    w1_certs = verify_ep_batch_parallel(w1_paths, max_workers=4)

    # 4. Re-solve Master `(H U B)` pure dual LP with Wave-1 EPs included!
    _, _, _, ep_after_w1 = load_all_eps_with_parallel(include_parallel=True)
    dual1 = analyzer.solve_pure_dual(ep_after_w1)
    z_pure_1 = dual1["z_pure"]
    print(f"\n*** AFTER WAVE 1 (+4 PARALLEL FULL-BF EPs): z_pure DROPPED {z_pure_0:+.7f} -> {z_pure_1:+.7f} !! ***", flush=True)

    # 5. Assemble Expanded-L-Template (`L = 6 + 4 = 10`) Free-beta_F + Free-beta_E + Free-tau LP ONCE in parent memory!
    off_a5, off_p, off_u5 = meta["off_a5"], meta["off_p"], meta["off_u5"]
    na5, na6, na7 = len(meta["a5_keys"]), len(meta["a6_keys"]), len(meta["a7_keys"])
    n_al = na5 + na6 + na7
    bf_csr = A_I[:, base_end:].tocsr()
    u_any_csr = A_I[:, off_u5:off_tau].tocsr()
    keep_rows = np.flatnonzero((np.diff(bf_csr.indptr) == 0) & (np.diff(u_any_csr.indptr) == 0))
    A_base_w2 = A_I[keep_rows, :base_end].tocsc()
    b_base_w2 = b_I[keep_rows].copy()
    del A_I, b_I

    tpl_paths = [
        EXP / "joint_HBI_minimax_seam.npz",
        EXP / "joint_HBI_5926_coupled.npz",
        EXP / "joint_HBI_4557_7k_active.npz",
        EXP / "dw_extreme_points/ep_01.npz",
        OUT / "clamped_I_dist2sound_147k_zeroB7_exact_int.npz",
        EXP / "joint_HBI_ep00_fullbf_dw.npz",
    ] + w1_paths
    L = len(tpl_paths)
    al_cols = np.arange(off_a5, off_p, dtype=np.int32)
    free_cols = np.concatenate([np.arange(off_p, off_u5, dtype=np.int32), np.arange(off_tau, base_end, dtype=np.int32)])
    old_to_new = {int(c): L + i for i, c in enumerate(free_cols)}

    TPL_al = np.zeros((n_al, L), dtype=np.float64)
    al_tpls_by_d = []
    for m, p in enumerate(tpl_paths):
        z = np.load(p)
        S_z = float(z["scale"]) if "scale" in z and float(z["scale"]) > 10.0 else 1.0
        a5_m = z["al5"].astype(np.float64) / S_z
        a6_m = z["al6"].astype(np.float64) / S_z
        a7_m = z["al7"].astype(np.float64) / S_z
        for arr, ks in ((a5_m, meta["a5_keys"]), (a6_m, meta["a6_keys"])):
            for i, k in enumerate(ks.tolist()):
                if k[0] in (5, 6) and (k[1] == 7 or k[2] == 7) and arr[i] < 0.0:
                    arr[i] = 0.0
        TPL_al[:, m] = np.concatenate([a5_m, a6_m, a7_m])
        al_tpls_by_d.append({5: a5_m, 6: a6_m, 7: a7_m})

    A_lam = csc_matrix(A_base_w2[:, al_cols] @ TPL_al)
    A_free = A_base_w2[:, free_cols].tocsc()
    A_red = hstack([A_lam, A_free], format="csc")

    n_base_red = L + len(free_cols)
    off_bpos_w2 = n_base_red
    nvars_w2 = n_base_red + n_be
    offs_w2 = {
        "new_be": old_to_new[off_be],
        "new_bf": old_to_new[off_bf],
        "new_tau": old_to_new[off_tau],
        "new_p": old_to_new[off_p],
        "new_s": old_to_new[meta["off_s"]],
        "new_bc": old_to_new[meta["off_bc"]],
        "off_bpos": off_bpos_w2,
    }

    dags = build_all_3879_lifted_dags(meta, t0)
    ri_d, cj_d, vl_d, rb_d = [], [], [], []
    for r_d, (d, ak_list, adj, s_ids, bc_t, _mid) in enumerate(dags):
        for m in range(L):
            um, _ = exact_max_cycle_with_path(d, ak_list, adj, al_tpls_by_d[m][d])
            ri_d.append(r_d); cj_d.append(m); vl_d.append(um)
        acc_sb: dict[int, float] = {}
        for si in s_ids:
            col = offs_w2["new_s"] + si
            acc_sb[col] = acc_sb.get(col, 0.0) + 1.0
        for bci, mult in bc_t:
            col = offs_w2["new_bc"] + bci
            acc_sb[col] = acc_sb.get(col, 0.0) + mult
        for col, val in acc_sb.items():
            ri_d.append(r_d); cj_d.append(col); vl_d.append(val)
        rb_d.append(-0.0002 - (6.0 - d))
    A_dags = coo_matrix((vl_d, (ri_d, cj_d)), shape=(len(dags), nvars_w2)).tocsc()

    A_red_ext = hstack([A_red, csc_matrix((A_red.shape[0], n_be))], format="csc")
    ri_p = np.repeat(np.arange(n_be, dtype=np.int32), 2)
    cj_p = np.empty(2 * n_be, dtype=np.int32)
    cj_p[0::2] = np.arange(offs_w2["new_be"], offs_w2["new_be"] + n_be, dtype=np.int32)
    cj_p[1::2] = np.arange(off_bpos_w2, off_bpos_w2 + n_be, dtype=np.int32)
    vl_p = np.tile(np.array([1.0, -1.0]), n_be)
    A_pos = coo_matrix((vl_p, (ri_p, cj_p)), shape=(n_be, nvars_w2)).tocsc()

    A_full_w2 = vstack([A_red_ext, A_dags, A_pos], format="csc")
    b_full_w2 = np.concatenate([b_base_w2, np.array(rb_d, dtype=np.float64), np.zeros(n_be, dtype=np.float64)])
    A_eq_w2 = csc_matrix((np.ones(L), (np.zeros(L, dtype=np.int32), np.arange(L, dtype=np.int32))), shape=(1, nvars_w2))
    b_eq_w2 = np.array([1.0], dtype=np.float64)

    bnds_w2 = [(0.0, 1.0)] * L + [bnds_I[int(c)] for c in free_cols] + [(0.0, 0.45)] * n_be
    for k in range(n_be):
        bnds_w2[offs_w2["new_be"] + k] = (-0.40, 0.45)
    for k in range(n_bf):
        bnds_w2[offs_w2["new_bf"] + k] = (0.0, 0.15)
    bnds_w2[offs_w2["new_tau"] + 0] = (0.0, 0.15)
    bnds_w2[offs_w2["new_tau"] + 1] = (0.0, 0.08)
    bnds_w2[offs_w2["new_tau"] + 2] = (0.0, 0.08)

    _SHARED_FAST = {
        "A_full": A_full_w2,
        "b_full": b_full_w2,
        "A_eq": A_eq_w2,
        "b_eq": b_eq_w2,
        "bnds_full": bnds_w2,
        "TPL_al": TPL_al,
        "L": L,
        "meta": meta,
        "eks": eks,
        "fks": fks,
        "edge5_arr": edge5_arr,
        "face12_arr": face12_arr,
        "ep_cur_summary": [{"be": ep["be"], "bf": ep["bf"], "tau": ep["tau"]} for ep in ep_after_w1],
        "offs": offs_w2,
    }

    gE_1, gF_1, gT_1 = dual1["g_glob"]
    d1_c0 = dual1["clusters"][0]
    d1_c1 = dual1["clusters"][1]
    d1_c2 = dual1["clusters"][2]

    wave2_specs = [
        {
            "out_name": "parallel_ep_05.npz",
            "label": "post_wave1_exact_global_dual_free_bf",
            "g_E": gE_1.tolist(),
            "g_F": gF_1.tolist(),
            "g_tau": gT_1.tolist(),
        },
        {
            "out_name": "parallel_ep_06.npz",
            "label": f"post_wave1_cluster0_d5_55pair_free_bf_n{d1_c0[3]}",
            "g_E": d1_c0[0].tolist(),
            "g_F": d1_c0[1].tolist(),
            "g_tau": d1_c0[2].tolist(),
        },
        {
            "out_name": "parallel_ep_07.npz",
            "label": f"post_wave1_cluster1_d5_d6_55_free_bf_n{d1_c1[3]}",
            "g_E": d1_c1[0].tolist(),
            "g_F": d1_c1[1].tolist(),
            "g_tau": d1_c1[2].tolist(),
        },
        {
            "out_name": "parallel_ep_08.npz",
            "label": f"post_wave1_cluster2_d6_d7_free_bf_n{d1_c2[3]}",
            "g_E": d1_c2[0].tolist(),
            "g_F": d1_c2[1].tolist(),
            "g_tau": d1_c2[2].tolist(),
        },
    ]

    w2_cache = EXP / "parallel_ep_w2_cache.pkl"
    assert_parallel_ep_path(w2_cache)
    with open(w2_cache, "wb") as f:
        pickle.dump(_SHARED_FAST, f, protocol=pickle.HIGHEST_PROTOCOL)
    _SHARED_FAST = None

    print(f"\n=== LAUNCHING WAVE 2: 4 PARALLEL L={L} FREE-beta_F DW PRICING WORKERS (spawn, threads=3) [{time.time()-t0:.1f}s] ===", flush=True)
    ts_w2 = time.time()
    try:
        with ProcessPoolExecutor(
            max_workers=4, mp_context=ctx, initializer=_init_w2_spawn_worker, initargs=(str(w2_cache),)
        ) as pool:
            wave2_res = list(pool.map(_run_fast_tpl_worker, wave2_specs))
    finally:
        if w2_cache.exists():
            w2_cache.unlink()
    dt_w2 = time.time() - ts_w2
    print(f"=== WAVE 2 SOLVED 4 L={L} EPs IN PARALLEL IN {dt_w2:.1f}s -> RUNNING EXACT-Z VERIFICATION ===", flush=True)

    w2_paths = [EXP / s["out_name"] for s in wave2_specs]
    w2_certs = verify_ep_batch_parallel(w2_paths, max_workers=4)

    _, _, _, ep_after_w2 = load_all_eps_with_parallel(include_parallel=True)
    dual2 = analyzer.solve_pure_dual(ep_after_w2)
    z_pure_2 = dual2["z_pure"]
    print(
        f"\n*** PARALLEL BATCH COMPLETE IN {time.time()-t0:.1f}s: "
        f"z_pure {z_pure_0:+.7f} (M={M0}) -> {z_pure_1:+.7f} (+Wave1) -> {z_pure_2:+.7f} (+Wave2, M={len(ep_after_w2)}) !! ***",
        flush=True,
    )

    summary_path = EXP / "parallel_ep_batch_summary.json"
    assert_parallel_ep_path(summary_path)
    summary_path.write_text(json.dumps({
        "total_wall_seconds": round(time.time() - t0, 2),
        "wave1_wall_seconds": round(dt_w1, 2),
        "wave2_wall_seconds": round(dt_w2, 2),
        "baseline_M": M0,
        "final_M": len(ep_after_w2),
        "z_pure_baseline": round(z_pure_0, 8),
        "z_pure_after_wave1": round(z_pure_1, 8),
        "z_pure_after_wave2": round(z_pure_2, 8),
        "final_active_eps_in_pure_lp": dual2["active_eps"],
        "wave1_solves": wave1_res,
        "wave1_exact_int_certs": w1_certs,
        "wave2_solves": wave2_res,
        "wave2_exact_int_certs": w2_certs,
    }, indent=2), encoding="utf-8")
    print(f"Saved full batch summary -> {summary_path}", flush=True)


if __name__ == "__main__":
    main()
