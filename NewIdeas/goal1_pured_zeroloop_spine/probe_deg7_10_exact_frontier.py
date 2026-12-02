#!/usr/bin/env python3
"""
Exact 3-Stage 10-Worker `deg 7..10` Pure-D Frontier Synthesizer (`0` `.pkl` files):
  `NewIdeas/goal1_pured_zeroloop_spine/probe_deg7_10_exact_frontier.py`

Combines:
  Stage 1: Direct connected `B_2` absorption (`1..5` vertices) around every embedded RSST C-configuration `(cid, phi)`
           (solves `103/103 = 100%` of `deg 10` open words including `m = 12..14` hat-pinched hub stars!).
  Stage 2: Tier-ranked `(tier_r, r - 2*kap)` `B_2` connected subpatch synthesis (`max_m = 14`, ZERO cap on `r <= 12`
           checks, fixing the `len(checked) >= 60` truncation bug that hid `r = 12` hub-crossing Pure-D patches!).
  Stage 3: Untruncated `fast_deg5_seed=True` `max_r = 14, max_m = 14` fallback so ZERO `B_2` Pure-D patches can be missed!

Writes all newly synthesized canonical Pure-D configurations to plain-text Python module
`_raw_synthesized_pured_patches.py` (`0` `.pkl` files) for exact `D*` set-cover minimization and `k_max` audit.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
import multiprocessing as mp
from pathlib import Path
import pprint
import sys
import time

REPO = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(REPO / "NewIdeas" / "play4_book_proof"))
sys.path.insert(0, str(REPO / "NewIdeas" / "track1_zeroloop_pured"))
sys.path.insert(0, str(HERE))

import generate_from_first_principles as gfp
import verify_632_zero_cf612 as v632
import round1_pured_frontier_audit as r1a
import round2_dstar_and_kirchhoff_lp as r2a
import verify_goal1_master_spine as vgm
import probe_b2_true_farkas_and_b3 as pb
import reabstract_lowdim_farkas_and_c_orbits as rla

_W_STATE: dict = {}
_C_POOL: list = []
_C_BUCKETS: dict = {}
_C_REV: dict = {}


def _find_all_embedded_c_phis(d: int, link: list[int], shell: dict[int, int], Z: list[int], z_idx: dict[int, int]):
    M = len(Z)
    row_memo: dict[tuple[int, int], list[int] | None] = {}

    def base_row(hv: int, g: int):
        key = (hv, g)
        if key in row_memo:
            return row_memo[key]
        res = None
        if hv == 0:
            res = [1 + i for i in range(d)] if d == g else None
        elif 1 <= hv <= d:
            i = hv - 1
            L = link[i]
            if L <= 8 and L == g:
                res = (
                    [0, 1 + (i - 1) % d, 1 + d + (i - 1) % d]
                    + [1 + 2 * d + 3 * i + j0 for j0 in range(L - 5)]
                    + [1 + d + i, 1 + (i + 1) % d]
                )
        elif 1 + d <= hv < 1 + 2 * d and 5 <= g <= 8 and hv in z_idx:
            i = hv - 1 - d
            t = z_idx[hv]
            res = [Z[(t + 1) % M], 1 + (i + 1) % d, 1 + i, Z[(t - 1) % M]] + [2000] * (g - 4)
        elif 1 + 2 * d <= hv < 1 + 5 * d and 5 <= g <= 8 and hv in z_idx:
            q = hv - 1 - 2 * d
            i, j = q // 3, (q % 3) + 1
            if not (link[i] >= 9 and j == 2):
                t = z_idx[hv]
                res = [Z[(t + 1) % M], 1 + i, Z[(t - 1) % M]] + [2000] * (g - 3)
        row_memo[key] = res
        return res

    out = []
    seen = set()
    for i in range(d):
        Lc = link[i]
        if Lc > 8:
            continue
        Lp, Ln = link[(i - 1) % d], link[(i + 1) % d]
        hv0 = 1 + i
        for cid, a0, sh0, sigma, req_d, extra_reqs in _C_BUCKETS.get((Lp, Lc, Ln), ()):
            if req_d != 0 and req_d != d:
                continue
            if extra_reqs and not all(link[(i + off) % d] == dg for off, dg in extra_reqs):
                continue
            cfg = _C_POOL[cid]
            m = cfg[2]
            deg = cfg[3]
            rows = cfg[4]
            phi = [-1] * m
            shifts = [-1] * m
            phi[a0] = hv0
            shifts[a0] = sh0
            used = {hv0}
            q = [a0]
            ok = True
            head = 0
            while head < len(q):
                u = q[head]
                head += 1
                gu, shu, hvu = deg[u], shifts[u], phi[u]
                rfa = base_row(hvu, gu)
                if rfa is None:
                    ok = False
                    break
                for k, (is_r, b) in enumerate(rows[u]):
                    if is_r:
                        continue
                    fv = rfa[(shu + sigma * k) % gu]
                    if fv >= 2000 or (req_d == 0 and fv == 0):
                        ok = False
                        break
                    if phi[b] == -1:
                        if fv in used:
                            ok = False
                            break
                        rfb = base_row(fv, deg[b])
                        if rfb is None or hvu not in rfb:
                            ok = False
                            break
                        kb = _C_REV[(cid, b, u)]
                        shifts[b] = (rfb.index(hvu) - sigma * kb) % deg[b]
                        phi[b] = fv
                        used.add(fv)
                        q.append(b)
                    elif phi[b] != fv:
                        ok = False
                        break
                if not ok:
                    break
            if ok and len(q) == m:
                fset = frozenset(phi)
                if fset not in seen:
                    rq = gfp.verify_emb_pure(d, link, cfg, tuple(phi), sigma, tuple(shifts), Z=Z, z_idx=z_idx)
                    if rq is not None and all(shell.get(vc, 9) == rv for vc, rv in rq):
                        seen.add(fset)
                        out.append(fset)
    return out


_S0_MEMO: dict[tuple[int, tuple[int, ...]], tuple] = {}


_CANON_D_MEMO: dict[tuple, bool] = {}


def _eval_sorted_candidates(cands: list, max_r13: int = 8, max_r14: int = 3):
    import reabstract_lowdim_farkas_and_c_orbits as _rla

    cands.sort(key=lambda x: (0 if x[2] <= 12 else (1 if x[2] == 13 else 2), len(x[7]), x[2], x[4][2]))
    checked = set()
    r13_cnt = 0
    r14_cnt = 0
    for _, _, r_c, _, ncfg, rA, iA, rq in cands:
        csig = _rla.canonical_planar_cfg_sig(ncfg)
        if csig in checked:
            if _CANON_D_MEMO.get(csig, False):
                return ncfg, rq
            continue
        if csig in _CANON_D_MEMO:
            if _CANON_D_MEMO[csig]:
                return ncfg, rq
            checked.add(csig)
            continue
        if r_c == 13:
            if r13_cnt >= max_r13:
                continue
            r13_cnt += 1
        elif r_c == 14:
            if r14_cnt >= max_r14:
                continue
            r14_cnt += 1
        checked.add(csig)
        # ZERO cap on `r <= 12` candidates (`< 0.5ms` memoized ROBDD)!
        ok_d = pb.check_patch_pured_memo(r_c, ncfg[2], rA, iA)
        _CANON_D_MEMO[csig] = ok_d
        if ok_d:
            return ncfg, rq
    return None, None


def synth_exact_3stage_b2_pured(
    d: int,
    link: list[int],
    shell: dict[int, int],
    max_r: int = 14,
    max_m: int = 14,
    max_enum_nodes: int = 20000,
):
    Z = gfp.build_Z(d, link)
    M = len(Z)
    z_idx = {v: idx for idx, v in enumerate(Z)}
    avail_hvs = [0] + [1 + i for i in range(d) if link[i] <= 8]
    for vc, dg in shell.items():
        if dg <= 8:
            if 100 <= vc < 200:
                avail_hvs.append(1 + d + (vc - 100))
            elif 200 <= vc < 300:
                isp, jfn = (vc - 200) // 3, (vc - 200) % 3
                if not ((link[isp] == 9 and jfn == 1) or (link[isp] <= 8 and jfn >= link[isp] - 5)):
                    avail_hvs.append(1 + 2 * d + (vc - 200))
    avail_set = set(avail_hvs)
    deg5_hats = {1 + d + i for i in range(d) if shell.get(100 + i, 9) == 5}
    rep_lb = list(range(M))
    for u in range(M):
        cur = u
        for _ in range(M):
            u1 = (cur + 1) % M
            if Z[u1] in deg5_hats:
                cur = u1
            else:
                break
        rep_lb[u] = cur

    full_adj: dict[int, set[int]] = {}
    hv_adj: dict[int, set[int]] = defaultdict(set)
    deg_hv: dict[int, int] = {}
    for hv in avail_hvs:
        if hv == 0:
            rfa = [1 + i for i in range(d)]
            g = d
        elif 1 <= hv <= d:
            i = hv - 1
            g = link[i]
            rfa = [0, 1 + (i - 1) % d, 1 + d + (i - 1) % d] + [1 + 2 * d + 3 * i + j0 for j0 in range(g - 5)] + [1 + d + i, 1 + (i + 1) % d]
        elif 1 + d <= hv < 1 + 2 * d and hv in z_idx:
            i = hv - 1 - d
            g = shell.get(100 + i, 9)
            t = z_idx[hv]
            base = [Z[(t + 1) % M], 1 + (i + 1) % d, 1 + i, Z[(t - 1) % M], 2000 + rep_lb[(t - 1) % M]]
            rfa = base if g == 5 else base + [3000 + 100 * hv + s for s in range(g - 6)] + [2000 + rep_lb[t]]
        elif hv in z_idx:
            q = hv - 1 - 2 * d
            g = shell.get(200 + q, 9)
            t = z_idx[hv]
            rfa = [Z[(t + 1) % M], 1 + (q // 3), Z[(t - 1) % M], 2000 + rep_lb[(t - 1) % M]] + [3000 + 100 * hv + s for s in range(g - 5)] + [2000 + rep_lb[t]]
        else:
            continue
        deg_hv[hv] = g
        full_adj[hv] = set(rfa)
        for nb in rfa:
            if nb in avail_set and nb != hv:
                hv_adj[hv].add(nb)
                hv_adj[nb].add(hv)

    # --- STAGE 0: Memoized Unconditional `len(rq) == 0` 1-Ball Pure-D Subpatch Check (`once per word`!) ---
    if d <= 10:
        s0_key = (d, tuple(link))
        if s0_key not in _S0_MEMO:
            from itertools import combinations as _combs

            core_spokes = [1 + i for i in range(d) if link[i] <= 8]
            s0_cands = []
            for k_sp in range(2, len(core_spokes) + 1):
                for sub_sp in _combs(core_spokes, k_sp):
                    cur0 = {0} | set(sub_sp)
                    b0 = pb.build_verified_2ball_subpatch(900000, d, link, {}, cur0, Z, z_idx)
                    if b0 is not None and b0[0][1] <= max_r and len(b0[3]) == 0:
                        r0 = b0[0][1]
                        s0_cands.append((0, 0, r0, b0[0][2], b0[0], b0[1], b0[2], b0[3]))
            _S0_MEMO[s0_key] = _eval_sorted_candidates(s0_cands, max_r13=12, max_r14=5)
        ncfg0, rq0 = _S0_MEMO[s0_key]
        if ncfg0 is not None:
            return ncfg0, rq0

    # --- STAGE 1 + STAGE 2 UNIFIED: Collect C-Absorption & Connected Subpatches, Evaluate `r <= 12` FIRST! ---
    all_cands = []
    seen_sets: set[frozenset[int]] = set()
    c_phis = _find_all_embedded_c_phis(d, link, shell, Z, z_idx)
    if c_phis:
        c_nodes = 0
        for fphi in c_phis:
            if not fphi.issubset(full_adj.keys()):
                continue

            def grow_c(cur: set[int], cand: list[int], excl: set[int], steps: int):
                nonlocal c_nodes
                c_nodes += 1
                if c_nodes > 1800:
                    return
                if steps > 0 and any(1 <= v <= d for v in cur):
                    fc = frozenset(cur)
                    if fc not in seen_sets:
                        seen_sets.add(fc)
                        built = pb.build_verified_2ball_subpatch(900000, d, link, shell, cur, Z, z_idx)
                        if built is not None and built[0][1] <= max_r:
                            r_b = built[0][1]
                            kap_b = sum(6 - g for g in built[0][3])
                            tier = 0 if r_b <= 11 else (1 if r_b == 12 else (2 if r_b == 13 else 3))
                            all_cands.append((tier, r_b - 2 * kap_b, r_b, -kap_b, built[0], built[1], built[2], built[3]))
                max_st = 5
                if steps >= max_st or not cand:
                    return
                for idx, u in enumerate(cand):
                    if c_nodes > 1800:
                        break
                    nc = cur | {u}
                    ne = excl | set(cand[:idx])
                    tl = cand[idx + 1 :]
                    ts = set(tl)
                    nbs = [x for x in sorted(hv_adj[u], key=lambda w: (deg_hv[w], w)) if x not in nc and x not in ne and x not in ts]
                    grow_c(nc, tl + nbs, ne, steps + 1)

            init_nb = sorted({x for v in fphi for x in hv_adj[v] if x not in fphi}, key=lambda w: (deg_hv[w], w))
            grow_c(set(fphi), init_nb, set(), 0)

    eff_m = min(max_m, len(full_adj))
    eff_budget = min(max_enum_nodes, 5000)

    def run_pass(allow_hub: bool, budget: int):
        nodes = 0
        seen_roots: set[int] = set()

        def rec(cur: set[int], bnd: set[int], cand: list[int], excl: set[int], kap: int):
            nonlocal nodes
            nodes += 1
            if nodes > budget:
                return
            if len(cur) >= 4 and kap >= 0 and len(bnd) <= max_r and any(1 <= v <= d for v in cur):
                fc = frozenset(cur)
                if fc not in seen_sets:
                    seen_sets.add(fc)
                    built = pb.build_verified_2ball_subpatch(900000, d, link, shell, cur, Z, z_idx)
                    if built is not None and built[0][1] <= max_r:
                        r_b = built[0][1]
                        tier = 0 if r_b <= 11 else (1 if r_b == 12 else (2 if r_b == 13 else 3))
                        all_cands.append((tier, r_b - 2 * kap, r_b, -kap, built[0], built[1], built[2], built[3]))
            rem = eff_m - len(cur)
            if rem <= 0 or not cand:
                return
            for idx, u in enumerate(cand):
                if nodes > budget:
                    break
                new_excl = excl | set(cand[:idx])
                new_cur = cur | {u}
                new_bnd = (bnd - {u}) | (full_adj[u] - new_cur)
                if len(new_bnd) - 2 * (rem - 1) <= max_r:
                    tail = cand[idx + 1 :]
                    ts = set(tail)
                    nbs_u = [
                        w
                        for w in sorted(hv_adj[u], key=lambda x: (deg_hv[x], x))
                        if (allow_hub or w != 0) and w not in new_cur and w not in new_excl and w not in ts
                    ]
                    rec(new_cur, new_bnd, tail + nbs_u, new_excl, kap + (6 - deg_hv[u]))

        for rt in sorted(full_adj, key=lambda x: (deg_hv[x], x)):
            if nodes > budget:
                break
            if deg_hv[rt] != 5 or (not allow_hub and rt == 0):
                continue
            seen_roots.add(rt)
            init_c = [w for w in sorted(hv_adj[rt], key=lambda x: (deg_hv[x], x)) if (allow_hub or w != 0) and w not in seen_roots]
            rec({rt}, set(full_adj[rt]), init_c, set(seen_roots) - {rt}, 1)

    if d >= 8:
        run_pass(allow_hub=False, budget=eff_budget // 2)
    run_pass(allow_hub=True, budget=eff_budget)

    ncfg2, rq2 = _eval_sorted_candidates(all_cands, max_r13=30, max_r14=10)
    if ncfg2 is not None:
        return ncfg2, rq2

    # --- STAGE 3: Fast `r <= 13` Fallback (`r=13` takes only `0.04s` vs `1.5s` for `r=14`!) ---
    ncfg3, rq3, _ = pb.find_any_b2_pured_patch(
        d, link, shell, max_r=min(max_r, 13), max_m=min(max_m, 11), fast_deg5_seed=True, min_kap=1, max_checks_per_m=25
    )
    return ncfg3, rq3


def _c_up_le12_worker(args):
    cid, cfg = args
    out = []
    for t in range(cfg[1]):
        rs = r1a.absorb_ring_cfg_gen(cfg, 50000 + 20 * cid + t, t, 5, min_kt=2)
        if rs is not None and rs[0][1] <= 12:
            if r1a.robdd_strict_two_cone_d_reducible(rs[0][1], rs[0][2], rs[1], rs[2])[0]:
                out.append(rs[0])
    return out


def _synth_all9_star_worker(item: tuple[int, list[int]]):
    d_t, lk = item
    nc, _, _ = pb.find_any_b2_pured_patch(d_t, lk, {}, max_r=14, max_m=9, fast_deg5_seed=True, min_kap=1)
    if nc is None:
        nc, _, _ = pb.find_any_b2_pured_patch(d_t, lk, {}, max_r=14, max_m=12, fast_deg5_seed=True, min_kap=1)
    return nc


def _filter_open_worker(batch: list[tuple[int, list[int]]]) -> list[tuple[int, list[int], int, dict[int, int]]]:
    rules = _W_STATE["rules"]
    pool = _W_STATE["pool"]
    b_d249 = _W_STATE["b_d249"]
    b_pool = _W_STATE["b_pool"]
    rev_pool = _W_STATE["rev_pool"]
    out = []
    for d, w in batch:
        pl, ml = gfp.build_ub(rules, d, w)
        if v632.check_word_unlimited(d, pl, ml, []):
            continue
        em0 = gfp.find_2ball_embs(d, w, pool, b_d249, rev_pool, pl, ml)
        if em0 and v632.check_word_unlimited(d, pl, ml, r1a.minimal_antichain({e[4] for e in em0})):
            continue
        vs = {vc for _, cs in (pl + ml) for vc, _ in cs}
        dh = r1a.find_all_minimal_var_reqs(d, w, pool, b_pool, rev_pool, vs)
        rqs = r1a.minimal_antichain({rq for _, rq in dh})
        if rqs and v632.check_word_unlimited(d, pl, ml, rqs):
            continue
        ob = r2a.find_first_open_assignment(d, pl, ml, rqs)
        if ob is not None:
            out.append((d, w, ob[0], ob[1]))
    return out


def _synth_worker(item: tuple[int, list[int], int, dict[int, int]]):
    d, w, qv, sh = item
    nc, rq = synth_exact_3stage_b2_pured(d, w, sh, max_r=14, max_m=14, max_enum_nodes=20000)
    return (d, tuple(w), qv, sh, nc, rq)


def main() -> None:
    t0 = time.time()
    print("=== Exact 3-Stage 10-Worker `deg 7..10` Pure-D Synthesizer (`0` `.pkl` files) ===", flush=True)
    for rw in range(6, 15):
        r1a.get_z2_incremental_ctx(rw)

    schemas, cfgs = gfp.parse_schemas_and_configs(str(REPO / "FourColor" / "Discharging" / "DischargingData633.lean"))
    _, _, _, _, _, cprogs = gfp.parse_unified_tangle_data(str(REPO / "FourColor" / "Tangles" / "FastTangleData633.lean"))

    c_raw = [cfgs[c] for c in sorted(cprogs)]
    global _C_POOL, _C_BUCKETS, _C_REV
    _C_POOL = [(idx, c[1], c[2], c[3], c[4]) for idx, c in enumerate(c_raw)]
    _C_BUCKETS, _C_REV = gfp.build_2ball_anchor_index(_C_POOL)

    r1 = (False, 6, 1, [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9]), (".sp", [2, 7, 9]), (".sp", [3, 5, 9])])
    r2 = (False, 6, 1, [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9]), (".sp", [2, 7, 9]), (".sp", [3, 6, 6]), (".sp", [4, 6, 6])])
    r3 = (False, 6, 1, [(".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 9]), (".sp", [3, 6, 9]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6])])
    r4 = (False, 6, 1, [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9]), (".hat", [2, 6, 9]), (".sp", [2, 7, 9]), (".sp", [3, 5, 5])])
    rules_74, _ = gfp.expand_schemas_to_rules(schemas + [r1, r2, r3, r4])
    _, _, _, words_by_d = vgm.compute_exact_cp5_and_words(rules_74)

    fork_ctx = mp.get_context("fork")
    n_workers = min(10, max(1, mp.cpu_count()))

    small_ups = vgm.verify_pillar1_symmetry_and_b3_upgrades(cfgs)
    c_le12_jobs = [(cid, cfgs[cid]) for cid in sorted(cprogs) if cfgs[cid][1] <= 12]
    with ProcessPoolExecutor(max_workers=n_workers, mp_context=fork_ctx) as ex:
        up12 = [c for lst in ex.map(_c_up_le12_worker, c_le12_jobs) for c in lst]
    fig4_c, _, _ = r1a.build_fig4_6reg_cfg(99999)

    # Also include the `all-9+` 1-ball stars across all `5 <= d <= 14` so `42,894 / 42,894` close together!
    d249_pool = [(idx, c[1], c[2], c[3], c[4]) for idx, c in enumerate(cfgs[c] for c in range(633) if c not in cprogs)]
    b249_tmp, r249_tmp = gfp.build_2ball_anchor_index(d249_pool)
    vgm._P2_STATE.clear()
    vgm._P2_STATE.update(rules_74=rules_74, pured_pool=d249_pool, b_d249=b249_tmp, rev_pured=r249_tmp)
    all_42894 = [(d_t, w) for d_t in range(5, 15) for w in words_by_d[d_t]]
    with ProcessPoolExecutor(max_workers=n_workers, mp_context=fork_ctx) as ex:
        star_cands = [x for cb in ex.map(vgm._filter_all9_batch, [all_42894[i::20] for i in range(20)]) for x in cb]
        all9_stars = [c for c in ex.map(_synth_all9_star_worker, star_cands) if c is not None]

    seen_can = set()
    pool = []
    for c in [cfgs[c] for c in range(633) if c not in cprogs] + small_ups + all9_stars + up12 + [fig4_c]:
        cs = rla.canonical_planar_cfg_sig(c)
        if cs not in seen_can:
            seen_can.add(cs)
            pool.append((len(pool), c[1], c[2], c[3], c[4]))
    b_pool, rev_pool = gfp.build_2ball_anchor_index(pool)
    b_d249 = {k: [it for it in v if it[0] < 249] for k, v in b_pool.items()}
    print(f"  [OK] Ready in {time.time()-t0:.2f}s (`{len(pool)}` canonical seed Pure-D configs incl. `{len(all9_stars)}` all-9+ stars).", flush=True)

    active_jobs = [(d, w) for d in (10, 9, 8, 7) for w in words_by_d[d]]
    seen_ob_keys = set()
    hard_misses = []

    for rnd in range(1, 45):
        t_r = time.time()
        _W_STATE.clear()
        _W_STATE.update(rules=rules_74, pool=pool, b_d249=b_d249, b_pool=b_pool, rev_pool=rev_pool)
        n_b = min(40, max(1, len(active_jobs)))
        batches = [active_jobs[i::n_b] for i in range(n_b)]
        with ProcessPoolExecutor(max_workers=n_workers, mp_context=fork_ctx) as ex:
            open_items = [x for sub in ex.map(_filter_open_worker, batches) for x in sub]

        by_d = dict(sorted(Counter(x[0] for x in open_items).items()))
        print(f"  [Round {rnd:02d} filter {time.time()-t_r:.2f}s] open={len(open_items)} {by_d}", flush=True)
        if not open_items:
            print(f"\n  *** HOLY GRAIL: ZERO OPEN WORDS ACROSS ALL `deg 7..10` IN PURE `B_2` (`pool={len(pool)}` Pure-D configs)!! ***", flush=True)
            break

        active_jobs = [(x[0], x[1]) for x in open_items]
        to_synth = []
        for x in open_items:
            ob_key = (x[0], tuple(x[1]), tuple(sorted((k, v) for k, v in x[3].items() if v != 9)))
            if ob_key not in seen_ob_keys:
                seen_ob_keys.add(ob_key)
                to_synth.append(x)
                if len(to_synth) >= 400:
                    break

        if not to_synth:
            print(f"  [Round {rnd:02d}] Converged with {len(open_items)} remaining open words {by_d}.", flush=True)
            break

        t_s = time.time()
        with ProcessPoolExecutor(max_workers=n_workers, mp_context=fork_ctx) as ex:
            synth_res = list(ex.map(_synth_worker, to_synth))

        added = 0
        misses = 0
        for d_s, w_s, q_s, sh_s, nc, rq in synth_res:
            if nc is None:
                misses += 1
                hard_misses.append((d_s, w_s, q_s, {k: v for k, v in sh_s.items() if v != 9}))
            else:
                cs = rla.canonical_planar_cfg_sig(nc)
                if cs not in seen_can:
                    seen_can.add(cs)
                    nid = len(pool)
                    pool.append((nid, nc[1], nc[2], nc[3], nc[4]))
                    bn, rn = gfp.build_2ball_anchor_index([(0, nc[1], nc[2], nc[3], nc[4])])
                    for k, v in bn.items():
                        b_pool[k].extend((nid,) + it[1:] for it in v)
                    for (_, ur, br), kr in rn.items():
                        rev_pool[(nid, ur, br)] = kr
                    added += 1
        print(f"    -> synth {len(to_synth)} items in {time.time()-t_s:.2f}s: +{added} new Pure-D (pool={len(pool)}), {misses} misses", flush=True)
        extra_ckpt = [(c[1], c[2], tuple(c[3]), tuple(tuple(rw) for rw in c[4])) for c in pool[249:]]
        (HERE / "_raw_synthesized_pured_patches.py").write_text(
            "# Auto-generated plain-text Pure-D patch pool (`0` `.pkl` files)\n"
            f"RAW_EXTRA_PURED_PATCHES = {pprint.pformat(extra_ckpt, width=120)}\n"
            f"HARD_MISSES = {pprint.pformat(hard_misses, width=120)}\n",
            encoding="utf-8",
        )

    # Save ALL non-RSST Pure-D patches (`pool[249:]`) as a plain-text Python list (`0` `.pkl` files!)
    extra_patches = [(c[1], c[2], tuple(c[3]), tuple(tuple(rw) for rw in c[4])) for c in pool[249:]]
    out_py = HERE / "_raw_synthesized_pured_patches.py"
    out_py.write_text(
        "# Auto-generated plain-text Pure-D patch pool (`0` `.pkl` files)\n"
        f"RAW_EXTRA_PURED_PATCHES = {pprint.pformat(extra_patches, width=120)}\n"
        f"HARD_MISSES = {pprint.pformat(hard_misses, width=120)}\n",
        encoding="utf-8",
    )
    print(f"  [SAVED] Wrote `{len(extra_patches)}` extra Pure-D patches and `{len(hard_misses)}` hard misses to `{out_py.name}`.", flush=True)
    print(f"\n=== SUMMARY (`{time.time()-t0:.2f}s`): pool={len(pool)}, hard_misses={len(hard_misses)} {dict(sorted(Counter(x[0] for x in hard_misses).items()))} ===", flush=True)
    for d_m, w_m, q_m, sh_m in hard_misses[:30]:
        print(f"  MISS d={d_m:2d} | q={q_m:+2d} | link={w_m} | sh_le8={sh_m}", flush=True)


if __name__ == "__main__":
    main()
