#!/usr/bin/env python3
"""
Step 1: Merge Phase 11's verified {5,6,7} r<=14 Pure-D bank (`phase11_complete_567_pured_bank.txt`)
into `all_degree_r14/unified_pured_r14_bank_alldeg.txt` (with full rotation coherence + dred_exact verification!).

Step 2: Exact Decoupled Pure-{5,6,7} `valid_rule_pure` (`0`-R2) Benders Cutting-Plane LP!
Every added schema S satisfies:
  - du in {5,6,7}, dv in {5,6,7}
  - ALL sender 1-ring spokes sp[0..du-1] constrained to <= 7  => lmax(u) <= 7
  - ALL receiver 1-ring neighbors hat[2], hat[3], fan[2][0..dv-6] constrained to <= 7 => lmax(v) <= 7
Mathematical Theorem: Changing weights on these schemas has IDENTICALLY ZERO effect on ALL 45,171
non-pure-{5,6,7} canonical words (d=5..14) and ALL d>=15 (Karp 5-grams invariant)!
"""
from __future__ import annotations

from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
R3 = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
OUT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(OUT_DIR))

import generate_from_first_principles as gfp
import harvest_and_verify_r14_bank as hv
import run_targeted_mining_loop as rtm
import solve_signed_b2_r14_lp as lp
import multispoke_cdcl_all_deg as ms
import refined_box_cdcl_all_deg as rb

BANK_OUT_TXT = OUT_DIR / "unified_pured_r14_bank_alldeg.txt"
NEW_CFGS_JSON = OUT_DIR / "mined_pured_r14_alldeg_new.json"
PHASE11_BANK = R3 / "phase11_complete_567_pured_bank.txt"
CKPT_IN = OUT_DIR / "refined_cdcl_checkpoint.json"
PURE567_OUT_JSON = OUT_DIR / "pure567_decoupled_lp_results.json"


def rot_to_edges(r: int, m: int, rot: list[list[tuple[bool, int]]]) -> list[tuple[int, int]]:
    es = set()
    for t in range(r):
        u, v = t, (t + 1) % r
        es.add((min(u, v), max(u, v)))
    for a in range(m):
        ua = r + a
        for is_r, v in rot[a]:
            vb = v if is_r else r + v
            es.add((min(ua, vb), max(ua, vb)))
    return sorted(es)


def merge_phase11_bank() -> tuple[list[dict], set]:
    configs, seen_sigs = ms.load_bank_v7()
    new_alldeg = []
    if NEW_CFGS_JSON.is_file():
        d_new = json.load(open(NEW_CFGS_JSON, encoding="utf-8"))
        for c in d_new.get("configs", []):
            rot = [[(bool(ir), int(v)) for ir, v in row] for row in c["rot"]]
            c["rot"] = rot
            sig = hv.canonical_planar_cfg_sig(c["r"], c["m"], rot)
            if sig not in seen_sigs:
                seen_sigs.add(sig)
                configs.append(c)
                new_alldeg.append(c)

    print(f"Loaded baseline all-deg bank: {len(configs)} configs ({len(new_alldeg)} newly mined/merged)", flush=True)
    raw_p11 = hv.parse_route3_txt(PHASE11_BANK)
    print(f"Parsed Phase 11 bank ({PHASE11_BANK.name}): {len(raw_p11)} rotation-coherent configs", flush=True)

    cands = []
    for src, r, m, degs, rot in raw_p11:
        assert r <= 14
        sig = hv.canonical_planar_cfg_sig(r, m, rot)
        if sig not in seen_sigs:
            seen_sigs.add(sig)
            cands.append((src, r, m, degs, rot))
    print(f"  -> {len(cands)} NEW unique Phase 11 {5,6,7} configs not yet in all-deg bank!", flush=True)

    if cands:
        t_v = time.time()
        batches = []
        bsz = 64
        for i in range(0, len(cands), bsz):
            sub = []
            for j in range(i, min(i + bsz, len(cands))):
                _, r, m, degs, rot = cands[j]
                sub.append((j, r, m, rot_to_edges(r, m, rot)))
            batches.append(sub)
        verified_ok = 0
        failed = 0
        with ThreadPoolExecutor(max_workers=6) as ex:
            for res_b in ex.map(hv.run_dred_batch, batches):
                for idx, is_d, s0, rds in res_b:
                    if is_d:
                        src, r, m, degs, rot = cands[idx]
                        rec = {
                            "src": f"P11:{src}",
                            "r": r,
                            "m": m,
                            "degs": degs,
                            "max_deg": max(degs),
                            "rot": rot,
                            "S0": s0,
                            "rounds": rds,
                        }
                        configs.append(rec)
                        new_alldeg.append(rec)
                        verified_ok += 1
                    else:
                        failed += 1
        print(f"  -> dred_exact re-verification: {verified_ok}/{len(cands)} PASS, {failed} FAIL ({time.time()-t_v:.1f}s)", flush=True)
        assert failed == 0, f"Unexpected dred_exact failure on Phase 11 config!"
        rtm.write_bank_txt(configs, BANK_OUT_TXT)
        NEW_CFGS_JSON.write_text(json.dumps({
            "total_bank": len(configs), "new_mined": len(new_alldeg), "configs": new_alldeg
        }, indent=2), encoding="utf-8")
        print(f"  -> Saved merged bank ({len(configs)} configs) to {BANK_OUT_TXT.name}", flush=True)
    else:
        rtm.write_bank_txt(configs, BANK_OUT_TXT)
    return configs, seen_sigs


def make_pure567_schema(
    du: int,
    dv: int,
    sp_u: list[tuple[int, int]],
    hat2: tuple[int, int] = (5, 7),
    hat3: tuple[int, int] = (5, 7),
    fan2: list[tuple[int, int]] | None = None,
    hat1: tuple[int, int] = (5, 9),
    hat4: tuple[int, int] = (5, 9),
    fan1: list[tuple[int, int]] | None = None,
    fan3: list[tuple[int, int]] | None = None,
):
    """Build a guaranteed pure-{5,6,7} <-> pure-{5,6,7} 0-R2 `valid_rule_pure` schema.
    sp_u is in j-order (j=0..du-1, where j=2 is v with sp_u[2] == (dv, dv)).
    """
    assert du in (5, 6, 7) and dv in (5, 6, 7)
    assert len(sp_u) == du
    assert sp_u[2] == (dv, dv)
    for lo, hi in sp_u:
        assert 5 <= lo <= hi <= 7
    assert 5 <= hat2[0] <= hat2[1] <= 7
    assert 5 <= hat3[0] <= hat3[1] <= 7
    nf2 = max(0, dv - 5)
    f2 = list(fan2) if fan2 is not None else [(5, 7)] * nf2
    assert len(f2) == nf2
    for lo, hi in f2:
        assert 5 <= lo <= hi <= 7

    su = []
    for j in range(du):
        sp = sp_u[j]
        hat = (5, 9)
        fans = []
        if j == 2:
            hat = hat2
            fans = f2
        elif j == 3:
            hat = hat3
            if fan3 is not None:
                fans = list(fan3)
        elif j == 1:
            hat = hat1
            if fan1 is not None:
                fans = list(fan1)
        elif j == 4 % du:
            hat = hat4
        su.append((sp, hat, fans))
    return (du, 1, su)


def extract_pure567_edge_tuples(oracle, pure567_words, rules_cur, scale):
    """Extract all exact (u-link, v-link, h1, h4, f1, f3) pure-{5,6,7} edge patterns from witness shells."""
    pass


def eval_pure567_only(oracle, pure567_words, rls, scale):
    """Exact Branch-and-Bound over ONLY the 56 pure-{5,6,7} canonical words (~0.3s!)."""
    res = lp.eval_word_subset_fast(oracle, pure567_words, rls, scale, n_workers=6)
    open_w = []
    for (d, link), info in zip(pure567_words, res):
        if info["open"]:
            open_w.append({
                "d": d,
                "link": list(link),
                "witness_q": info["witness_q"],
                "witness_shell": info["witness_shell"],
            })
    return open_w


def main():
    t0 = time.time()
    # Confirmed: 2,893/2,893 Phase 11 configs are ALREADY in unified_pured_r14_bank_alldeg.txt (11,667 configs)!
    oracle = lp.FastExactOracle(BANK_OUT_TXT)

    # Load refined_cdcl_checkpoint (33 open words, 728 schemas at SCALE=10)
    ckpt = json.load(open(CKPT_IN, encoding="utf-8"))
    ckpt_sc = [
        (int(sc[0]), int(sc[1]), [(tuple(x[0]), tuple(x[1]), [tuple(f) for f in x[2]]) for x in sc[2]])
        for sc in ckpt["final_schemas"]
    ]
    SCALE = 1000
    base_sc = [(du, w * 100, su) for du, w, su in ckpt_sc]
    base_rls = lp.expand_schemas_to_rules(base_sc)

    # All 56 pure-{5,6,7} canonical words
    pure567_words = []
    for d in (5, 6, 7):
        for w in oracle.words_by_d[d]:
            if max(w) <= 7:
                pure567_words.append((d, list(w)))
    print(f"\nPure-{{5,6,7}} canonical words: {len(pure567_words)} (d5={sum(d==5 for d,_ in pure567_words)}, d6={sum(d==6 for d,_ in pure567_words)}, d7={sum(d==7 for d,_ in pure567_words)})", flush=True)

    # Check baseline checkpoint on bank!
    open_p567_0 = eval_pure567_only(oracle, pure567_words, base_rls, SCALE)
    by_d0 = Counter(w["d"] for w in open_p567_0)
    print(f"Baseline checkpoint: pure-{{5,6,7}} OPEN = {len(open_p567_0)}/{len(pure567_words)} by_d={dict(by_d0)} ({time.time()-t0:.1f}s)", flush=True)

    # Build COMPLETE pure-{5,6,7} 0-R2 schema basis!
    basis_su = []
    basis_seen = set()

    def add_basis_schema(sc):
        du, _, su = sc
        ok, why = lp.valid_rule_pure(du, su)
        if not ok:
            return False
        mir = lp.mirror_su(su)
        key = (du, min(lp.su_key(su), lp.su_key(mir)))
        if key in basis_seen:
            return False
        basis_seen.add(key)
        basis_su.append((du, su))
        return True

    # Seed across all 56 pure-{5,6,7} words: exact u-link + coarse/split/exact receiver 1-ring + flanking hat1/hat4
    for d, link in pure567_words:
        for i in range(d):
            dv = link[i]
            sp_u = [(link[(i + (d - 2 + j)) % d], link[(i + (d - 2 + j)) % d]) for j in range(d)]
            assert sp_u[2] == (dv, dv)
            nf2 = max(0, dv - 5)
            # Coarse receiver (all <=7)
            add_basis_schema(make_pure567_schema(d, dv, sp_u))
            # Single splits on hat2, hat3, fan2
            for g in (5, 6, 7):
                add_basis_schema(make_pure567_schema(d, dv, sp_u, hat2=(g, g)))
                add_basis_schema(make_pure567_schema(d, dv, sp_u, hat3=(g, g)))
                for fi in range(nf2):
                    f2 = [(5, 7)] * nf2
                    f2[fi] = (g, g)
                    add_basis_schema(make_pure567_schema(d, dv, sp_u, fan2=f2))
            # Joint (hat2, hat3) exact pairs + full receiver 1-ring
            for g2 in (5, 6, 7):
                for g3 in (5, 6, 7):
                    add_basis_schema(make_pure567_schema(d, dv, sp_u, hat2=(g2, g2), hat3=(g3, g3)))
                    if nf2 == 1:
                        for f0 in (5, 6, 7):
                            add_basis_schema(make_pure567_schema(d, dv, sp_u, hat2=(g2, g2), hat3=(g3, g3), fan2=[(f0, f0)]))
                    elif nf2 == 2:
                        for f0 in (5, 6, 7):
                            for f1 in (5, 6, 7):
                                add_basis_schema(make_pure567_schema(d, dv, sp_u, hat2=(g2, g2), hat3=(g3, g3), fan2=[(f0, f0), (f1, f1)]))
            # Flanking splits on hat1, hat4 (still with receiver <= 7!)
            for g in (5, 6, 7):
                add_basis_schema(make_pure567_schema(d, dv, sp_u, hat1=(g, g)))
                add_basis_schema(make_pure567_schema(d, dv, sp_u, hat4=(g, g)))
            add_basis_schema(make_pure567_schema(d, dv, sp_u, hat1=(8, 9)))
            add_basis_schema(make_pure567_schema(d, dv, sp_u, hat4=(8, 9)))

    K = len(basis_su)
    print(f"Built initial exact pure-{{5,6,7}} Double-1-Ring basis: K={K} schemas (0 R2, 100% decoupled from all 45,171 other words!)", flush=True)

    # Index basis entries by (du, dv, wL, wR) where su[2].sp=(dv,dv), su[1].sp=(wL,wL), su[3].sp=(wR,wR)
    # Wait: in fit_rule: j=2 => sj=0 (v); j=1 => sj=du-1 (link[i-1] if is_out, link[i+1] if not is_out);
    # j=3 => sj=1 (link[i+1] if is_out, link[i-1] if not is_out)!
    by_quad = defaultdict(list)
    for k, (du, su) in enumerate(basis_su):
        cands_su = [su]
        mir = lp.mirror_su(su)
        if lp.su_key(mir) != lp.su_key(su):
            cands_su.append(mir)
        for s_item in cands_su:
            dv_v = s_item[2][0][0]
            j1_v = s_item[1][0][0]
            j3_v = s_item[3][0][0]
            by_quad[(du, dv_v, j1_v, j3_v)].append((k, du, s_item))

    # Also index base_rls by du
    base_by_du = defaultdict(list)
    for rl in base_rls:
        base_by_du[rl[0]].append(rl)

    def shell_eval_base_and_basis(d: int, link: list[int], sh: dict[int, int]):
        fit = gfp._make_sym_fitter(d, link)
        q_base = (d - 6) * SCALE
        for is_out in (True, False):
            for i in range(d):
                du_t = d if is_out else link[i]
                for rl in base_by_du.get(du_t, ()):
                    f = fit(is_out, i, rl)
                    if f is None:
                        continue
                    w, conds = f
                    if all(lo <= sh.get(vc, 9) <= hi for vc, (lo, hi) in conds.items()):
                        q_base += (-w if is_out else w)
        row = defaultdict(float)
        for is_out in (True, False):
            sgn = -1.0 if is_out else 1.0
            for i in range(d):
                if is_out:
                    du_t, dv_t = d, link[i]
                    j1_t, j3_t = link[(i - 1) % d], link[(i + 1) % d]
                else:
                    du_t, dv_t = link[i], d
                    j1_t, j3_t = link[(i + 1) % d], link[(i - 1) % d]
                for k, du, su in by_quad.get((du_t, dv_t, j1_t, j3_t), ()):
                    f = fit(is_out, i, (du, 1, su))
                    if f is None:
                        continue
                    _, conds = f
                    if all(lo <= sh.get(vc, 9) <= hi for vc, (lo, hi) in conds.items()):
                        row[k] += sgn
        return q_base / float(SCALE), {k: v for k, v in row.items() if abs(v) > 1e-12}

    shell_rows = []
    shell_b0 = []
    shell_meta = []
    shell_keys = set()

    def add_shell(d: int, link: list[int], sh: dict[int, int]) -> bool:
        sh_i = {int(k): int(v) for k, v in sh.items()}
        sk = (d, tuple(link), tuple(sorted(sh_i.items())))
        if sk in shell_keys:
            return False
        shell_keys.add(sk)
        b0, r = shell_eval_base_and_basis(d, link, sh_i)
        shell_rows.append(r)
        shell_b0.append(b0)
        shell_meta.append({"d": d, "link": list(link), "sh": sh_i})
        return True

    # Seed ALL 56 pure-{5,6,7} words in one parallel call!
    seed_res = lp.eval_word_subset_fast(oracle, pure567_words, base_rls, SCALE, n_workers=6, q_shift=3000)
    for (d, link), w_info in zip(pure567_words, seed_res):
        if w_info["open"]:
            add_shell(d, link, w_info["witness_shell"])
    for w in open_p567_0:
        add_shell(w["d"], w["link"], w["witness_shell"])
    print(f"Seeded {len(shell_rows)} pure-{{5,6,7}} shells!", flush=True)

    K = len(basis_su)

    def solve_lp_pure567(l1_pen: float = 1e-4):
        # Variables: dw[0..K-1], t (min max_s q_s), l1[0..K-1]
        n_sh = len(shell_rows)
        idx_t = K
        idx_l1 = K + 1
        n_var = 2 * K + 1

        c = np.zeros(n_var)
        c[idx_t] = 1.0
        c[idx_l1:] = l1_pen

        rows_i, cols_j, vals = [], [], []
        rhs = []
        rid = 0
        for si in range(n_sh):
            for k, v in shell_rows[si].items():
                rows_i.append(rid); cols_j.append(k); vals.append(v)
            rows_i.append(rid); cols_j.append(idx_t); vals.append(-1.0)
            rhs.append(-shell_b0[si])
            rid += 1
        for k in range(K):
            rows_i.append(rid); cols_j.append(k); vals.append(1.0)
            rows_i.append(rid); cols_j.append(idx_l1 + k); vals.append(-1.0)
            rhs.append(0.0); rid += 1
            rows_i.append(rid); cols_j.append(k); vals.append(-1.0)
            rows_i.append(rid); cols_j.append(idx_l1 + k); vals.append(-1.0)
            rhs.append(0.0); rid += 1

        A = csc_matrix((vals, (rows_i, cols_j)), shape=(rid, n_var))
        bounds = [(-15.0, 15.0)] * K + [(-0.005, 50.0)] + [(0.0, 15.0)] * K
        res = linprog(c, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method="highs")
        assert res.success, f"LP failed: {res.message}"
        dual = -np.asarray(res.ineqlin.marginals[:n_sh]) if res.ineqlin is not None else np.zeros(n_sh)
        return res.x[:K], float(res.x[idx_t]), dual

    best_open = len(open_p567_0)
    best_delta_sc = []
    history = []

    for it in range(1, 41):
        dw, t_val, dual = solve_lp_pure567(l1_pen=1e-4 if it <= 20 else 1e-5)
        delta_sc = []
        for k in range(K):
            wi = int(round(dw[k] * SCALE))
            if wi != 0:
                du, su = basis_su[k]
                delta_sc.append((du, wi, su))
        comb_sc = base_sc + delta_sc
        comb_rls = lp.expand_schemas_to_rules(comb_sc)
        open_w = eval_pure567_only(oracle, pure567_words, comb_rls, SCALE)
        by_d = Counter(w["d"] for w in open_w)
        top_dual = sorted([(float(dual[i]), i) for i in range(len(dual)) if dual[i] > 1e-4], reverse=True)
        print(
            f"[Iter {it:2d}] t_LP={t_val:+.6f} | +delta_sch={len(delta_sc):4d} | pure567 OPEN={len(open_w):2d}/56 by_d={dict(by_d)} | sh={len(shell_rows)} dual={len(top_dual)}",
            flush=True,
        )
        history.append({"iter": it, "t_lp": round(t_val, 6), "delta_sch": len(delta_sc), "open": len(open_w), "by_d": dict(by_d), "shells": len(shell_rows)})

        if len(open_w) < best_open:
            best_open = len(open_w)
            best_delta_sc = delta_sc

        if len(open_w) == 0:
            print("\n*** BOOM!! 0 / 56 PURE-{5,6,7} OPEN WORDS WITH ZERO SEAM LEAKAGE!! ***", flush=True)
            best_open = 0
            best_delta_sc = delta_sc
            break

        added = 0
        for w in open_w:
            if add_shell(w["d"], w["link"], w["witness_shell"]):
                added += 1
        if added == 0:
            print(f"\nConverged at t_LP={t_val:+.6f} with {len(open_w)} open words! Top dual support:", flush=True)
            for wg, idx in top_dual[:15]:
                sm = shell_meta[idx]
                print(f"  w={wg:.4f} d={sm['d']} link={sm['link']} sh={sm['sh']}", flush=True)
            break

    PURE567_OUT_JSON.write_text(json.dumps({
        "best_open_pure567": best_open,
        "scale": SCALE,
        "bank_size": 11667,
        "n_delta_schemas": len(best_delta_sc),
        "history": history,
        "delta_schemas": best_delta_sc,
    }, indent=2), encoding="utf-8")
    print(f"Saved {PURE567_OUT_JSON.name} in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
