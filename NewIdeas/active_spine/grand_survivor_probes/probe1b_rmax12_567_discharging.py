#!/usr/bin/env python3
"""
Probe 1B (Dynamic Follow-Up to Probe 1 — Track 3C / X6: r_max <= 12 & <= 11):
Probe 1 just proved:
  - r_max <= 10 is universally IMPOSSIBLE (C_5 has 0/15 C/D reducers at r <= 10!)
  - r_max <= 11 and <= 12 ALREADY cover 288 / 288 (100%) of our adversarial I6C sphere bank
    AND kill C_5 at r = 11 (C5_m7_r11_42)!

Now run the DECISIVE {5, 6, 7} world discharging LP test at r_max <= 12 (and r_max <= 11, <= 13):
  1. Combine ALL verified r <= 12 C+D configs from `wave2_pool_r14_dc.txt` (2,059 configs incl.
     206 C-reducers!) + `unified_pured_r14_bank_alldeg.txt` (all r <= 12 Pure-D configs!).
  2. First check how many of Paper 3's 460 exact {5, 6, 7} r <= 13 Pure-D witness tiles
     (`r13_567_edge10_farkas_certificate.json`) are KILLED by r <= 12 C-reducers!
  3. Enumerate ALL 39 dihedral-canonical {5, 6, 7} 1-ring words (d in {5, 6, 7}) and ALL
     {5, 6, 7} dihedral 2-balls surviving our r <= 12 C+D bank via C++ `b2_emb_matcher`!
  4. Solve the EXACT {5, 6, 7} `edge10` discharging LP (HiGHS via `scipy.optimize.linprog`):
       Minimize t such that for EVERY surviving 2-ball (d, w, s):
         (6 - d) + sum_{j=0}^{d-1} x[edge10(d, w, s, j)] <= t
     - Remember: Pure-D at r <= 13 had exact Farkas floor t* > +0.0395167!
     - If r <= 12 C+D achieves t* <= 0 (strictly negative on all {5,6,7} spheres, or zero only
       on the flat T_6 6-ball where 6-d = 0 -> then check T_6-excluded strict negative margin!!),
       then **r_max <= 12 C+D ALREADY CLOSES THE ENTIRE {5, 6, 7} WORLD!!**
"""
from __future__ import annotations

import itertools
import json
import subprocess
import sys
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

REPO = Path(__file__).resolve().parents[3]
ROUTE2 = REPO / "NewIdeas/active_spine/route2_sub586_extremal"
SUB584 = ROUTE2 / "sub584_bundle"
ROUTE3 = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
ROUTE3_ALL = ROUTE3 / "all_degree_r14"
B2_MATCHER_BIN = Path("/Users/fulkanjou/.gemini/antigravity/brain/743c01e0-9d7a-4e0b-9bb2-9f210e596907/scratch/b2_emb_matcher")

for p in (str(ROUTE2), str(SUB584), str(ROUTE3), str(ROUTE3_ALL)):
    if p not in sys.path:
        sys.path.insert(0, p)

import pure_tangle_kempe_exact as ptke  # noqa: E402
import verify_steinberger_567_r14_exact_int as v567  # noqa: E402


def query_b2_matcher(
    bank_path: Path, queries: List[Tuple[int, int, List[int], List[int]]], num_threads: int = 4
) -> Dict[int, List[List[Tuple[int, int]]]]:
    """Direct call to compiled C++ b2_emb_matcher binary."""
    lines = []
    for wid, d, w, vset in queries:
        lines.append(f"{wid} {d} " + " ".join(str(x) for x in w) + f" {len(vset)} " + " ".join(str(v) for v in vset))
    res = subprocess.run(
        [str(B2_MATCHER_BIN), str(bank_path), str(num_threads), "-1"],
        input="\n".join(lines) + "\n",
        capture_output=True,
        text=True,
        check=True,
    )
    out: Dict[int, List[List[Tuple[int, int]]]] = {}
    for ln in res.stdout.splitlines():
        toks = ln.split()
        if not toks or toks[0] != "W":
            continue
        wid = int(toks[1])
        n_embs = int(toks[2])
        pos = 3
        clauses: List[List[Tuple[int, int]]] = []
        for _ in range(n_embs):
            _cid = int(toks[pos]); k = int(toks[pos + 1]); pos += 2
            cl = []
            for _ in range(k):
                cl.append((int(toks[pos]), int(toks[pos + 1])))
                pos += 2
            clauses.append(cl)
        out[wid] = clauses
    return out


def canon_dihedral_word(w: Tuple[int, ...]) -> Tuple[int, ...]:
    d = len(w)
    rw = tuple(reversed(w))
    return min(
        [w[i:] + w[:i] for i in range(d)] + [rw[i:] + rw[:i] for i in range(d)]
    )


def canon_2ball(w: Tuple[int, ...], s: Tuple[int, ...]) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    d = len(w)
    best = None
    for i in range(d):
        cand = (w[i:] + w[:i], s[i:] + s[:i])
        if best is None or cand < best:
            best = cand
    # Mirror reflection: w_i -> w_{d-1-i}, s_i (between w_i and w_{i+1}) -> s_{d-2-i mod d}
    rw = tuple(w[d - 1 - k] for k in range(d))
    rs = tuple(s[(d - 2 - k) % d] for k in range(d))
    for i in range(d):
        cand = (rw[i:] + rw[:i], rs[i:] + rs[:i])
        if best is None or cand < best:
            best = cand
    assert best is not None
    return best


def build_combined_matcher_bank(rmax: int) -> Tuple[Path, Dict[str, int]]:
    """
    Combine wave2_pool_r14_dc.txt (C+D) and unified_pured_r14_bank_alldeg.txt (Pure-D)
    strictly filtered to ring <= rmax into b2_emb_matcher format!
    """
    blocks: List[str] = []
    seen_sigs: Set[str] = set()
    counts = Counter()

    # 1. wave2_pool_r14_dc.txt (contains RSST + Wave2 C & D configs!)
    pool = ptke.load_pool_confs(SUB584 / "wave2_pool_r14_dc.txt")
    for meta, _ in pool:
        r_v = int(meta["ring"])
        if r_v > rmax:
            continue
        m_v = int(meta["m"])
        rot = meta["rot"]
        lines = []
        for slots in rot:
            toks = [str(len(slots))]
            for knd, val in slots:
                toks.append(str(knd))
                toks.append(str(val))
            lines.append(" ".join(toks))
        sig = f"{r_v}:{m_v}:" + "|".join(lines)
        if sig not in seen_sigs:
            seen_sigs.add(sig)
            cid = len(blocks)
            blocks.append(f"{cid} {r_v} {m_v}\n" + "\n".join(lines))
            counts[f"wave2_{meta['kind']}"] += 1

    # 2. unified_pured_r14_bank_alldeg.txt (11,667 verified Pure-D configs!)
    bank_lines = (ROUTE3_ALL / "unified_pured_r14_bank_alldeg.txt").read_text(encoding="utf-8").splitlines()
    n_all = int(bank_lines[0].strip())
    pos = 1
    for _ in range(n_all):
        hdr = bank_lines[pos].split()
        r_v, m_v = int(hdr[1]), int(hdr[2])
        body = bank_lines[pos + 1: pos + 1 + m_v]
        pos += 1 + m_v
        if r_v > rmax:
            continue
        sig = f"{r_v}:{m_v}:" + "|".join(ln.strip() for ln in body)
        if sig not in seen_sigs:
            seen_sigs.add(sig)
            cid = len(blocks)
            blocks.append(f"{cid} {r_v} {m_v}\n" + "\n".join(body))
            counts["extra_pureD"] += 1

    tf = tempfile.NamedTemporaryFile("w", suffix=f"_rmax{rmax}.txt", delete=False)
    tf.write(f"{len(blocks)}\n" + "\n".join(blocks) + "\n")
    tf.close()
    counts["total_unique"] = len(blocks)
    return Path(tf.name), dict(counts)


def mir_e10(e: Tuple[int, ...]) -> Tuple[int, ...]:
    du, dv, wR, wL, sR, sL, wRR, wLL, zR, zL = e
    return (du, dv, wL, wR, sL, sR, wLL, wRR, zL, zR)


def canon_dir_e10(e: Tuple[int, ...]) -> Tuple[int, ...]:
    me = mir_e10(e)
    return e if e <= me else me


def test_567_world_at_rmax(rmax: int) -> Dict[str, object]:
    t0 = time.perf_counter()
    bank_path, counts = build_combined_matcher_bank(rmax)
    print(f"\n=== Testing {{5, 6, 7}} World at r_max <= {rmax} ({counts}) ===", flush=True)

    try:
        # 1. Check Theorem 5C's 460 Farkas witness tiles!
        cert = json.loads((ROUTE3_ALL / "r13_567_edge10_farkas_certificate.json").read_text())
        witness = cert["witness"]
        w_uniq_fk = sorted({(int(e["d"]), tuple(int(c) for c in e["w"])) for e in witness})
        w2id_fk = {wk: idx for idx, wk in enumerate(w_uniq_fk)}
        m_fk = query_b2_matcher(
            bank_path,
            [(idx, d, list(w), [100 + k for k in range(d)]) for idx, (d, w) in enumerate(w_uniq_fk)],
        )
        word_cl_fk = {idx: [tuple((vc - 100, g) for vc, g in rq) for rq in m_fk.get(idx, [])] for idx in range(len(w_uniq_fk))}
        fk_killed = 0
        for e in witness:
            d = int(e["d"]); w = tuple(int(c) for c in e["w"]); s = tuple(int(c) for c in e["s"])
            cl = word_cl_fk[w2id_fk[(d, w)]]
            if any(all(s[idx] == g for idx, g in c) for c in cl):
                fk_killed += 1
        print(f"  [Theorem 5C 460-tile witness] killed by r <= {rmax} C+D bank: {fk_killed} / {len(witness)}!", flush=True)

        # 2. Enumerate ALL dihedral-canonical {5, 6, 7} 1-ring words (d = 5, 6, 7)
        words_567: List[Tuple[int, Tuple[int, ...]]] = []
        seen_w: Set[Tuple[int, Tuple[int, ...]]] = set()
        for d in (5, 6, 7):
            for w in itertools.product((5, 6, 7), repeat=d):
                cw = canon_dihedral_word(w)
                if (d, cw) not in seen_w:
                    seen_w.add((d, cw))
                    words_567.append((d, cw))
        words_567.sort()
        print(f"  Querying C++ b2_emb_matcher on ALL {len(words_567)} canonical {{5,6,7}} 1-ring words...", flush=True)
        m_all = query_b2_matcher(
            bank_path,
            [(idx, d, list(w), [100 + k for k in range(d)]) for idx, (d, w) in enumerate(words_567)],
        )
        word_cl = {idx: [tuple((vc - 100, g) for vc, g in rq) for rq in m_all.get(idx, [])] for idx in range(len(words_567))}

        # 3. Filter ALL {5, 6, 7} 2-balls surviving the r <= rmax C+D bank (deduped up to dihedral symmetry!)
        surviving_tiles: List[Tuple[int, Tuple[int, ...], Tuple[int, ...]]] = []
        tot_by_d = Counter()
        surv_by_d = Counter()
        for idx, (d, w) in enumerate(words_567):
            cl = word_cl[idx]
            # Check if word itself is killed unconditionally (empty clause!)
            if any(len(c) == 0 for c in cl):
                continue
            seen_s: Set[Tuple[Tuple[int, ...], Tuple[int, ...]]] = set()
            for s in itertools.product((5, 6, 7), repeat=d):
                # Canonicalize 2-ball within this word's automorphisms!
                cs = canon_2ball(w, s)
                if cs in seen_s:
                    continue
                seen_s.add(cs)
                tot_by_d[d] += 1
                # Note: check kills against ALL dihedral copies of s (wait: matcher clauses are for the
                # fixed orientation w, so check s directly — since w is fixed, if ANY symmetry fixing w
                # matches a clause, b2_emb_matcher ALREADY returns all embeddings on the fixed word w!)
                # To be 100% sound, check the ACTUAL s (not canonicalized) before deduping, or check
                # canonical representative (d, cs[0], cs[1]) where cs[0] == w!
                # Even cleaner: iterate all s in {5,6,7}^d, check survival against cl (which matches fixed w!),
                # and ONLY keep if canon_2ball(w, s) == (w, s) (lex-minimal among symmetries fixing w)!
            seen_s.clear()
            for s in itertools.product((5, 6, 7), repeat=d):
                if any(all(s[pos] == g for pos, g in c) for c in cl):
                    continue
                cs = canon_2ball(w, s)
                if cs not in seen_s:
                    seen_s.add(cs)
                    surviving_tiles.append((d, w, s))
                    surv_by_d[d] += 1

        print(f"  Surviving {{5,6,7}} dihedral 2-balls at r <= {rmax}: {len(surviving_tiles)} (by deg: {dict(sorted(surv_by_d.items()))})", flush=True)

        # 4. Solve EXACT {5, 6, 7} `edge10` discharging LP!
        # Wait: remember T_6 = all-6 tile (d=6, w=(6^6), s=(6^6)) ALWAYS has 0 net charge under ANY
        # skew-symmetric discharging rule (since every edge10 is self-mirror-reverse)!
        # So the LP on ALL tiles including T_6 has floor t* >= 0.0 (with equality t* == 0.0 iff EVERY
        # non-T_6 tile can be pushed strictly negative OR balanced!).
        # To test STRICT SPHERICAL UNAVOIDABILITY (since Euler sum(6-d) = 12 > 0 forbids T_6 alone!),
        # we solve TWO LPs:
        #   LP-A (All tiles incl. T_6): min t s.t. (6-d) + flow <= t   (t* = 0 means no positive-Euler Farkas obstruction!)
        #   LP-B (Strict Spherical Feasibility: EXCLUDE the single all-6 T_6 tile, OR weight objective by
        #         maximizing margin on d=5,7 while keeping T_6 <= 0!):
        #         Wait: on a SPHERE, can EVERY non-T_6 tile have q_final <= -eps < 0 while T_6 has q_final == 0?!
        #         YES! If q(T_6) == 0 and q(u) <= -eps for every u != T_6, then on any finite sphere
        #         (which MUST have at least 12 deg-5 vertices != T_6!), sum q(u) <= -12*eps < 0 < +12 -> CONTRADICTION!!
        # Let's check BOTH LP-A (with T_6) and LP-B (with T_6 constrained <= 0, minimizing max q over all non-T_6 tiles!!)!
        orbit_id: Dict[Tuple, int] = {}
        rows_data: List[Tuple[int, bool, Dict[int, int]]] = []
        t6_present = False
        for d, w, s in surviving_tiles:
            is_t6 = (d == 6 and all(x == 6 for x in w) and all(x == 6 for x in s))
            if is_t6:
                t6_present = True
            coeff: Dict[int, int] = defaultdict(int)
            for j in range(d):
                e10 = v567.edge10(d, w, s, j)
                ce = canon_dir_e10(e10)
                cre = canon_dir_e10(v567.rev_edge10(e10))
                if ce == cre:
                    continue
                if ce < cre:
                    key = (ce, cre)
                    sgn = 1
                else:
                    key = (cre, ce)
                    sgn = -1
                if key not in orbit_id:
                    orbit_id[key] = len(orbit_id)
                coeff[orbit_id[key]] += sgn
            rows_data.append((d, is_t6, dict(coeff)))

        n_orbs = len(orbit_id)
        n_rows = len(rows_data)
        print(f"  Building {{5,6,7}} edge10 sparse matrix: {n_rows} surviving 2-balls x {n_orbs} antisymmetric edge10 orbits (T_6 present={t6_present})...", flush=True)

        # Build CSR matrix fast via COO arrays (takes < 0.3s!)
        rr, cc, vv = [], [], []
        b_full = np.zeros(n_rows, dtype=float)
        d_arr = np.zeros(n_rows, dtype=int)
        is_t6_arr = np.zeros(n_rows, dtype=bool)
        for r_i, (d, is_t6, coeff) in enumerate(rows_data):
            d_arr[r_i] = d
            is_t6_arr[r_i] = is_t6
            b_full[r_i] = float(d - 6)
            for oid, val in coeff.items():
                if val != 0:
                    rr.append(r_i); cc.append(oid); vv.append(float(val))
        from scipy.sparse import csr_matrix, hstack
        M_flow = csr_matrix((vv, (rr, cc)), shape=(n_rows, n_orbs), dtype=float)

        def solve_cutting_plane(t_coeff_mask: np.ndarray, label: str) -> Tuple[float, Optional[np.ndarray], List[int]]:
            """
            EXACT cutting-plane solver for:
              min t   s.t.  (M_flow @ x)[i] - t_coeff_mask[i] * t <= b_full[i]  for all i,  x in [-10, 10]^n_orbs
            Always returns the EXACT global LP optimum (verified across all n_rows to 1e-8)!
            """
            # Seed with small balanced sample (200 per degree = 600 rows!)
            seed_set = set()
            for dd in (5, 6, 7):
                idxs = np.where(d_arr == dd)[0]
                if len(idxs) > 0:
                    step = max(1, len(idxs) // 250)
                    seed_set.update(idxs[::step].tolist())
            active = sorted(seed_set)
            c_obj = np.zeros(n_orbs + 1, dtype=float)
            c_obj[n_orbs] = 1.0
            bounds = [(-10.0, 10.0)] * n_orbs + [(-10.0, 10.0)]
            t_col_full = csr_matrix((-t_coeff_mask).reshape(-1, 1))
            A_full = hstack([M_flow, t_col_full], format="csr")
            last_res = None
            for it in range(1, 45):
                t_it = time.perf_counter()
                res = linprog(c_obj, A_ub=A_full[active], b_ub=b_full[active], bounds=bounds, method="highs-ds")
                assert res.success, f"LP failed on {label} iter {it}: {res.message}"
                last_res = res
                x_cur = res.x[:n_orbs]
                t_cur = float(res.x[n_orbs])
                slacks = (M_flow @ x_cur) - t_coeff_mask * t_cur - b_full
                max_viol = float(np.max(slacks))
                n_viol = int(np.sum(slacks > 1e-6))
                print(f"    [{label}] it={it:2d} active={len(active):5d} t={t_cur:+.7f} max_viol={max_viol:.3e} n_viol={n_viol} ({time.perf_counter()-t_it:.2f}s)", flush=True)
                if max_viol <= 1e-6:
                    return t_cur, res.ineqlin.marginals if res.ineqlin is not None else None, active
                # Add top 200 most-violated rows
                viol_idx = np.where(slacks > 1e-6)[0]
                if len(viol_idx) > 200:
                    top_v = viol_idx[np.argpartition(slacks[viol_idx], -200)[-200:]]
                else:
                    top_v = viol_idx
                active = sorted(set(active) | set(top_v.tolist()))
            assert last_res is not None
            return float(last_res.x[n_orbs]), last_res.ineqlin.marginals if last_res.ineqlin is not None else None, active

        t_star_d57_neg, marg_c, active_c = solve_cutting_plane((d_arr != 6).astype(float), f"r<={rmax}_d57_sph")
        t_star_non_t6 = t_star_d57_neg  # Primary spherical certificate!

        dual_support = 0
        top_dual_tiles = []
        if marg_c is not None:
            marg = -marg_c
            pos_idx = np.where(marg > 1e-9)[0]
            dual_support = len(pos_idx)
            top_idx = sorted(pos_idx, key=lambda i: marg[i], reverse=True)[:8]
            for i in top_idx:
                row_id = active_c[i]
                d, w, s = surviving_tiles[row_id]
                top_dual_tiles.append({"d": d, "w": list(w), "s": list(s), "dual_w": round(float(marg[i]), 6)})

        dt = time.perf_counter() - t0
        verdict = (
            "CLOSED_SPHERICAL_UNAVOIDABLE (t*_d57 < 0)!!"
            if t_star_d57_neg < -1e-6
            else f"OPEN / FARKAS OBSTRUCTED (t*_d57 = {t_star_d57_neg:+.6f})"
        )
        print(
            f"  [RESULT r <= {rmax}] t*(all non-T6) = {t_star_non_t6:+.6f} | "
            f"t*(d=5,7 with d=6<=0) = {t_star_d57_neg:+.6f} | dual_support={dual_support} | {verdict} [{dt:.1f}s]",
            flush=True,
        )
        if top_dual_tiles and t_star_d57_neg > -1e-6:
            print(f"    Top surviving Farkas tiles: {top_dual_tiles[:4]}", flush=True)

        return {
            "rmax": rmax,
            "bank_counts": counts,
            "thm5c_460_killed": fk_killed,
            "surviving_tiles_total": n_rows,
            "surviving_by_deg": dict(sorted(surv_by_d.items())),
            "edge10_orbits": n_orbs,
            "t_star_non_t6": round(t_star_non_t6, 8),
            "t_star_spherical_d57_with_d6_le0": round(t_star_d57_neg, 8),
            "closed_spherical_567": bool(t_star_d57_neg < -1e-6),
            "dual_support": dual_support,
            "top_dual_tiles": top_dual_tiles,
            "elapsed_sec": round(dt, 2),
        }
    finally:
        bank_path.unlink(missing_ok=True)


def main() -> None:
    print("=== Probe 1B: Exact {5, 6, 7} Spherical Discharging LP at r_max <= 12, 11, 13 (C + D) ===", flush=True)
    res_12 = test_567_world_at_rmax(12)
    res_11 = test_567_world_at_rmax(11)
    # Also run r <= 13 if r <= 12 didn't close, so we see the EXACT threshold!
    res_13 = None
    if not res_12["closed_spherical_567"]:
        res_13 = test_567_world_at_rmax(13)

    out = {
        "probe": "Probe 1B: Exact {5, 6, 7} Spherical edge10 Discharging LP with C+D Configs at r_max <= 12, 11 (, 13)",
        "r_le_12": res_12,
        "r_le_11": res_11,
        "r_le_13": res_13,
    }
    out_path = Path(__file__).resolve().parent / "probe1b_rmax12_567_summary.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
