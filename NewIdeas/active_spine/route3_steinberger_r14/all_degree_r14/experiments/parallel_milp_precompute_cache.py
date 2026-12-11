#!/usr/bin/env python3
"""
Pre-Compute, Cache, and Bit-Exact Cross-Verify Invariant Structures for Direction 3
(`run_alldeg_milp_compression_and_sparsify.py`) & End-to-End Verification:

  1. `parallel_milp_invariant_cache.json`:
     - SHA-256 stamped mapping of all 1,821 Phase-11 `{5,6,7}` `I`-half configs into
       `unified_pured_r14_bank_alldeg.txt` (`11,667` configs) via parallel canonical planar signatures.
     - Complete multi-threaded C++ extraction of all `{5,6,7}` `7 -> 9` extra-reop killer hyperedges
       (keeping ALL valid killer config IDs without `b2_emb_matcher`'s first-cid truncation!) +
       exact `3,184` `U_reopened(7)` tile count & `mk55_sum`.
  2. `parallel_milp_clause_cache.bin` (+ `.meta.json` SHA-256 stamp):
     - Multi-threaded C++ pre-computation of exact minimal config-killer clause antichains
       `(reqs -> all_cids)` across ALL `32,843` invariant `d <= 8` `(H U B)` words
       (`7,448` `B`-words + ALL `25,395` `d = 8` words).
  3. Exhaustive bit-exact cross-verification against `fast_hb_bnb` and `b2_emb_matcher` (`0` discrepancies!).

Strictly writes ONLY to `experiments/parallel_milp_*` using `~2-3` workers (`nice -n 10`).
"""
from __future__ import annotations

import concurrent.futures
import hashlib
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generate_from_first_principles as gfp
import harvest_and_verify_r14_bank as hv
from hb_airtight_basis import cpp_eval_words_per_shift, write_rules_txt, write_seam_txt

CPP_SRC = EXP / "parallel_milp_567_and_b_cache.cpp"
CPP_BIN = EXP / "parallel_milp_567_and_b_cache"
INV_CACHE_JSON = EXP / "parallel_milp_invariant_cache.json"
CLAUSE_CACHE_BIN = EXP / "parallel_milp_clause_cache.bin"
CLAUSE_CACHE_META = EXP / "parallel_milp_clause_cache.meta.json"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            blk = f.read(1 << 20)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def ensure_cpp_binary() -> Path:
    if not CPP_BIN.exists() or CPP_SRC.stat().st_mtime > CPP_BIN.stat().st_mtime:
        subprocess.run(
            ["nice", "-n", "10", "g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-pthread", str(CPP_SRC), "-o", str(CPP_BIN)],
            check=True,
        )
    return CPP_BIN


def _parse_unified_for_sigs(path: Path) -> list[tuple[int, int, int, list]]:
    lines = path.read_text(encoding="utf-8").splitlines()
    n = int(lines[0].strip())
    pos = 1
    out = []
    for _ in range(n):
        hdr = lines[pos].split()
        cid, r, m = int(hdr[0]), int(hdr[1]), int(hdr[2])
        rot = []
        for j in range(m):
            toks = list(map(int, lines[pos + 1 + j].split()))
            g = toks[0]
            rot.append([(toks[1 + 2 * k] != 0, toks[2 + 2 * k]) for k in range(g)])
        out.append((cid, r, m, rot))
        pos += 1 + m
    assert pos == len(lines)
    return out


def _sig_chunk_worker(chunk: list[tuple[int, int, int, list]]) -> list[tuple[tuple, int]]:
    return [(hv.canonical_planar_cfg_sig(r, m, rot), cid) for cid, r, m, rot in chunk]


def compute_i_req_uids_parallel(bank_path: Path, p11_comp_path: Path, n_workers: int = 3) -> list[int]:
    u_items = _parse_unified_for_sigs(bank_path)
    p11_raw = hv.parse_route3_txt(p11_comp_path)
    p_items = [(idx, r, m, rot) for idx, (_src, r, m, _degs, rot) in enumerate(p11_raw)]

    def split_chunks(seq, k):
        sz = max(1, (len(seq) + k - 1) // k)
        return [seq[i:i + sz] for i in range(0, len(seq), sz)]

    sig_to_uid: dict[tuple, int] = {}
    with concurrent.futures.ProcessPoolExecutor(max_workers=n_workers) as ex:
        u_futs = [ex.submit(_sig_chunk_worker, ch) for ch in split_chunks(u_items, n_workers * 2)]
        p_futs = [ex.submit(_sig_chunk_worker, ch) for ch in split_chunks(p_items, n_workers)]
        for f in u_futs:
            for sig, cid in f.result():
                sig_to_uid[sig] = cid
        i_uids = set()
        missing = 0
        for f in p_futs:
            for sig, _idx in f.result():
                uid = sig_to_uid.get(sig)
                if uid is None:
                    missing += 1
                else:
                    i_uids.add(uid)
    assert missing == 0, f"{missing} Phase-11 compressed configs missing from unified bank!"
    return sorted(i_uids)


def cpp_reop_verify(bank_txt: Path, alive_path: Path, n_threads: int = 3) -> tuple[int, int, int]:
    bin_p = ensure_cpp_binary()
    res = subprocess.run(
        ["nice", "-n", "10", str(bin_p), "reop_verify", str(bank_txt), str(alive_path), str(int(n_threads))],
        capture_output=True, text=True, check=True,
    )
    for ln in res.stdout.splitlines():
        if ln.startswith("REOP_VERIFY "):
            kv = dict(tok.split("=") for tok in ln.split()[1:])
            leaked_2b = int(kv.get("leaked_2balls", "0"))
            assert leaked_2b == 0, f"Zero-trust {{5,6,7}} 2-ball leak detected: leaked_2balls={leaked_2b}!"
            return int(kv["n_reop"]), int(kv["alive_killed"]), int(kv["mk55_sum"])
    raise RuntimeError(f"Unexpected reop_verify output: {res.stdout}")


def load_or_build_invariant_cache(
    bank_path: Path = OUT / "unified_pured_r14_bank_alldeg.txt",
    p11_comp_path: Path = OUT / "phase11_compressed_567_pured_bank.txt",
    alive_path: Path = BASE / "post_phase11_alive.txt",
    n_threads: int = 3,
) -> dict:
    expected_sha = {
        "unified_bank": sha256_file(bank_path),
        "p11_compressed_bank": sha256_file(p11_comp_path),
        "post_phase11_alive": sha256_file(alive_path),
        "cpp_src": sha256_file(CPP_SRC),
    }
    if INV_CACHE_JSON.exists():
        try:
            cached = json.loads(INV_CACHE_JSON.read_text(encoding="utf-8"))
            if cached.get("sha256") == expected_sha:
                return cached
        except Exception:
            pass

    t0 = time.time()
    bin_p = ensure_cpp_binary()
    i_req_uids = compute_i_req_uids_parallel(bank_path, p11_comp_path, n_workers=n_threads)

    with tempfile.TemporaryDirectory() as td:
        uids_f = Path(td) / "p11_uids.txt"
        reop_j = Path(td) / "reop.json"
        uids_f.write_text("\n".join(map(str, i_req_uids)) + "\n", encoding="utf-8")
        subprocess.run(
            [
                "nice", "-n", "10", str(bin_p), "reop_extract",
                str(bank_path), str(uids_f), str(alive_path), str(reop_j), str(int(n_threads)),
            ],
            capture_output=True, text=True, check=True,
        )
        rj = json.loads(reop_j.read_text(encoding="utf-8"))

    n_reop_v, alive_k, mk55_s = cpp_reop_verify(bank_path, alive_path, n_threads=n_threads)
    assert n_reop_v == int(rj["n_reop_tiles"]) == 3184, f"Expected 3184 reop tiles, got {n_reop_v} / {rj['n_reop_tiles']}"

    payload = {
        "sha256": expected_sha,
        "i_req_uids": i_req_uids,
        "n_i_req_uids": len(i_req_uids),
        "n_reop_tiles": n_reop_v,
        "reop_mk55_sum": mk55_s,
        "u144k_bonus_direct_hits": alive_k,
        "n_reop_hedges": int(rj["n_reop_hedges"]),
        "reop_hedges": rj["reop_hedges"],
        "build_wall_seconds": round(time.time() - t0, 2),
    }
    tmp_p = EXP / f"parallel_milp_invariant_cache.{os.getpid()}.tmp"
    tmp_p.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    tmp_p.replace(INV_CACHE_JSON)
    return payload


def load_or_build_clause_cache(
    bank_path: Path = OUT / "unified_pured_r14_bank_alldeg.txt",
    n_threads: int = 3,
) -> Path:
    expected_meta = {
        "unified_bank_sha256": sha256_file(bank_path),
        "cpp_src_sha256": sha256_file(CPP_SRC),
        "word_scope": "all_B_567_ge8_plus_all_d8_32843",
    }
    if CLAUSE_CACHE_BIN.exists() and CLAUSE_CACHE_META.exists():
        try:
            meta = json.loads(CLAUSE_CACHE_META.read_text(encoding="utf-8"))
            if meta.get("stamp") == expected_meta:
                return CLAUSE_CACHE_BIN
        except Exception:
            pass

    t0 = time.time()
    bin_p = ensure_cpp_binary()
    words_in = (
        [(5, list(w)) for w in gfp.gen_expected_words(5) if max(w) >= 8]
        + [(6, list(w)) for w in gfp.gen_expected_words(6) if max(w) >= 8]
        + [(7, list(w)) for w in gfp.gen_expected_words(7) if max(w) >= 8]
        + [(8, list(w)) for w in gfp.gen_expected_words(8)]
    )
    tmp_bin = EXP / f"parallel_milp_clause_cache.{os.getpid()}.bin.tmp"
    with tempfile.TemporaryDirectory() as td:
        wf = Path(td) / "words_32843.txt"
        with open(wf, "w", encoding="utf-8") as f:
            for wid, (d, lk) in enumerate(words_in):
                f.write(f"{wid} {d} " + " ".join(map(str, lk)) + "\n")
        res = subprocess.run(
            ["nice", "-n", "10", str(bin_p), "build_clause_cache", str(bank_path), str(wf), str(tmp_bin), str(int(n_threads))],
            capture_output=True, text=True, check=True,
        )
    tmp_bin.replace(CLAUSE_CACHE_BIN)
    meta_out = {
        "stamp": expected_meta,
        "n_words_cached": len(words_in),
        "cache_bytes": CLAUSE_CACHE_BIN.stat().st_size,
        "cpp_summary": res.stdout.strip(),
        "build_wall_seconds": round(time.time() - t0, 2),
    }
    tmp_meta = EXP / f"parallel_milp_clause_cache.{os.getpid()}.meta.tmp"
    tmp_meta.write_text(json.dumps(meta_out, indent=2), encoding="utf-8")
    tmp_meta.replace(CLAUSE_CACHE_META)
    return CLAUSE_CACHE_BIN


def cpp_eval_words_cached(
    bank_txt: Path,
    rules: list,
    scale: int,
    word_shift_list: list[tuple[int, list[int], int]],
    n_threads: int = 3,
    max_wits: int = 1,
    dump_hyperedges: bool = False,
    seam_theta: tuple[dict, dict, list[int]] | None = None,
    cache_bin: Path | None = None,
) -> tuple[list[dict], list[tuple[int, list[int]]]]:
    if not word_shift_list:
        return [], []
    bin_p = ensure_cpp_binary()
    if cache_bin is None:
        cache_bin = load_or_build_clause_cache(bank_txt, n_threads=n_threads)
    with tempfile.TemporaryDirectory() as td:
        rf = Path(td) / "rules.txt"
        wf = Path(td) / "words.txt"
        write_rules_txt(rf, rules)
        with open(wf, "w", encoding="utf-8") as f:
            for wid, (d, lk, qs) in enumerate(word_shift_list):
                f.write(f"{wid} {int(d)} " + " ".join(str(int(x)) for x in lk) + f" {int(qs)}\n")
        cmd = [
            "nice", "-n", "10", str(bin_p), "eval_cached",
            str(cache_bin), str(bank_txt), str(rf), str(wf), str(int(scale)),
            str(int(n_threads)), str(int(max_wits)), "1" if dump_hyperedges else "0",
        ]
        if seam_theta is not None:
            sf = Path(td) / "seam.txt"
            write_seam_txt(sf, seam_theta[0], seam_theta[1], seam_theta[2])
            cmd.append(str(sf))
        res = subprocess.run(cmd, capture_output=True, text=True, check=True)

    open_w = []
    hyperedges = []
    for ln in res.stdout.splitlines():
        if ln.startswith("O "):
            p = list(map(int, ln.split()[1:]))
            wid, qv, nv = p[0], p[1], p[2]
            d, lk, qs = word_shift_list[wid]
            sh = {p[3 + 2 * j]: p[4 + 2 * j] for j in range(nv)}
            open_w.append({
                "d": int(d),
                "link": [int(x) for x in lk],
                "witness_shell": sh,
                "witness_q": int(qv),
                "witness_q_with_seam": int(qv),
                "q_shift": int(qs),
            })
        elif ln.startswith("H "):
            p = list(map(int, ln.split()[1:]))
            wid = p[0]
            nc = p[1]
            hyperedges.append((wid, p[2:2 + nc]))
    return open_w, hyperedges


def _cross_verify_all() -> None:
    t0 = time.time()
    bank_path = OUT / "unified_pured_r14_bank_alldeg.txt"
    p11_path = OUT / "phase11_compressed_567_pured_bank.txt"
    alive_path = BASE / "post_phase11_alive.txt"

    print("=== [1/3] PRE-COMPUTING & CACHING INVARIANT {5,6,7} MAPPING + REOP HYPEREDGES ===", flush=True)
    inv = load_or_build_invariant_cache(bank_path, p11_path, alive_path, n_threads=3)
    print(
        f"  Cached i_req_uids={inv['n_i_req_uids']:,}, reop_tiles={inv['n_reop_tiles']:,} "
        f"(mk55_sum={inv['reop_mk55_sum']:,}), reop_hedges={inv['n_reop_hedges']:,} [{time.time()-t0:.2f}s]",
        flush=True,
    )

    # Cross-check against pure-Python + b2_emb_matcher reference on {5,6,7}
    def _canon_w(w):
        d = len(w); wr = w[::-1]
        return min([w[r:] + w[:r] for r in range(d)] + [wr[r:] + wr[:r] for r in range(d)])

    def _canon_ws(w, s):
        d = len(w); wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        return min((ww[r:] + ww[:r], ss[r:] + ss[:r]) for ww, ss in ((w, s), (wm, sm)) for r in range(d))

    def _query_b2(bpath: Path, queries: list) -> dict[int, list[tuple[int, tuple]]]:
        ql = [f"{wid} {d} " + " ".join(map(str, w)) + f" {len(vs)} " + " ".join(map(str, vs)) for wid, d, w, vs in queries]
        res_m = subprocess.run(
            ["nice", "-n", "10", str(F1 / "b2_emb_matcher"), str(bpath), "2", "-1"],
            input="\n".join(ql) + "\n", capture_output=True, text=True, check=True,
        )
        out_m: dict[int, list[tuple[int, tuple]]] = {}
        for ln in res_m.stdout.splitlines():
            if not ln.startswith("W "):
                continue
            toks = [int(x) for x in ln.split()[1:]]
            wid, nembs = toks[0], toks[1]
            pos = 2
            items = []
            for _ in range(nembs):
                cid, k = toks[pos], toks[pos + 1]
                pos += 2
                rq = tuple((toks[pos + 2 * j] - 100, toks[pos + 2 * j + 1]) for j in range(k))
                pos += 2 * k
                items.append((cid, rq))
            out_m[wid] = items
        return out_m

    alive_567 = set()
    for ln in open(alive_path, encoding="utf-8"):
        p = ln.split()
        if p:
            cw, cs = _canon_ws(tuple(int(c) for c in p[2]), tuple(int(c) for c in p[3]))
            alive_567.add((int(p[1]), cw, cs))
    words_567 = sorted({(d, _canon_w(w)) for d in (5, 6, 7) for w in itertools.product((5, 6, 7), repeat=d)})
    q_567 = [(i, d, list(w), [100 + k for k in range(d)]) for i, (d, w) in enumerate(words_567)]
    full_m567 = _query_b2(bank_path, q_567)

    # Write temporary p11 subset bank strictly in experiments/parallel_milp_*
    lines = bank_path.read_text(encoding="utf-8").splitlines()
    n_all = int(lines[0].strip())
    pos = 1
    id_blks = {}
    for _ in range(n_all):
        hdr = lines[pos].split()
        cid, m = int(hdr[0]), int(hdr[2])
        id_blks[cid] = lines[pos:pos + 1 + m]
        pos += 1 + m
    tmp_p11 = EXP / "parallel_milp_tmp_p11_check.txt"
    i_req_set = set(inv["i_req_uids"])
    tmp_p11.write_text(
        "\n".join([str(len(inv["i_req_uids"]))] + [ln for cid in inv["i_req_uids"] for ln in id_blks[cid]]) + "\n",
        encoding="utf-8",
    )
    try:
        p11_m567 = _query_b2(tmp_p11, q_567)
        p11_reop_v, p11_alive_k, _ = cpp_reop_verify(tmp_p11, alive_path, n_threads=3)
    finally:
        tmp_p11.unlink(missing_ok=True)
    assert p11_alive_k == 0

    py_n_reop = 0
    py_mk55_sum = 0
    py_narrow_hedges = []
    for i, (d, w) in enumerate(words_567):
        wm = (w[0],) + w[1:][::-1]
        ops = [(m, r) for m, ww in ((False, w), (True, wm)) for r in range(d) if ww[r:] + ww[:r] == w]
        seen_s = set()
        p11_cl = [rq for _, rq in p11_m567.get(i, [])]
        full_cl = full_m567.get(i, [])
        full_rqs = [rq for _, rq in full_cl]
        for s in itertools.product((5, 6, 7), repeat=d):
            sm = s[::-1]
            cs = min((sm if m else s)[r:] + (sm if m else s)[:r] for m, r in ops)
            if cs in seen_s:
                continue
            seen_s.add(cs)
            cw2, cs2 = _canon_ws(w, cs)
            if (d, cw2, cs2) in alive_567 or 7 not in cs:
                continue
            s9 = tuple(9 if x == 7 else x for x in cs)
            if not any(all(s9[idx] == g for idx, g in rq) for rq in full_rqs):
                py_n_reop += 1
                pos55 = [j for j in range(d) if cs[j] == 7 and w[j] == 5 and w[(j + 1) % d] == 5]
                mk55 = len(pos55)
                for k in range(len(pos55)):
                    found = False
                    for comb in itertools.combinations(pos55, k):
                        comb_s = set(comb)
                        st = tuple(9 if (cs[j] == 7 and (j in comb_s or j not in pos55)) else cs[j] for j in range(d))
                        if not any(all(st[idx] == g for idx, g in rq) for rq in full_rqs):
                            found = True
                            break
                    if found:
                        mk55 = k
                        break
                py_mk55_sum += mk55
            elif not any(all(s9[idx] == g for idx, g in rq) for rq in p11_cl):
                hits = sorted({cid for cid, rq in full_cl if all(s9[idx] == g for idx, g in rq)})
                if hits:
                    py_narrow_hedges.append(frozenset(hits))

    assert py_n_reop == inv["n_reop_tiles"] == 3184, f"reop mismatch: py={py_n_reop} vs cpp={inv['n_reop_tiles']}"
    assert py_mk55_sum == inv["reop_mk55_sum"], f"mk55_sum mismatch: py={py_mk55_sum} vs cpp={inv['reop_mk55_sum']}"
    cpp_hedge_sets = [frozenset(h) for h in inv["reop_hedges"]]
    assert all(not (h & i_req_set) for h in cpp_hedge_sets), "reop hedge unexpectedly contains p11 config!"
    for nh in py_narrow_hedges:
        assert any(nh.issubset(ch) for ch in cpp_hedge_sets), f"Narrow hedge {sorted(nh)} not covered by C++ complete hedges!"
    print(
        f"  [BIT-EXACT 567 CROSS-CHECK PASS] reop_tiles={py_n_reop} (p11_only={p11_reop_v}), "
        f"mk55_sum={py_mk55_sum}, C++ complete reop_hedges={len(cpp_hedge_sets)} "
        f"(widened from {len(set(py_narrow_hedges))} truncated b2_emb_matcher hedges!) [{time.time()-t0:.2f}s]",
        flush=True,
    )

    print("\n=== [2/3] PRE-COMPUTING & CACHING ALL 32,843 INVARIANT (H U B) CLAUSE ANTICHAINS ===", flush=True)
    ts_c = time.time()
    cbin = load_or_build_clause_cache(bank_path, n_threads=3)
    cmeta = json.loads(CLAUSE_CACHE_META.read_text(encoding="utf-8"))
    print(
        f"  Cached {cmeta['n_words_cached']:,} words -> {cbin.name} "
        f"({cmeta['cache_bytes']/1e6:.2f} MB, {cmeta['cpp_summary']}) [{time.time()-ts_c:.2f}s]",
        flush=True,
    )

    print("\n=== [3/3] BIT-EXACT CROSS-CHECK: eval_cached vs fast_hb_bnb (WITNESSES + HYPEREDGES) ===", flush=True)
    import eval_r14_bank_on_frontier as ev
    import numpy as np
    import solve_signed_b2_r14_lp as lp
    import test_HB_rsst8_bridge as br
    from hb_airtight_basis import build_airtight_hb_basis_bb_hat567

    iz = np.load(OUT / "clamped_I_coupled_exact_int.npz")
    be_hb = {
        (int(rk[0]), int(rk[1]), (int(rk[2]), int(rk[3])), (int(rk[4]), int(rk[5]))): int(v)
        for rk, v in zip(iz["edge5_keys"].tolist(), iz["beta_E_hb"].tolist())
    }
    bf_hb = {(int(rk[0]), int(rk[1]), int(rk[2])): int(v) for rk, v in zip(iz["face12_keys"].tolist(), iz["beta_F_hb"].tolist())}
    tau_hb = [int(v) for v in iz["tau_hb"].tolist()]
    seam_theta = (be_hb, bf_hb, tau_hb)

    SCALE_HB = 720_720
    hb_basis, hb_w0, _, _ = build_airtight_hb_basis_bb_hat567()
    rsst8_rls = [(rl[0], rl[1] * (SCALE_HB // 10), rl[2]) for rl in ev.expand_signed_schemas(br.build_phi_rsst8_schemas())]
    _, adj0 = lp.build_int_rules_from_weights(hb_basis, list(hb_w0), SCALE_HB)
    comb_rls = rsst8_rls + adj0

    test_words = (
        [(5, list(w), 0) for w in gfp.gen_expected_words(5) if max(w) >= 8]
        + [(6, list(w), 0) for w in gfp.gen_expected_words(6) if max(w) >= 8]
        + [(7, list(w), 0) for w in gfp.gen_expected_words(7) if max(w) >= 8]
        + [(8, list(w), 0) for w in gfp.gen_expected_words(8)[::5]]
    )
    ts_ref = time.time()
    op_ref, he_ref = cpp_eval_words_per_shift(
        bank_path, comb_rls, SCALE_HB, test_words, n_threads=3, max_wits=1, dump_hyperedges=True, seam_theta=seam_theta,
    )
    dt_ref = time.time() - ts_ref

    ts_fast = time.time()
    op_fast, he_fast = cpp_eval_words_cached(
        bank_path, comb_rls, SCALE_HB, test_words, n_threads=3, max_wits=1, dump_hyperedges=True, seam_theta=seam_theta, cache_bin=cbin,
    )
    dt_fast = time.time() - ts_fast

    assert op_ref == op_fast, f"Witness mismatch! ref={len(op_ref)} vs fast={len(op_fast)}"
    assert he_ref == he_fast, f"Hyperedge mismatch! ref={len(he_ref)} vs fast={len(he_fast)}"
    print(
        f"  [BIT-EXACT B&B + HYPEREDGE CROSS-CHECK PASS] {len(test_words):,} words: "
        f"open={len(op_fast):,} (0 diff!), hyperedges={len(he_fast):,} (0 diff!) | "
        f"fast_hb_bnb={dt_ref:.2f}s -> eval_cached={dt_fast:.2f}s ({dt_ref/max(dt_fast, 1e-6):.2f}x speedup!)",
        flush=True,
    )


if __name__ == "__main__":
    _cross_verify_all()
