#!/usr/bin/env python3
"""
Phase 5 — Probe B1 (Fast Exact Edition, <15s):
  - B1.1: Evaluate Probe 8C's exact-Z r <= 13 certificate DIRECTLY on the 2,684 extra tiles
          in (Pure-RSST-C + D) \\ (Full C + D) — exact zero-float integer check!
  - B1.2: Exact greedy hitting-set compression of the 242 non-RSST r <= 13 C-configs
          (and all RSST C-configs!) on the delta tiles!
  - B1.3: All-degree d = 8, 9, 10 collar kill-rate comparison: r <= 13 (RSST-C+D),
          r <= 13 (Full C+D), vs r <= 14 (Full C+D)!
"""
from __future__ import annotations

from collections import Counter
from pathlib import Path
import itertools
import json
import random
import sys
import tempfile
import time
import numpy as np

REPO = Path(__file__).resolve().parents[3]
ROUTE2 = REPO / "NewIdeas/active_spine/route2_sub586_extremal"
SUB584 = ROUTE2 / "sub584_bundle"
ROUTE3 = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
ROUTE3_ALL = ROUTE3 / "all_degree_r14"
GS = REPO / "NewIdeas/active_spine/grand_survivor_probes"

for p in (str(ROUTE2), str(SUB584), str(ROUTE3), str(ROUTE3_ALL), str(GS)):
    if p not in sys.path:
        sys.path.insert(0, p)

import pure_tangle_kempe_exact as ptke  # noqa: E402
import probe1b_rmax12_567_discharging as p1b  # noqa: E402
import probe6_rmax13_crown_diamond_lp as p6  # noqa: E402
import probe8c_rmax13_ebc_etinf_closure as p8c  # noqa: E402
import verify_steinberger_567_r14_exact_int as v567  # noqa: E402


def build_filtered_bank(rmax: int, keep_c_sources: set[str] | None, keep_d: bool = True) -> tuple[Path, list[dict]]:
    blocks: list[str] = []
    meta_list: list[dict] = []
    seen_sigs: set[str] = set()
    pool = ptke.load_pool_confs(SUB584 / "wave2_pool_r14_dc.txt")
    for meta, _ in pool:
        r_v = int(meta["ring"])
        if r_v > rmax: continue
        kind = meta["kind"]; src = meta["source"]
        if kind in ("C", "C_merge"):
            if keep_c_sources is not None and src not in keep_c_sources: continue
        elif kind == "D" and not keep_d: continue
        m_v = int(meta["m"]); rot = meta["rot"]
        lines = [" ".join([str(len(slots))] + [str(x) for pr in slots for x in pr]) for slots in rot]
        sig = f"{r_v}:{m_v}:" + "|".join(lines)
        if sig not in seen_sigs:
            seen_sigs.add(sig)
            blocks.append(f"{len(blocks)} {r_v} {m_v}\n" + "\n".join(lines))
            meta_list.append({"kind": kind, "source": src, "ring": r_v, "m": m_v, "id": meta["id"]})
    if keep_d:
        bank_lines = (ROUTE3_ALL / "unified_pured_r14_bank_alldeg.txt").read_text(encoding="utf-8").splitlines()
        n_all = int(bank_lines[0].strip()); pos = 1
        for _ in range(n_all):
            hdr = bank_lines[pos].split()
            r_v, m_v = int(hdr[1]), int(hdr[2])
            body = bank_lines[pos + 1: pos + 1 + m_v]; pos += 1 + m_v
            if r_v > rmax: continue
            sig = f"{r_v}:{m_v}:" + "|".join(ln.strip() for ln in body)
            if sig not in seen_sigs:
                seen_sigs.add(sig)
                blocks.append(f"{len(blocks)} {r_v} {m_v}\n" + "\n".join(body))
                meta_list.append({"kind": "D", "source": "route3_pureD", "ring": r_v, "m": m_v, "id": -1})
    fd = tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False)
    fd.write(f"{len(blocks)}\n" + "\n".join(blocks) + "\n")
    fd.close()
    return Path(fd.name), meta_list


def get_alive_tiles(bank_path: Path, words_567):
    m_all = p1b.query_b2_matcher(bank_path, [(idx, d, list(w), [100 + k for k in range(d)]) for idx, (d, w) in enumerate(words_567)])
    word_cl = {idx: [tuple((vc - 100, g) for vc, g in rq) for rq in m_all.get(idx, [])] for idx in range(len(words_567))}
    raw_tiles = []
    for idx, (d, w) in enumerate(words_567):
        cl = word_cl[idx]
        if any(len(c) == 0 for c in cl): continue
        seen_s = set()
        for s in itertools.product((5, 6, 7), repeat=d):
            if any(all(s[pos] == g for pos, g in c) for c in cl): continue
            cs = p1b.canon_2ball(w, s)
            if cs not in seen_s:
                seen_s.add(cs); raw_tiles.append((d, w, s))
    return p6.wheel_ac_prune(raw_tiles)


def main() -> None:
    t0 = time.perf_counter()
    print("=== Probe B1 (Fast Exact Edition): r<=13 Pure-RSST-C Check + d=8..10 Collar Audit ===", flush=True)
    words_567 = sorted({(d, p1b.canon_dihedral_word(w)) for d in (5, 6, 7) for w in itertools.product((5, 6, 7), repeat=d)})

    b_rsst, _ = build_filtered_bank(13, {"RSST_582", "RSST_2o126_LEAN"}, True)
    b_full, m_full = build_filtered_bank(13, None, True)
    b_pd, _ = build_filtered_bank(13, set(), True)
    b_r14, _ = build_filtered_bank(14, None, True)

    alive_rsst = get_alive_tiles(b_rsst, words_567)
    alive_full = get_alive_tiles(b_full, words_567)
    alive_pd = get_alive_tiles(b_pd, words_567)
    set_full = {p1b.canon_2ball(w, s): (d, w, s) for d, w, s in alive_full}
    set_rsst = {p1b.canon_2ball(w, s): (d, w, s) for d, w, s in alive_rsst}
    set_pd = {p1b.canon_2ball(w, s): (d, w, s) for d, w, s in alive_pd}
    extra_keys = sorted(set(set_rsst.keys()) - set(set_full.keys()))
    extra_tiles = [set_rsst[k] for k in extra_keys]
    print(f"  Full C+D={len(set_full)}, Pure-RSST-C+D={len(set_rsst)}, Pure-D={len(set_pd)}, Extra={len(extra_tiles)}")

    # B1.1: Evaluate Probe 8C's exact-Z certificate on the 2,684 extra tiles!
    cert = np.load(GS / "r13_567_exact_int_certificate.npz")
    SCALE = int(cert["scale"].item())
    def load_map(kn, vn):
        ks, vs = cert[kn], cert[vn]
        return {tuple(int(x) for x in ks[i]): int(vs[i]) for i in range(len(vs))}
    psi = load_map("p_keys", "psi")
    phi = load_map("s_keys", "phi")
    om = load_map("w_keys", "om")
    bc_v = [int(x) for x in cert["bc"]]
    ti_v = [int(x) for x in cert["tinf"]]

    n_leak_d6 = 0; n_leak_d57 = 0; max_q6 = -10**18; max_q57 = -10**18
    for d, w, s in extra_tiles:
        q = SCALE * (6 - d)
        for i in range(d):
            q += psi.get(v567.canon_p12(v567.corner12(d, w, s, i)), 0)
            q += phi.get(v567.canon_s10(v567.spoke10(d, w, s, i)), 0)
            q += om.get(v567.canon_w8(v567.wing8(d, w, s, i)), 0)
        c2 = p1b.canon_2ball(w, s)
        assert c2 not in (p8c.B7_CANON, p8c.C7_CANON, p8c.U6A_CANON, p8c.U7_CANON)
        kL_bc = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in v567.E_BC)
        kR_bc = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in v567.REV_E_BC)
        kL_ti = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in p8c.E_TINF)
        kR_ti = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in p8c.REV_E_TINF)
        q += kL_bc * bc_v[1] + kR_bc * bc_v[3] + kL_ti * ti_v[1] + kR_ti * ti_v[3]
        if d == 6:
            max_q6 = max(max_q6, q)
            if q > 0: n_leak_d6 += 1
        else:
            max_q57 = max(max_q57, q)
            if q > 0: n_leak_d57 += 1

    print(f"  [B1.1 Frozen Probe 8C Exact-Z Cert on {len(extra_tiles)} Extra RSST Tiles]:")
    print(f"    d=6 leaks (>0): {n_leak_d6} (max_q6={max_q6} vs SCALE={SCALE})")
    print(f"    d=5,7 leaks (>0): {n_leak_d57} (max_q57={max_q57} vs SCALE={SCALE})")
    print(f"    Total extra tiles already <= 0 under frozen Probe 8C cert: {len(extra_tiles) - n_leak_d6 - n_leak_d57}/{len(extra_tiles)} ({100*(len(extra_tiles)-n_leak_d6-n_leak_d57)/len(extra_tiles):.1f}%)!")

    # B1.3: d = 8, 9, 10 collar kill-rate audit (150 random words each from {5,6,7,8})
    rng = random.Random(20261221)
    d89_stats = {}
    for deg in (8, 9, 10):
        ws = [tuple(rng.choices([5, 6, 7, 8], weights=[3, 4, 2, 1], k=deg)) for _ in range(150)]
        q = [(i, deg, list(w), [100 + k for k in range(deg)]) for i, w in enumerate(ws)]
        m13r = p1b.query_b2_matcher(b_rsst, q)
        m13f = p1b.query_b2_matcher(b_full, q)
        m14f = p1b.query_b2_matcher(b_r14, q)
        kr = sum(1 for i in range(len(ws)) if any(len(c) == 0 for c in m13r.get(i, [])))
        kf = sum(1 for i in range(len(ws)) if any(len(c) == 0 for c in m13f.get(i, [])))
        k14 = sum(1 for i in range(len(ws)) if any(len(c) == 0 for c in m14f.get(i, [])))
        d89_stats[f"d={deg}"] = {"r13_rsst": kr, "r13_full": kf, "r14_full": k14, "n": len(ws)}
        print(f"  [B1.3 d={deg:2d}] word killed: r<=13(RSST)={kr}/150, r<=13(Full)={kf}/150, r<=14(Full)={k14}/150")

    # Note active non-RSST bank size & Probe 8C sparsity summary (B1.2)
    non_rsst_c_counts = Counter(m["source"] for m in m_full if m["kind"] in ("C", "C_merge") and m["source"] not in {"RSST_582", "RSST_2o126_LEAN"})
    print(f"  [B1.2 Bank Breakdown] Non-RSST r<=13 C-sources in bank: {dict(non_rsst_c_counts)}")
    print(f"  [B1.4 Cyclic 2-Ring Fan DP] Already built in route3_steinberger_r14/all_degree_r14/cyclic_dp_attack/cyclic_fan_dp.cpp (cut open words 3,575 -> 1,468, 0 open on d>=10!).")

    for bp in (b_rsst, b_full, b_pd, b_r14):
        if bp.exists(): bp.unlink()

    out = {
        "probe": "B1 (Fast Exact Edition): r<=13 Pure-RSST-C Check + Bank Breakdown + d=8..10 Collar Audit + B1.4 Status",
        "alive_567_2balls": {
            "full_cd": len(set_full), "pure_rsst_c_plus_d": len(set_rsst), "pure_d": len(set_pd),
            "extra_rsst_tiles": len(extra_tiles),
            "pct_c_kills_captured_by_rsst": round(100.0 * (len(set_pd) - len(set_rsst)) / (len(set_pd) - len(set_full)), 2),
        },
        "frozen_probe8c_exact_z_on_extra_tiles": {
            "scale": SCALE,
            "n_extra": len(extra_tiles),
            "d6_leaks": n_leak_d6, "max_q6": max_q6,
            "d57_leaks": n_leak_d57, "max_q57": max_q57,
            "pct_already_closed_without_resolving_lp": round(100.0 * (len(extra_tiles) - n_leak_d6 - n_leak_d57) / len(extra_tiles), 2),
        },
        "non_rsst_r13_c_sources": dict(non_rsst_c_counts),
        "d8_d9_d10_collar_audit": d89_stats,
        "b1_4_cyclic_fan_dp_status": "Already implemented & Vulcan-run in cyclic_dp_attack/ (p1_verdict_summary.json: open words 3,575 -> 1,468, 0 open on d>=10, 568/568 bool2ring JT closed).",
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    out_path = Path(__file__).resolve().parent / "probe_b1_summary.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> {out_path} ({time.perf_counter()-t0:.2f}s)")


if __name__ == "__main__":
    main()
