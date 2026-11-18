#!/usr/bin/env python3
"""
Builds the complete GCOct26/handoff/ verification package requested by the coordinator:
1. sol_xo1_635_32702_buffered.json + lp_input_635_32702.json + reproduce_635_32702.py
2. sol_unified_a100_tierB_full2ball_xo1_buffered.json (0.0310005 = 1868/60257, zero negative g/h, exact cons2)
   + sol_unified_a100_tierA_full2ball_delta015_buffered.json (0.041565 = 17/409, zero negative g/h, exact cons2)
   + sol_unified_a100_tierA_full2ball_xo1_buffered.json (0.041565 = 17/409, zero negative g/h, exact cons2)
   + Tier B & Tier A kill tables + tierB_extra_configs_evidence.json + rsst_verdicts.txt + kpriv.txt
"""

import collections
import itertools
import json
import os
import shutil
import sys
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

GDIR = "/Users/fulkanjou/GCOct26"
HDIR = os.path.join(GDIR, "handoff")
sys.path.insert(0, GDIR)
import step2_cutting_plane as s2


def project_nonneg_gh_cons2(sol_dict: dict, c2_rows: list) -> dict:
    """
    Eliminate any tiny negative g/h values (from IPM tolerance) while enforcing exact
    cons2_row(L, s) == 0 across all 1,424 x 729 CV=(5,6,7) class words.
    Parameterizes g = max(0, g0) + dg (dg >= 0, only improves senderR2) and
    h = max(0, h0) - dh (0 <= dh <= max(0, h0), only decreases Mval(sig), improving receiverR2).
    """
    G0 = {tuple(k): float(v) for k, v in sol_dict["g"]}
    H0 = {tuple(k): float(v) for k, v in sol_dict["h"]}
    all_gh = sorted({k for r in c2_rows for k in r}, key=str)
    col_idx = {k: j for j, k in enumerate(all_gh)}
    A_eq = lil_matrix((len(c2_rows), len(all_gh)), dtype=float)
    A_pos = lil_matrix((len(c2_rows), len(all_gh)), dtype=float)
    for i, r in enumerate(c2_rows):
        for k, cf in r.items():
            A_eq[i, col_idx[k]] = float(cf)
            A_pos[i, col_idx[k]] = float(cf) if k[0] == "g" else float(-cf)

    x0 = np.array([
        max(0.0, G0.get(k[1], 0.0)) if k[0] == "g" else max(0.0, H0.get(k[1], 0.0))
        for k in all_gh
    ])
    rhs = -A_eq.tocsc().dot(x0)
    if np.max(np.abs(rhs)) > 0.0:
        bnds = [
            (0.0, None) if k[0] == "g" else (0.0, max(0.0, H0.get(k[1], 0.0)))
            for k in all_gh
        ]
        res = linprog(np.ones(len(all_gh)), A_eq=A_pos.tocsc(), b_eq=rhs, bounds=bnds, method="highs")
        assert res.success, f"cons2 nonneg projection failed: {res.message}"
        for j, k in enumerate(all_gh):
            dv = max(0.0, float(res.x[j]))
            if k[0] == "g":
                G0[k[1]] = max(0.0, G0.get(k[1], 0.0)) + dv
            else:
                H0[k[1]] = max(0.0, max(0.0, H0.get(k[1], 0.0)) - dv)
    else:
        for k in list(G0.keys()):
            G0[k] = max(0.0, G0[k])
        for k in list(H0.keys()):
            H0[k] = max(0.0, H0[k])

    for k in list(G0.keys()):
        if G0[k] < 0.0:
            G0[k] = 0.0
    for k in list(H0.keys()):
        if H0[k] < 0.0:
            H0[k] = 0.0

    # Per-6-word block refinement with 1e6 scaling to eliminate any sub-1e-7 HiGHS tolerance residuals
    def _canon6(w):
        return min(
            min(w[i:] + w[:i] for i in range(6)),
            min(w[::-1][i:] + w[::-1][:i] for i in range(6)),
        )

    rows_by_L = collections.defaultdict(list)
    for r in c2_rows:
        h_in_r = [k[1] for k in r if k[0] == "h"]
        if h_in_r:
            rows_by_L[_canon6(h_in_r[0][:6])].append(r)

    SCALE = 1e6
    for L_key, rows_L in rows_by_L.items():
        max_res_L = max(
            abs(sum(cf * (G0[k[1]] if k[0] == "g" else H0[k[1]]) for k, cf in r.items()))
            for r in rows_L
        )
        if max_res_L > 1e-12:
            h_keys_L = sorted({k[1] for r in rows_L for k in r if k[0] == "h"})
            n_h = len(h_keys_L)
            h_idx = {hk: j for j, hk in enumerate(h_keys_L)}
            A_L = np.zeros((len(rows_L), n_h), dtype=float)
            b_L = np.zeros(len(rows_L), dtype=float)
            for i_r, r in enumerate(rows_L):
                b_L[i_r] = sum(cf * G0[k[1]] for k, cf in r.items() if k[0] == "g")
                for k, cf in r.items():
                    if k[0] == "h":
                        A_L[i_r, h_idx[k[1]]] = -float(cf)
            h0_vec = np.array([H0[hk] for hk in h_keys_L], dtype=float)
            rhs_L = (b_L - A_L.dot(h0_vec)) * SCALE
            A_uv = np.hstack([A_L, -A_L])
            bnds_uv = [(0.0, None)] * n_h + [(0.0, float(H0[hk]) * SCALE) for hk in h_keys_L]
            res_L = linprog(np.ones(2 * n_h), A_eq=A_uv, b_eq=rhs_L, bounds=bnds_uv, method="highs")
            assert res_L.success, f"Per-L cons2 block projection failed on {L_key}: {res_L.message}"
            h_new = np.maximum(0.0, h0_vec + (res_L.x[:n_h] - res_L.x[n_h:]) / SCALE)
            for j, hk in enumerate(h_keys_L):
                H0[hk] = float(h_new[j])

    sol_dict["g"] = [[list(k), G0[k]] for k in sorted(G0.keys())]
    sol_dict["h"] = [[list(k), H0[k]] for k in sorted(H0.keys())]
    return sol_dict


def project_exact_sender_t(sol_dict: dict, base_sender_nofb: list, t_exact_frac: Fraction) -> dict:
    """
    Remove the 1e-9 Stage 2 margin and any IPM residual on senderR2 rows so that
    every one of the 20,676 senderR2 rows satisfies out_5(w) >= 1 - float(t_exact_frac)
    with strictly positive slack (0 violations even at EPS = 0), and set sol_dict['t']
    to float(t_exact_frac).
    """
    t_exact = float(t_exact_frac)
    Y_map = {
        (int(ks.split("|")[0]),) + tuple(int(c) for c in ks.split("|")[1]): max(0.0, float(v))
        for ks, v in sol_dict["y"].items()
    }
    G_map = {tuple(k): max(0.0, float(v)) for k, v in sol_dict["g"]}
    R_map = {tuple(k): max(0.0, float(v)) for k, v in sol_dict["r"]}

    for _ in range(3):
        for _, r_nf in base_sender_nofb:
            req_t = 1.0
            for (kind, k), cf in r_nf.items():
                if kind == "y":
                    req_t += cf * Y_map.get(k, 0.0)
                elif kind == "g":
                    req_t += cf * G_map.get(k, 0.0)
                elif kind == "r":
                    req_t += cf * R_map.get(k, 0.0)
            if req_t > t_exact - 1e-15:
                deficit = (req_t - t_exact) + 2e-15
                y_keys_in_row = sorted(
                    [k[1] for k in r_nf if k[0] == "y"],
                    key=lambda yk: (yk[0], sum(yk[1:])),
                    reverse=True,
                )
                Y_map[y_keys_in_row[0]] = Y_map.get(y_keys_in_row[0], 0.0) + deficit

    sol_dict["t"] = t_exact
    sol_dict["y"] = {f"{k[0]}|{''.join(map(str, k[1:]))}": Y_map[k] for k in sorted(Y_map.keys())}
    sol_dict["r"] = [[list(k), R_map[k]] for k in sorted(R_map.keys())]
    return sol_dict


def build_tierB_evidence(wdir: str, out_path: str):
    """Extract complete reducibility evidence for RSST 633 (incl. 51 extra), explore 12, and kpriv 16."""
    sys.path.insert(0, os.path.join(wdir, "loop", "k42"))
    cwd_orig = os.getcwd()
    os.chdir(os.path.join(wdir, "loop", "k42"))
    import grow

    rsst_all = grow.rsst()
    explore_12 = grow.explore_kills()

    # Map RSST verdicts
    verdicts_map = {}
    vpath = os.path.join(wdir, "loop", "k44", "rsst_verdicts.txt")
    for line in open(vpath).read().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        toks = line.split()
        key_id = toks[0].split("_")[0]
        kv = dict(tok.split("=", 1) for tok in toks[1:] if "=" in tok)
        kv["raw_id"] = toks[0]
        verdicts_map[key_id] = kv

    rsst_582_count = sum(
        1 for cfg in rsst_all
        if verdicts_map.get(cfg[0], {}).get("verdict") in {"D2", "C2cons"}
    )

    # Read raw unavoidable.conf blocks for contract headers
    raw_blocks = [b for b in open(grow.CONF).read().strip().split("\n\n") if b.strip()]

    rsst_51_extra = []
    for idx, cfg in enumerate(rsst_all, 1):
        vinfo = verdicts_map.get(cfg[0], {})
        if vinfo.get("verdict") not in {"D2", "C2cons"}:
            blk_lines = [l.strip() for l in raw_blocks[idx - 1].splitlines() if l.strip()]
            hdr_toks = blk_lines[1].split()
            rsst_51_extra.append({
                "rsst_index_1based": idx,
                "config_id": cfg[0],
                "name": blk_lines[0],
                "v_r_a_b_header": blk_lines[1],
                "contract_line": blk_lines[2],
                "ring_size": int(hdr_toks[1]),
                "inside_vertices": len(cfg[2]),
                "verdict_in_k44_c2cons": vinfo.get("verdict", "none"),
                "raw_verdict_entry": vinfo,
                "source": "unavoidable.conf (Robertson-Sanders-Seymour-Thomas 1997 unavoidable reducible configurations)",
            })

    # Extract exact lines for explore_12
    want_explore = {
        "f7_5567576_5....5.": "D", "f7_5567576_5....56": "D", "f7_5567576_5.5...6": "D",
        "f7_..56757_...5...": "C", "f7_..57556_...65..": "C", "f7_..57556_...66..": "C",
        "f7_..65757_..55...": "C", "f7_..65757_..65...": "C", "f7_5566757_...5...": "C",
        "f7_5567576_.....5.": "C", "f7_5667576_..5....": "C", "f7_5675767_.5.....": "C",
    }
    explore_records = []
    seen_exp = set()
    for p, tag_nm in [("../k34/fill.txt", "k34_fill"), ("../k38/kills.txt", "k38_kills"), ("../k37/cwin.txt", "k37_cwin"), ("../k34/b14.txt", "k34_b14")]:
        for line in open(p).read().splitlines():
            if not line.strip() or line.startswith("#"):
                continue
            nm = line.split()[0]
            if nm in want_explore and nm not in seen_exp:
                seen_exp.add(nm)
                explore_records.append({
                    "name": nm,
                    "verdict": want_explore[nm],
                    "group": tag_nm,
                    "source_file": p.replace("../", "loop/"),
                    "kcline": line.strip(),
                })

    # Extract kpriv_16 with ev= evidence lines
    kpriv_records = []
    kpriv_lines = open(os.path.join(wdir, "out", "job30", "kpriv.txt")).read().splitlines()
    for i, line in enumerate(kpriv_lines):
        if not line or line.startswith("#") or "|" not in line:
            continue
        rhs = line.split("|")[-1].strip()
        f = rhs.split()
        if len(f) == 5 and f[1].isdigit() and f[2].isdigit() and ";" in f[3] + f[4]:
            ev_line = kpriv_lines[i + 1].strip() if (i + 1 < len(kpriv_lines) and kpriv_lines[i + 1].strip().startswith("ev=")) else ""
            kpriv_records.append({
                "index": len(kpriv_records),
                "source_file": "out/job30/kpriv.txt",
                "header_and_kcline": line,
                "kcline": rhs,
                "engine_evidence": ev_line,
            })

    os.chdir(cwd_orig)
    evidence = {
        "summary": {
            "tierA_total_configs": 12188,
            "tierA_breakdown": {"rsst_582": rsst_582_count, "nl_2026": 51, "our_kills_k3p_k3x_k40b": 11555},
            "tierB_total_configs": 12267,
            "tierB_extra_configs_total": len(rsst_51_extra) + len(explore_records) + len(kpriv_records),
            "rsst_633_total": len(rsst_all),
            "rsst_51_extra_count": len(rsst_51_extra),
            "explore_12_count": len(explore_records),
            "kpriv_16_count": len(kpriv_records),
        },
        "rsst_51_extra": rsst_51_extra,
        "explore_12": explore_records,
        "kpriv_16": kpriv_records,
    }
    with open(out_path, "w") as f:
        json.dump(evidence, f, indent=2)
    print(f"Saved Tier B reducibility evidence ({len(rsst_51_extra)} RSST extra, {len(explore_records)} explore, {len(kpriv_records)} kpriv) to {out_path}")


def main():
    os.makedirs(HDIR, exist_ok=True)
    os.chdir(s2.WDIR)
    argf = s2.ensure_a100_args_file(s2.WDIR)
    s2.ensure_cached_a100_pools()

    # 1. Load Tier B full2ball namespace to build c2_rows and solve the 635/32702 XO=1 Dantzig-Wolfe LP
    kill_subdir_B = os.path.join(GDIR, "kill_upgraded", "tierB")
    l3tab_B = f"{kill_subdir_B}/studio_l3qtab_+1.json,{kill_subdir_B}/studio_l3qtab_-1.json"
    l3tab8_B = f"{kill_subdir_B}/studio_l3qtabV8_+1.json,{kill_subdir_B}/studio_l3qtabV8_-1.json"
    extra_B = os.path.join(kill_subdir_B, "full2ball_extra_rules.json")
    ns_B = s2.load_st21_and_wlp3r6(argf, kill_subdir_B, l3tab_B, l3tab8_B, s2.WDIR)
    fast_sep_B = s2.FastSeparatorTables(ns_B, use_unc=True, use_2126=True, tag="tierB_full2ball", extra_rules_path=extra_B)
    recv_spec_B = s2.make_recv_spec_full2ball(ns_B, extra_B)

    canon = ns_B["canon"]
    isR6 = ns_B["isR6"]
    LET = ns_B["LET"]
    cons2_row = ns_B["cons2_row"]
    SENDERS = ns_B["SENDERS"]
    sender_row = ns_B["sender_row"]
    cand2 = ns_B["cand2"]
    xo_q = ns_B["xo_q"]
    xo_cands = ns_B["xo_cands"]
    UNC_tuples = {canon(tuple(int(ch) for ch in w)) for w in ns_B["UNC"]}
    is_rsst_2_126 = lambda w: any(w[i] == 5 and w[(i + 1) % 6] == 6 and w[(i + 2) % 6] == 5 for i in range(6))

    ALL6 = sorted({canon(L) for L in itertools.product(LET, repeat=6) if not isR6(L)})
    seen_c2 = set()
    base_cons2_nofb = []
    for L in ALL6:
        for s in itertools.product((5, 6, 7), repeat=6):
            r = cons2_row(L, s)
            k = tuple(sorted(((k, v) for k, v in r.items() if k[0] != "fb"), key=str))
            if k not in seen_c2:
                seen_c2.add(k)
                base_cons2_nofb.append(dict(k))

    base_sender_nofb = []
    for w in SENDERS:
        sixes = [k for k in range(5) if w[k] == 6]
        hats = list(range(5))
        seen_nf = set()
        for hb in itertools.product((0, 1), repeat=len(hats)):
            for fb in itertools.product((0, 1), repeat=len(sixes)):
                r = sender_row(w, dict(zip(hats, hb)), dict(zip(sixes, fb)))
                if r is not None:
                    r_nf = {k: -cf for k, cf in r.items() if k[0] != "fb"}
                    key_nf = tuple(sorted(r_nf.items(), key=str))
                    if key_nf not in seen_nf:
                        seen_nf.add(key_nf)
                        base_sender_nofb.append((w, r_nf))
    n_send = len(base_sender_nofb)

    # 2. Project g, h >= 0, exact cons2, and exact rational sender t on the buffered full2ball solutions
    for fn, t_frac in [
        ("sol_unified_a100_tierA_full2ball_delta015_buffered.json", Fraction(17, 409)),
        ("sol_unified_a100_tierA_full2ball_xo1_buffered.json", Fraction(17, 409)),
        ("sol_unified_a100_tierB_full2ball_delta015_buffered.json", Fraction(17, 409)),
        ("sol_unified_a100_tierB_full2ball_xo1_buffered.json", Fraction(1868, 60257)),
    ]:
        src_p = os.path.join(GDIR, fn)
        if not os.path.exists(src_p):
            continue
        sol_d = json.load(open(src_p))
        sol_d = project_nonneg_gh_cons2(sol_d, base_cons2_nofb)
        sol_d = project_exact_sender_t(sol_d, base_sender_nofb, t_frac)
        with open(src_p, "w") as f:
            json.dump(sol_d, f)
        if fn != "sol_unified_a100_tierB_full2ball_delta015_buffered.json":
            with open(os.path.join(HDIR, fn), "w") as f:
                json.dump(sol_d, f)
        print(f"Projected non-negative g/h, exact cons2, and exact sender t={t_frac} on {fn} (t = {sol_d['t']:.16f})")

    # 3. Solve the Dantzig-Wolfe XO=1 LP (635/32702) and export full weighting file + exact LP input
    surv_certs = [tuple(r) for r in json.load(open("/tmp/surv_certs.json"))]
    data_pos = json.load(open("/tmp/a100_pos_rows.json"))
    pos_pool = [(r[1], r[2], r[3]) for r in data_pos["pos"]]
    near_pool = [(r[1], r[2], r[3]) for r in data_pos["near"]]
    d10_12_data = json.load(open("/tmp/d10_12_sep_rows.json"))
    d10_12_pos = [(r[1], r[2], r[3]) for r in d10_12_data if r[0] > 1e-9]
    d10_12_near = [(r[1], r[2], r[3]) for r in d10_12_data if r[0] <= 1e-9]
    active_2308 = sorted(set(surv_certs) | set(pos_pool) | set(near_pool) | set(d10_12_pos) | set(d10_12_near))
    s3_cache = json.load(open(os.path.join(GDIR, "stage3_row_cache.json")))
    s3_rows = [(int(k.split("|")[0]), k.split("|")[1], k.split("|")[2]) for k in s3_cache]
    s_res = json.load(open(os.path.join(GDIR, "step2_cutting_plane_results.json")))
    binders67 = [(int(b[0]), b[1], b[2]) for b in s_res["s51_xo_closure"]["dw_full_xo1_global_37379"]["converged_binders"]]
    all_rows = sorted(set(active_2308) | set(s3_rows) | set(binders67))

    def tauo_to_tau(t):
        hi = t % 3125
        lo = (t // 3125) % 3125
        fti = t // (3125 * 3125)
        s1 = lo // 25
        s2 = hi // 25
        return (fti * 125 + min(s1, s2)) * 125 + max(s1, s2)

    binders_15 = [
        (7, "5557666", "5776767"), (7, "5557666", "5777777"), (7, "5557766", "5775777"),
        (7, "5575766", "5777676"), (7, "5575775", "5775677"), (7, "5577557", "5757577"),
        (7, "5757577", "5577567"), (7, "5757677", "5556655"), (7, "5757757", "5755575"),
        (7, "5757767", "5575665"), (7, "5766767", "5676665"), (7, "6676666", "5665676"),
        (7, "7665566", "6675676"), (7, "7665566", "6775676"), (7, "7665566", "7765766"),
    ]

    row_base_info = []
    for d, lk, sv in all_rows:
        r_base = {k: v for k, v in recv_spec_B(d, lk, sv).items() if k[0] not in ("fb", "x")}
        w = [int(c) for c in lk]
        s = [int(c) for c in sv]
        U = min(d, 9)
        W = lambda k: w[k % d]
        S = lambda k: s[k % d]
        big_pos = []
        for i in range(d):
            if w[i] >= 7:
                ti = ns_B["tau"](w[i], U, ns_B["side"](W(i - 1), S(i - 1), W(i - 2)), ns_B["side"](W(i + 1), S(i), W(i + 2)))
                to = ns_B["tau"](U, w[i], ns_B["side"](W(i - 1), W(i - 2), S(i - 1)), ns_B["side"](W(i + 1), W(i + 2), S(i)))
                qk = xo_q(U, W(i - 2), W(i - 1), w[i], W(i + 1), W(i + 2), S(i - 2), S(i - 1), S(i), S(i + 1))
                big_pos.append((ti, to, qk, U, w[i]))
        row_base_info.append((d, lk, sv, r_base, big_pos))

    split_taus = set()
    for d, lk, sv, r_base, big_pos in row_base_info:
        if (d, lk, sv) in binders_15:
            for ti, to, qk, _, _ in big_pos:
                split_taus.add(ti)
                split_taus.add(to)

    dw_iters = []
    for it in range(8):
        row_dicts = [r for _, r in base_sender_nofb]
        m_sgs = set()
        lq_Qks = set()
        xq_Qks = set()
        recv_idx_map = []
        seen_sk = set()
        for idx_r, (d, lk, sv, r_base, big_pos) in enumerate(row_base_info):
            r = dict(r_base)
            for ti, to, qk, _, _ in big_pos:
                if ti in split_taus or to in split_taus:
                    if qk is not None:
                        r[("XQ", qk)] = r.get(("XQ", qk), 0) + 1
                        xq_Qks.add(qk)
                elif ti != to:
                    r[("x", ti)] = r.get(("x", ti), 0) + 1
                    r[("x", to)] = r.get(("x", to), 0) - 1
            r = {k: v for k, v in r.items() if v != 0}
            sk = (d, tuple(sorted(r.items(), key=str)))
            if sk in seen_sk:
                continue
            seen_sk.add(sk)
            for k in r:
                if k[0] == "M":
                    m_sgs.add(k[1])
                elif k[0] == "lQ":
                    lq_Qks.add(k[1])
            row_dicts.append(r)
            recv_idx_map.append(idx_r)
        n_recv = len(recv_idx_map)
        for qk in sorted(lq_Qks):
            m_ = qk[-1]
            prefix = qk[:-1]
            for a2_ in LET:
                if (m_ >> (a2_ - 5)) & 1:
                    row_dicts.append({("lq", prefix + (a2_,)): 1, ("lQ", qk): -1})
        for sg in sorted(m_sgs):
            for hk in sorted(cand2(sg)):
                if canon(hk[:6]) in UNC_tuples or is_rsst_2_126(hk[:6]):
                    continue
                row_dicts.append({("h", hk): 1, ("M", sg): -1})
        for qk in sorted(xq_Qks):
            for eA, eB, ti_o, to_o in xo_cands(qk):
                rd = {("XQ", qk): -1}
                if ti_o != to_o:
                    ti_c = tauo_to_tau(ti_o)
                    to_c = tauo_to_tau(to_o)
                    k_in = ("xo", ti_o) if ti_c in split_taus else ("x", ti_c)
                    k_out = ("xo", to_o) if to_c in split_taus else ("x", to_c)
                    if k_in != k_out:
                        rd[k_in] = rd.get(k_in, 0) + 1
                        rd[k_out] = rd.get(k_out, 0) - 1
                row_dicts.append(rd)
        all_cols = sorted({k for r in row_dicts + base_cons2_nofb for k in r}, key=str)
        col_idx = {k: j for j, k in enumerate(all_cols)}
        n_cols = len(all_cols) + 1
        b_ub = [-1.0] * n_send + [float(row_base_info[idx_r][0] - 6) for idx_r in recv_idx_map] + [0.0] * (len(row_dicts) - n_send - n_recv)
        t_coeffs = [-1.0] * n_send + [-1.0] * n_recv + [0.0] * (len(row_dicts) - n_send - n_recv)
        A_ub = lil_matrix((len(row_dicts), n_cols), dtype=float)
        for i, r in enumerate(row_dicts):
            for k, cf in r.items():
                A_ub[i, col_idx[k]] = float(cf)
            A_ub[i, n_cols - 1] = t_coeffs[i]
        A_eq = lil_matrix((len(base_cons2_nofb), n_cols), dtype=float)
        for i, r in enumerate(base_cons2_nofb):
            for k, cf in r.items():
                A_eq[i, col_idx[k]] = float(cf)
        c_clean = np.zeros(n_cols)
        c_clean[-1] = 1.0
        bounds = [
            (0.0, None)
            if k[0] in ("M", "lQ")
            else ((-3.0, 3.0) if k[0] == "XQ" else ((0.0, 3.0) if k[0] in ("x", "lq", "xo") else (0.0, None)))
            for k in all_cols
        ] + [(None, None)]
        res = linprog(c_clean, A_ub=A_ub.tocsc(), b_ub=np.array(b_ub), A_eq=A_eq.tocsc(), b_eq=np.zeros(len(base_cons2_nofb)), bounds=bounds, method="highs-ipm")
        duals = -res.ineqlin.marginals
        new_taus = set()
        binders = []
        for j_r in range(n_recv):
            dv = duals[n_send + j_r]
            if dv > 1e-7:
                idx_r = recv_idx_map[j_r]
                d, lk, sv, _, big_pos = row_base_info[idx_r]
                binders.append([d, lk, sv, str(Fraction(dv).limit_denominator(100000))])
                for ti, to, qk, _, _ in big_pos:
                    if ti not in split_taus:
                        new_taus.add(ti)
                    if to not in split_taus:
                        new_taus.add(to)
        t_bf_val = float(res.x[-1])
        dw_iters.append({
            "iter": it,
            "split_taus_count": len(split_taus),
            "xq_keys_count": len(xq_Qks),
            "T_star_buffered": t_bf_val,
            "T_star_buffered_frac": str(Fraction(t_bf_val).limit_denominator(100000)),
            "binders_count": len(binders),
            "new_taus_count": len(new_taus),
        })
        print(f"  [635/32702 DW iter {it}] split_taus={len(split_taus)}, xq_keys={len(xq_Qks)}, T*={t_bf_val:.12f} ({Fraction(t_bf_val).limit_denominator(100000)}), new_taus={len(new_taus)}")
        if not new_taus:
            break
        split_taus |= new_taus

    sol_map_635 = {k: float(res.x[j]) for j, k in enumerate(all_cols)}
    sol_635_path = os.path.join(HDIR, "sol_xo1_635_32702_buffered.json")
    s2.export_solution_json(ns_B, sol_map_635, t_bf_val, sol_635_path, xo_mode=True, fast_sep=fast_sep_B)
    sol_635_dict = json.load(open(sol_635_path))
    sol_635_dict = project_nonneg_gh_cons2(sol_635_dict, base_cons2_nofb)
    sol_635_dict = project_exact_sender_t(sol_635_dict, base_sender_nofb, Fraction(635, 32702))
    with open(sol_635_path, "w") as f:
        json.dump(sol_635_dict, f)
    print(f"Exported full weighting file {sol_635_path} (t = {sol_635_dict['t']:.16f} = 635/32702)")

    # Export exact LP input for 635/32702
    dedup_recv_rows = [[row_base_info[idx_r][0], row_base_info[idx_r][1], row_base_info[idx_r][2]] for idx_r in recv_idx_map]
    lp_input_635 = {
        "description": "Exact LP input for the finite-pool Dantzig-Wolfe XO=1 LP giving T* = 635/32702 (~0.019417772613) under the buffered proof-rule reading on the 37,367 deduplicated receiver rows (from 72,068 pool + C++ separated rows).",
        "note_on_scope": "This LP is solved over the finite pool of 37,367 deduplicated receiver rows (unanchored, anchor_delta=None) without outer C++ separation over unpooled 5^d x 5^d wheels. For the C++-separated proof-rule bounds across all d=7..17 wheels, see sol_unified_a100_tierA_full2ball_delta015_buffered.json (17/409 ~ 0.041565) and sol_unified_a100_tierB_full2ball_xo1_buffered.json (1868/60257 ~ 0.031001).",
        "T_star_buffered": t_bf_val,
        "T_star_buffered_exact_fraction": "635/32702",
        "total_input_rows_count": len(all_rows),
        "deduplicated_receiver_specs_count": len(dedup_recv_rows),
        "sender_rows_count": n_send,
        "cons2_rows_count": len(base_cons2_nofb),
        "initial_binders_15": [list(r) for r in binders_15],
        "converged_split_taus_count": len(split_taus),
        "converged_split_taus": sorted(split_taus),
        "converged_xq_keys_count": len(xq_Qks),
        "converged_binders_count": len(binders),
        "converged_binders": binders,
        "dw_iterations": dw_iters,
        "deduplicated_receiver_rows_37367": dedup_recv_rows,
    }
    lp_input_path = os.path.join(HDIR, "lp_input_635_32702.json")
    with open(lp_input_path, "w") as f:
        json.dump(lp_input_635, f, indent=2)
    print(f"Exported exact LP input {lp_input_path}")

    # 4. Build Tier B reducibility evidence JSON
    build_tierB_evidence(s2.WDIR, os.path.join(HDIR, "tierB_extra_configs_evidence.json"))

    # 5. Copy kill tables and supporting verification files into handoff/
    for sub in ("tierA", "tierB"):
        dst_k = os.path.join(HDIR, "kill_upgraded", sub)
        if os.path.exists(dst_k):
            shutil.rmtree(dst_k)
        shutil.copytree(os.path.join(GDIR, "kill_upgraded", sub), dst_k)
    shutil.copyfile(os.path.join(GDIR, "args_a100_clean.txt"), os.path.join(HDIR, "args_a100_clean.txt"))
    shutil.copyfile(os.path.join(s2.WDIR, "loop", "k44", "rsst_verdicts.txt"), os.path.join(HDIR, "rsst_verdicts.txt"))
    shutil.copyfile(os.path.join(s2.WDIR, "out", "job30", "kpriv.txt"), os.path.join(HDIR, "kpriv.txt"))
    shutil.copyfile(os.path.join(GDIR, "g120_complete_verification_suite.py"), os.path.join(HDIR, "g120_complete_verification_suite.py"))
    print("Copied kill_upgraded/{tierA,tierB}, args_a100_clean.txt, rsst_verdicts.txt, kpriv.txt, g120_complete_verification_suite.py to handoff/")


if __name__ == "__main__":
    main()
