#!/usr/bin/env python3
"""Window3Ball (PARTS3B) Benders Synthesis Pipeline.

Given a base ruleset and a target active config set (dropping configs from active_587),
iteratively runs fast_compress_3b --mode sep and synthesizes mirror-closed PARTS3B
rules (w_i -> 0) on violating leaves, prioritizing spokes with verified spare slack.
"""
import argparse
import collections
import itertools
import json
import os
import re
import subprocess
import sys
import time

ENGINE_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine"
BIN_3B = f"{ENGINE_DIR}/fast_compress_3b"
POOL_TXT = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt"

sys.path.insert(0, ENGINE_DIR)
import verify_3ball as v3b  # noqa: E402

FULL = (5, 9)


def format_sub(sub):
    (sp_lo, sp_hi), (hat_lo, hat_hi), fans = sub
    nf = len(fans)
    toks = [str(sp_lo), str(sp_hi), str(hat_lo), str(hat_hi), str(nf)]
    for flo, fhi in fans:
        toks.extend([str(flo), str(fhi)])
    return " ".join(toks)


def write_rules_3b(path, scale_M, parts):
    lines = [f"SCALE {scale_M}", f"PARTS3B {len(parts)}"]
    for tag, n_u, n_v, w, subs_u, subs_v in parts:
        u_str = " ".join(format_sub(s) for s in subs_u)
        if n_v > 0:
            v_str = " ".join(format_sub(s) for s in subs_v)
            lines.append(f"{tag} {n_u} {n_v} {w} {u_str} {v_str}")
        else:
            lines.append(f"{tag} {n_u} 0 {w} {u_str}")
    with open(path, "w") as f:
        f.write("\n".join(lines) + "\n")


def run_sep_3b(rules_path, active_path, cuts_out, threads=8, allow_chiral=False, degs=None):
    t0 = time.time()
    cmd = [
        BIN_3B,
        "--pool", POOL_TXT,
        "--rules", rules_path,
        "--active", active_path,
        "--mode", "sep",
        "--out", cuts_out,
        "--threads", str(threads),
    ]
    if degs:
        cmd.extend(["--degs", degs])
    if allow_chiral:
        cmd.append("--allow-chiral")
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = round(time.time() - t0, 2)
    karp_line, done_line = "", ""
    for line in p.stdout.splitlines():
        if line.startswith("[KARP-3B]"):
            karp_line = line.strip()
        elif line.startswith("[DONE]"):
            done_line = line.strip()
    mk = re.search(r"scale_M=(\d+)\s+parts=(\d+)\s+active_cfgs=(\d+)\s+max_cp=(\d+)\s+lambda\*=(\S+)\s+tail_d0=(\d+)", karp_line)
    mdone = re.search(r"violated=(\d+)\s+thin=(\d+)", done_line)
    return {
        "rc": p.returncode,
        "elapsed_s": dt,
        "scale_M": int(mk.group(1)) if mk else None,
        "parts": int(mk.group(2)) if mk else None,
        "active_cfgs": int(mk.group(3)) if mk else None,
        "max_cp": int(mk.group(4)) if mk else None,
        "lambda_star": mk.group(5) if mk else None,
        "tail_d0": int(mk.group(6)) if mk else None,
        "violated": int(mdone.group(1)) if mdone else None,
        "thin": int(mdone.group(2)) if mdone else None,
        "karp_line": karp_line,
        "done_line": done_line,
    }


def dom_of(W, v, box):
    kind, val = W.deg_info(v)
    if kind == "dec":
        return (val, val)
    if kind == "open":
        return FULL
    s = box.get(val)
    if not s:
        return FULL
    return (min(s), max(s))


def extract_subs_from_box(W, h, anchor, box):
    S = W.rot_u if h == 0 else W.rot_w[h - 1]
    n = len(S)
    subs = []
    for j in range(n):
        x = S[(anchor + j) % n]
        xp = S[(anchor + j - 1) % n]
        xn = S[(anchor + j + 1) % n]
        sp = dom_of(W, x, box)
        hat = dom_of(W, W.succ(x, xp), box)
        fans = ()
        if sp[0] == sp[1] and 6 <= sp[0] <= 8:
            nf = sp[0] - 5
            if x == 0 or (1 <= x <= W.d):
                hv = W.succ(x, xp)
                hn = W.succ(xn, x)
                rr = W.rot_u if x == 0 else W.rot_w[x - 1]
                t = (rr.index(hv) + 1) % len(rr)
                fvs = []
                while rr[t] != hn:
                    fvs.append(rr[t])
                    t = (t + 1) % len(rr)
                if len(fvs) == nf:
                    fr = tuple(dom_of(W, fv, box) for fv in fvs)
                    if any(r != FULL for r in fr):
                        fans = fr
            else:
                m = W.r2idx[x]
                m_prev = W.r2idx[W.r2prev[x]]
                if 1 <= xp <= W.d:
                    fvs = [W.t_var_vertex(m_prev)] + [W.f_var_vertex(m, fi - 1) for fi in range(1, nf)]
                elif 1 <= xn <= W.d:
                    fvs = [W.f_var_vertex(m, fi) for fi in range(nf - 1)] + [W.t_var_vertex(m)]
                else:
                    fvs = [W.f_var_vertex(m, fi) for fi in range(nf)]
                fr = tuple(dom_of(W, fv, box) for fv in fvs)
                if any(r != FULL for r in fr):
                    fans = fr
        subs.append((sp, hat, fans))
    return tuple(subs)


def score_spoke_3b(W, i, box, ub_need, scale_M, parts_by_nu, ub_cache):
    """Score spoke i using exact Window3Ball maxsat on B_2(w_i) completions.

    Returns (tier, score) where:
      tier 2: min_ub > 0 (100% killed by active configs -> infinite slack!)
      tier 1: max_ub <= -ub_need (100% spare slack!)
      tier 0: fallback (not guaranteed safe without B_2(w_i) splitting or chaining)
    """
    L = W.link[i]
    if L > 6:
        return (0, 60 * (6 - L) - 30)
    rw = W.rot_w[i]
    doms = []
    for v in rw:
        k, val = W.deg_info(v)
        if k == "dec":
            doms.append([val])
        elif k == "var":
            doms.append(sorted(box.get(val, {5, 6, 7, 8, 9})))
        else:
            return (0, 60 * (6 - L) - 30)
    prod = 1
    for dl in doms:
        prod *= len(dl)
    if prod > 64:
        return (0, 60 * (6 - L) - 30 - prod)
    ubs = []
    for lw in itertools.product(*doms):
        key = (L, lw)
        if key not in ub_cache:
            Ww = v3b.Window3Ball(L, list(lw))
            pt, mt = v3b.build_ub_terms_3b(Ww, parts_by_nu)
            ub_cache[key] = scale_M * (6 - L) + v3b.maxsat_signed_3b(pt, mt)
        ubs.append(ub_cache[key])
    mn, mx = min(ubs), max(ubs)
    if mn > 0:
        return (2, mn)
    if mx <= -ub_need:
        return (1, -mx)
    return (0, -mx)


def synthesize_for_leaves(leaves, scale_M, base_parts, extra_dict, next_idx, allow_chiral=False, ub_cache=None):
    if ub_cache is None:
        ub_cache = {}
    parts_by_nu = collections.defaultdict(list)
    for p in base_parts:
        parts_by_nu[p[1]].append(p)
    # Only use base_parts for ub_cache so ub_cache stays valid across iterations!

    added_or_bumped = 0
    for r in leaves:
        d = r["d"]
        link = [int(c) for c in r["link"]]
        ub_need = int(r["ub"])
        box = {vc: set(rng) for vc, rng in r["vars"]}
        W = v3b.Window3Ball(d, link)

        # Evaluate candidate spokes i with link[i] <= 8
        cands = []
        for i in range(d):
            L = link[i]
            if L > 8:
                continue
            tier, sc = score_spoke_3b(W, i, box, ub_need, scale_M, parts_by_nu, ub_cache)
            cands.append((tier, sc, -L, i))
        cands.sort(reverse=True)
        if not cands:
            raise RuntimeError(f"No spoke <= 8 on leaf d={d} link={r['link']}")

        chosen = [(cands[0][3], ub_need)]

        for i, w_req in chosen:
            L = link[i]
            if d <= 8:
                # Rule 0 -> w_i with positive weight (+w_rule): reduces ub(0), increases ub(w_i)
                n_u, n_v = d, L
                subs_u = extract_subs_from_box(W, 0, (i - 2) % d, box)
                subs_v = extract_subs_from_box(W, 1 + i, 0, box)
                sgn = 1
                h_u, a_u, h_v, a_v = 0, (i - 2) % d, 1 + i, 0
            else:
                # d >= 9: Rule w_i -> 0 (n_v = 0) with negative weight (-w_rule): reduces ub(0), increases ub(w_i)
                n_u, n_v = L, 0
                subs_u = extract_subs_from_box(W, 1 + i, (L - 2) % L, box)
                subs_v = ()
                sgn = -1
                h_u, a_u, h_v, a_v = 1 + i, (L - 2) % L, 0, i

            key = (n_u, n_v, sgn, subs_u, subs_v)
            m_key = (n_u, n_v, sgn, v3b.mirror_subs_u(subs_u), v3b.mirror_subs_v(subs_v))

            # Check how many times {key, m_key} fires on W at (h_u, a_u, h_v, a_v)
            p_test = ("tmp", n_u, n_v, sgn, subs_u, subs_v)
            hits = 0
            if v3b.fit_edge_rule_3b(W, h_u, a_u, h_v, a_v, p_test) is not None:
                hits += 1
            if not allow_chiral and m_key != key:
                pm_test = ("tmp_m", n_u, n_v, sgn, m_key[3], m_key[4])
                if v3b.fit_edge_rule_3b(W, h_u, a_u, h_v, a_v, pm_test) is not None:
                    hits += 1
            w_abs = (w_req + hits - 1) // max(1, hits)
            w_signed = sgn * w_abs

            if key in extra_dict:
                old_p = extra_dict[key]
                if w_abs > abs(old_p[3]):
                    extra_dict[key] = (old_p[0], n_u, n_v, w_signed, subs_u, subs_v)
                    added_or_bumped += 1
            else:
                tag = f"W3B_{next_idx}"
                next_idx += 1
                extra_dict[key] = (tag, n_u, n_v, w_signed, subs_u, subs_v)
                added_or_bumped += 1

            if not allow_chiral and m_key != key:
                if m_key in extra_dict:
                    old_pm = extra_dict[m_key]
                    if w_abs > abs(old_pm[3]):
                        extra_dict[m_key] = (old_pm[0], n_u, n_v, w_signed, m_key[3], m_key[4])
                else:
                    extra_dict[m_key] = (f"W3B_{next_idx}m", n_u, n_v, w_signed, m_key[3], m_key[4])
                    next_idx += 1

    return added_or_bumped, next_idx


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--base-rules", required=True)
    parser.add_argument("--active", required=True)
    parser.add_argument("--out-rules", required=True)
    parser.add_argument("--work-cuts", required=True)
    parser.add_argument("--max-iters", type=int, default=12)
    parser.add_argument("--threads", type=int, default=8)
    parser.add_argument("--allow-chiral", action="store_true")
    args = parser.parse_args()

    scale_M, base_parts = v3b.load_rules_3b(args.base_rules, allow_chiral=args.allow_chiral)
    extra_dict = {}
    next_idx = 1

    cur_rules_path = args.out_rules
    all_parts = list(base_parts)
    write_rules_3b(cur_rules_path, scale_M, all_parts)

    for it in range(1, args.max_iters + 1):
        sep = run_sep_3b(cur_rules_path, args.active, args.work_cuts, threads=args.threads, allow_chiral=args.allow_chiral)
        print(
            f"[it={it}] parts={sep['parts']} active={sep['active_cfgs']} rc={sep['rc']} "
            f"violated={sep['violated']} tail_d0={sep['tail_d0']} lambda*={sep['lambda_star']} ({sep['elapsed_s']}s)",
            flush=True,
        )
        if sep["rc"] == 0 and sep["violated"] == 0 and (sep["tail_d0"] or 99) <= 30:
            print(f"CONVERGED at it={it}: C={sep['active_cfgs']}, R={sep['parts']}, tail_d0={sep['tail_d0']}")
            return 0
        if sep["rc"] == 3:
            print("FAILED: Karp tail_d0 > 30!")
            return 3
        leaves = [json.loads(l) for l in open(args.work_cuts) if l.strip()]
        assert leaves, f"fast_compress_3b failed without cuts: {sep}"
        n_chg, next_idx = synthesize_for_leaves(leaves, scale_M, base_parts, extra_dict, next_idx, allow_chiral=args.allow_chiral)
        print(f"  synthesized/bumped {n_chg} rules; total extra={len(extra_dict)}", flush=True)
        all_parts = list(base_parts) + list(extra_dict.values())
        write_rules_3b(cur_rules_path, scale_M, all_parts)
        if n_chg == 0:
            print("STALLED: 0 rules changed!")
            return 2
    print("Did not converge within max_iters")
    return 1


if __name__ == "__main__":
    sys.exit(main())
