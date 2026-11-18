#!/usr/bin/env python3
"""Symmetrize, rationalize, export PARTS3B rules from lp_567_pij_verified.json, and verify."""
import json
import os
import subprocess

BASE = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover"
LP_JSON = f"{BASE}/lp_567_pij_verified.json"
SURV_TXT = f"{BASE}/surviving_567_2balls.txt"
POOL = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/pured_bank/work/pool_sw_megapool.txt"
ACTIVE = f"{BASE}/active_pured_r14_kc.txt"
FC3B = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine/fast_compress_3b"


def mirror_edge(e):
    d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL = e
    return (d_u, d_v, w_L, w_R, s_L, s_R, w_LL, w_RR)


def rev_edge(e):
    d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL = e
    return (d_v, d_u, w_L, w_R, w_LL, w_RR, s_L, s_R)


def edge_tuple(d, w, s, i):
    return (d, w[i], w[(i - 1) % d], w[(i + 1) % d], s[(i - 1) % d], s[i], w[(i - 2) % d], w[(i + 2) % d])


def write_parts3b(path, scale_M, int_weights):
    lines = [f"SCALE {scale_M}", f"PARTS3B {len(int_weights)}"]
    for idx, (e, wgt) in enumerate(sorted(int_weights.items())):
        d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL = e
        subs_u = [
            f"{w_RR} {w_RR} 5 8 0",
            f"{w_R} {w_R} 5 8 0",
            f"{d_v} {d_v} {s_R} {s_R} 0",
            f"{w_L} {w_L} {s_L} {s_L} 0",
            f"{w_LL} {w_LL} 5 8 0",
        ]
        for _ in range(5, d_u):
            subs_u.append("5 8 5 8 0")
        subs_v = ["5 8 5 8 0"] * d_v
        lines.append(f"r{idx} {d_u} {d_v} {wgt} " + " ".join(subs_u) + " " + " ".join(subs_v))
    with open(path, "w") as f:
        f.write("\n".join(lines) + "\n")


def main():
    with open(LP_JSON) as f:
        data = json.load(f)
    w_raw = {}
    for item in data["nonzero_edges"]:
        e = tuple(item["edge"])
        val = float(item["weight"])
        w_raw[e] = val
        w_raw[rev_edge(e)] = -val

    # Symmetrize under mirror
    w_sym = {}
    for e, val in w_raw.items():
        me = mirror_edge(e)
        sval = 0.5 * (val + w_raw.get(me, 0.0))
        if abs(sval) > 1e-9:
            w_sym[e] = sval
            w_sym[me] = sval

    # Keep only canonical half (e < rev_edge(e)) for PARTS3B
    canon = {e: v for e, v in w_sym.items() if e < rev_edge(e)}
    print(f"Raw nonzero pairs: {len(data['nonzero_edges'])}, symmetrized pairs: {len(canon)}")

    # Load surviving 2-balls (excluding the 1 known p_ij-dead row)
    rows = []
    with open(SURV_TXT) as f:
        for line in f:
            p = line.split()
            if not p:
                continue
            if p[0] == "7" and p[1] == "5665757" and p[2] == "5656776":
                continue
            d = int(p[0])
            w = tuple(int(c) for c in p[1])
            s = tuple(int(c) for c in p[2])
            rows.append((d, w, s))

    # Try scales
    for scale_M in [60, 120, 240, 600, 1000, 10000]:
        int_w = {}
        for e, v in canon.items():
            iv = int(round(v * scale_M))
            if iv != 0:
                int_w[e] = iv
        # Enforce exact mirror equality
        for e in list(int_w.keys()):
            me = mirror_edge(e)
            if me in int_w:
                assert int_w[e] == int_w[me]
        max_v = -1e9
        n_viol = 0
        for d, w, s in rows:
            net = 0
            for i in range(d):
                e = edge_tuple(d, w, s, i)
                re = rev_edge(e)
                if e < re:
                    net -= int_w.get(e, 0)
                elif re < e:
                    net += int_w.get(re, 0)
            v = (6 - d) * scale_M + net
            if v > max_v:
                max_v = v
            if v > 0:
                n_viol += 1
        print(f"SCALE {scale_M:5d} | rules={len(int_w):4d} | max_viol={max_v} | n_viol={n_viol}")
        if n_viol == 0:
            out_rules = f"{BASE}/rules_567_highR.txt"
            write_parts3b(out_rules, scale_M, int_w)
            print(f"Wrote {out_rules} ({len(int_w)} rules, SCALE {scale_M})")
            break

    cmd = [
        FC3B,
        "--pool", POOL,
        "--active", ACTIVE,
        "--rules", f"{BASE}/rules_567_highR.txt",
        "--mode", "sep",
        "--degs", "5,6,7",
        "--threads", "8",
    ]
    print("Running:", " ".join(cmd), flush=True)
    proc = subprocess.run(cmd, text=True)
    print("fast_compress_3b exit code:", proc.returncode)


if __name__ == "__main__":
    main()
