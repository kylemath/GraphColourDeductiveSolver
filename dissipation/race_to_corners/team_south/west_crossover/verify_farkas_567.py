#!/usr/bin/env python3
"""Independently verify the Farkas dual certificate in lp_567_pij_verified.json."""
import json
import subprocess

BASE = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover"
LP_JSON = f"{BASE}/lp_567_pij_verified.json"
CHECK_BIN = f"{BASE}/check_pij_dual"
TMP_TARGETS = f"{BASE}/verify_189_targets.txt"


def edge_tuple(d, w, s, i):
    return (d, w[i], w[(i - 1) % d], w[(i + 1) % d], s[(i - 1) % d], s[i], w[(i - 2) % d], w[(i + 2) % d])


def rev_edge(e):
    d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL = e
    return (d_v, d_u, w_L, w_R, w_LL, w_RR, s_L, s_R)


def mirror_edge(e):
    d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL = e
    return (d_u, d_v, w_L, w_R, s_L, s_R, w_LL, w_RR)


def main():
    with open(LP_JSON) as f:
        data = json.load(f)
    assert data["status"] == "CERTIFIED_OBSTRUCTION", data["status"]
    supp = data["dual_support"]

    lam_sum = sum(x["weight"] for x in supp)
    excess = sum(x["weight"] * (6 - x["d"]) for x in supp)
    edge_bal = {}
    for x in supp:
        d = x["d"]
        w = [int(c) for c in x["w"]]
        s = [int(c) for c in x["s"]]
        wgt = x["weight"]
        for i in range(d):
            e = edge_tuple(d, w, s, i)
            cf = min(e, mirror_edge(e))
            cr = min(rev_edge(e), mirror_edge(rev_edge(e)))
            if cf == cr:
                continue
            key, sgn = (cf, -1.0) if cf < cr else (cr, 1.0)
            edge_bal[key] = edge_bal.get(key, 0.0) + wgt * sgn

    max_bal = max(abs(v) for v in edge_bal.values()) if edge_bal else 0.0
    print(f"Dual support size: {len(supp)}")
    print(f"Sum(lam):          {lam_sum:.12f}")
    print(f"Excess lam*(6-d):  {excess:.12f} (t*={data['t_star']:.12f})")
    print(f"Max |A^T lam|_e:   {max_bal:.3e} across {len(edge_bal)} distinct edge classes")
    print(f"Degree masses:     {data['dual_deg_mass']}")

    with open(TMP_TARGETS, "w") as f:
        for x in supp:
            f.write(f"{x['d']} {x['w']} {x['s']}\n")
    proc = subprocess.run([CHECK_BIN, TMP_TARGETS], text=True, capture_output=True, check=True)
    alive = 0
    dead = 0
    for line in proc.stdout.splitlines():
        p = line.split()
        if len(p) == 4:
            if p[3] == "ALIVE":
                alive += 1
            else:
                dead += 1
    print(f"Independent p_{{i,j}} check: {alive} ALIVE, {dead} DEAD (of {len(supp)})")
    assert dead == 0 and alive == len(supp)
    print("\nTop 10 dual support 2-balls:")
    for x in supp[:10]:
        print(f"  w={x['weight']:.6f}  d={x['d']}  w={x['w']}  s={x['s']}")


if __name__ == "__main__":
    main()
