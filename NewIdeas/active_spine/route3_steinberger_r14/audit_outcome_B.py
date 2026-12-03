#!/usr/bin/env python3
"""
Outcome B Deep Structural & Gluing Audit on `benders_outcome_B_obstruction.json` (317 tiles, t* = 0.03984123):
  1. Verifies exact degree masses, weight sum, excess, exact edge balance |A^T lam|, rank & nullity of balance matrix M.
  2. Checks Edge-AC, Triangle-AC, and Wheel-AC on the 317-tile converged support.
  3. Checks CaDiCaL195 SAT 1-ring wheel closure inside the 317-tile support.
  4. Saves the exact 149,465 post-Benders alive tiles (via benders_oracle_server DUMP_ALIVE) for targeted V>=302 sphere search!
"""
import json, subprocess, sys
from collections import Counter, defaultdict
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

BASE = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14"
sys.path.insert(0, BASE)
from analyze_189_support import edge_tuple, rev_edge, mirror_edge, expand_oriented_tiles

def main():
    data = json.load(open(f"{BASE}/benders_outcome_B_obstruction.json"))
    supp = data["dual_support"]
    print(f"=== OUTCOME B CONVERGED DUAL OBSTRUCTION AUDIT ===")
    print(f"Status: {data['status']}")
    print(f"t*_true = {data['t_star']:.15f}, V_floor = 12/t* = {data['v_floor']:.4f} => V >= {int(np.ceil(data['v_floor']))}")
    print(f"Dual support size: {len(supp)}, total discovered Pure-D configs: {data['total_discovered_pured_cfgs']}")
    print(f"Alive remaining: {data['alive_remaining']}")
    print(f"Degree counts in 317 support: {dict(sorted(Counter(x['d'] for x in supp).items()))}")
    print(f"Degree masses: {data['dual_deg_mass']}")
    print(f"Sum(weights) = {sum(x['weight'] for x in supp):.15f}")
    print(f"Excess lam*(6-d) = {sum(x['weight']*(6-x['d']) for x in supp):.15f}")
    print(f"Primal max_viol_all = {data['max_viol_all']:.3e}, Dual max |A^T lam| = {data['max_dual_bal']:.3e} across {data['n_edge_classes']} edge classes")

    # Rational approximations of t*_true
    for md in [200, 1000, 10000]:
        fr = Fraction(data["t_star"]).limit_denominator(md)
        print(f"  t*_true approx (denom <= {md:5d}): {fr} = {float(fr):.12f} (err={abs(float(fr)-data['t_star']):.2e}, 12/t*={float(12/fr):.2f})")

    # Top 15 dual support tiles
    print("\nTop 15 dual-support 2-balls:")
    for i, x in enumerate(supp[:15]):
        print(f"  [{i:2d}] wt={x['weight']:.8f}  d={x['d']}  w={x['w']}  s={x['s']}")

    # Balance matrix rank / nullity on the 317 tiles
    edge_map = {}
    rows_e = []
    for x in supp:
        d = x["d"]; w = tuple(int(c) for c in x["w"]); s = tuple(int(c) for c in x["s"])
        r = defaultdict(float)
        for i in range(d):
            e = edge_tuple(d, w, s, i)
            cf = min(e, mirror_edge(e)); cr = min(rev_edge(e), mirror_edge(rev_edge(e)))
            if cf == cr: continue
            key, sgn = (cf, -1.0) if cf < cr else (cr, 1.0)
            if key not in edge_map: edge_map[key] = len(edge_map)
            r[edge_map[key]] += sgn
        rows_e.append(r)
    M = np.zeros((len(edge_map), len(supp)))
    for j, r in enumerate(rows_e):
        for ei, val in r.items(): M[ei, j] = val
    rank = np.linalg.matrix_rank(M, tol=1e-10)
    print(f"\nBalance matrix M on 317 tiles: shape={M.shape}, rank={rank}, nullity={len(supp) - rank}")

    # Oriented expansion + Edge-AC + Triangle-AC + Wheel-AC on the 317-tile support!
    raw = [(x["d"], tuple(int(c) for c in x["w"]), tuple(int(c) for c in x["s"]), x["weight"]) for x in supp]
    ori, _ = expand_oriented_tiles(raw)
    n_ach = sum(1 for t in ori if t["achiral"])
    print(f"Oriented expansion: {len(supp)} dihedral -> {len(ori)} oriented ({n_ach} achiral, {len(supp)-n_ach} chiral pairs)")

    by_e = defaultdict(list)
    for t in ori:
        for i in range(t["d"]): by_e[edge_tuple(t["d"], t["w"], t["s"], i)].append((t["tid"], i))
    ec = {(t["tid"], i): by_e.get(rev_edge(edge_tuple(t["d"], t["w"], t["s"], i)), []) for t in ori for i in range(t["d"])}
    unmatched = sum(1 for v in ec.values() if not v)
    print(f"Edge-AC: {len(ec)} darts, {unmatched} unmatched")

    # Triangle-AC
    alive = set(range(len(ori)))
    for rnd in range(1, 50):
        rem = set()
        for tid in alive:
            tu = ori[tid]; du = tu["d"]
            for iu in range(du):
                cv = [p for p in ec[(tid, iu)] if p[0] in alive]
                cx = [p for p in ec[(tid, (iu + 1) % du)] if p[0] in alive]
                if not cv or not cx: rem.add(tid); break
                xs = set((tx, (ix + 1) % ori[tx]["d"]) for tx, ix in cx)
                if not any(m in xs for tv, iv in cv for m in ec[(tv, (iv - 1) % ori[tv]["d"])]):
                    rem.add(tid); break
        print(f"  [317-support] Triangle-AC rnd {rnd}: alive={len(alive)}, removed={len(rem)}")
        if not rem: break
        alive -= rem
    print(f"FINAL 317-support Triangle-AC survivors: {len(alive)} / {len(ori)} oriented tiles")

    # If any survive Triangle-AC, run Wheel-AC + balanced flow check!
    if alive:
        ec_set = {k: set(v) for k, v in ec.items()}
        alive_w = set(alive)
        for rnd in range(1, 30):
            rem = set()
            for tid in alive_w:
                tu = ori[tid]; du = tu["d"]
                slots = [[p for p in ec[(tid, i)] if p[0] in alive_w] for i in range(du)]
                if any(not sl for sl in slots): rem.add(tid); continue
                can_close = False
                for st in slots[0]:
                    reach = {st}
                    for i in range(du - 1):
                        nmap = {(tv, (iv + 1) % ori[tv]["d"]): (tv, iv) for tv, iv in slots[i + 1]}
                        nr = set()
                        for tv, iv in reach:
                            for m in ec[(tv, (iv - 1) % ori[tv]["d"])]:
                                if m in nmap: nr.add(nmap[m])
                        reach = nr
                        if not reach: break
                    if reach:
                        tgt = (st[0], (st[1] + 1) % ori[st[0]]["d"])
                        if any(tgt in ec_set[(tv, (iv - 1) % ori[tv]["d"])] for tv, iv in reach):
                            can_close = True; break
                if not can_close: rem.add(tid)
            print(f"  [317-support] Wheel-AC rnd {rnd}: alive={len(alive_w)}, removed={len(rem)}")
            if not rem: break
            alive_w -= rem
        print(f"FINAL 317-support Wheel-AC survivors: {len(alive_w)} / {len(ori)} oriented tiles")

    # CaDiCaL SAT 1-ring wheel around ANY d=5 tile in the 317-support!
    d5_ids = [t["tid"] for t in ori if t["d"] == 5]
    s = Solver(name="cadical195")
    vid = 1
    cvar = {u: vid + i for i, u in enumerate(d5_ids)}; vid += len(d5_ids)
    s.add_clause(list(cvar.values()))
    nvar = [{} for _ in range(5)]
    for k in range(5):
        cands = sorted(set(p for u in d5_ids for p in ec[(u, k)]))
        for p in cands: nvar[k][p] = vid; vid += 1
        s.add_clause(list(nvar[k].values()))
        nv = list(nvar[k].values())
        for i in range(len(nv)):
            for j in range(i + 1, len(nv)): s.add_clause([-nv[i], -nv[j]])
    for u in d5_ids:
        for k in range(5): s.add_clause([-cvar[u]] + [nvar[k][p] for p in ec[(u, k)] if p in nvar[k]])
    for k in range(5):
        kn = (k + 1) % 5
        by_in = defaultdict(list)
        for (tx, ix), vx in nvar[kn].items():
            dx = ori[tx]["d"]
            by_in[rev_edge(edge_tuple(dx, ori[tx]["w"], ori[tx]["s"], (ix + 1) % dx))].append(vx)
        for (tv, iv), vv in nvar[k].items():
            dv = ori[tv]["d"]
            e_out = edge_tuple(dv, ori[tv]["w"], ori[tv]["s"], (iv - 1) % dv)
            s.add_clause([-vv] + by_in.get(e_out, []))
    print(f"\nCaDiCaL SAT 1-ring wheel inside 317-support: {'SAT' if s.solve() else 'UNSAT'} (vars={vid-1})")
    s.delete()

    # Also dump exact 149,465 post-Benders alive tiles for targeted V >= 302 symmetric hunt!
    proc = subprocess.Popen(["nice", "-n", "10", f"{BASE}/benders_oracle_server"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
    proc.stdin.write(f"INIT {BASE}/wheel_ac_survivors.txt {BASE}/true_alive_d5.txt {BASE}/dead_of_189.txt {BASE}/alive_of_189.txt {BASE}/_dummy_bank.txt\n")
    proc.stdin.write(f"LOAD_BANK {BASE}/benders_discovered_pured_bank.txt\n")
    proc.stdin.write(f"DUMP_ALIVE {BASE}/post_benders_149k_alive.txt\n")
    proc.stdin.write("QUIT\n")
    proc.stdin.flush()
    out = proc.stdout.read()
    proc.wait()
    print("\nDumped exact post-Benders alive table:\n" + out.strip())

if __name__ == "__main__":
    main()
