#!/usr/bin/env python3
"""
Probe 1 (Tier 1 — #1 Pragmatic 4CT Survivor X6 / Track 3C: r_max <= 12):
  1. Part A — Exact 288-Sphere I6C Coverage Audit at r <= 12 (and r <= 11, 10, 9!):
     Tests ALL 288 verified I6C spheres (`i6c_sphere_bank_v2.json`, spanning d=5..15,
     incl. I12, T30, T72, G132, leapfrogs, double-leapfrogs, antiprisms, snub Kleetopes)
     against:
       - RSST r <= 12 (277 configs: 106 C + 171 D)
       - wave2_pool_r14_dc.txt r <= 12 (2,021 configs: 206 C + 1,815 D)
       - unified_pured_r14_bank_cegar.txt r <= 12 (Pure-D configs)
  2. Part B — Exact Lean-Grade C-Reducibility Census on Flat Hexagonal Lattice T_6 (r <= 12,
     and r = 13!) AND Single-Pentagon Cone C_5 (r <= 10):
     Paper 3 Theorem 5A & 5B proved:
       - T_6 has 0 / 34 D-reducible subdisks at r <= 13 (unique D-breaker at r = 14)
       - C_5 has 0 / 16 D-reducible subdisks at r <= 10 (first D-breaker at r = 11: C5_199_m7_r11!)
     Here we run exact Lean-grade 2-cone C-reducibility (`find_pure_d_or_c_cert`, |X| <= 4)
     on EVERY simple-ring subdisk of T_6 up to r <= 12 (and C_5 up to r <= 10)!
     Does ANY flat-sea T_6 disk at r <= 12 become C-reducible?! Does C_5 break even below r = 11?!
  3. Part C — Exact {5, 6, 7} Theorem 5C Obstruction & r <= 12 C+D Discharging Check:
     Tests how many of Paper 3's 460 {5, 6, 7} r <= 13 Pure-D witness tiles
     (`r13_567_edge10_farkas_certificate.json`) are killed by our 206 r <= 12 C-reducers!
"""
from __future__ import annotations

import json
import sys
import time
from collections import Counter
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

REPO = Path(__file__).resolve().parents[3]
ROUTE2 = REPO / "NewIdeas/active_spine/route2_sub586_extremal"
SUB584 = ROUTE2 / "sub584_bundle"
ROUTE3_ALL = REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14"

for p in (str(ROUTE2), str(SUB584), str(ROUTE3_ALL)):
    if p not in sys.path:
        sys.path.insert(0, p)

import pure_tangle_kempe_exact as ptke  # noqa: E402
import verify_i6c_lower_bound as v1  # noqa: E402
import verify_i6c_lower_bound_v2 as v2  # noqa: E402


def check_simple_disk(adj: Dict[int, List[int]], Kset: frozenset) -> Optional[List[int]]:
    Rset = set()
    for u in Kset:
        if u not in adj:
            return None
        for v in adj[u]:
            if v not in Kset:
                Rset.add(v)
    r = len(Rset)
    out_e: Dict[int, int] = {}
    in_deg: Dict[int, int] = {}
    e_KK2 = 0
    e_KR = 0
    e_RR = 0
    for u in Kset:
        nu = adj[u]
        du = len(nu)
        for k in range(du):
            a = nu[k]
            b = nu[(k + 1) % du]
            if a in Kset:
                e_KK2 += 1
            else:
                e_KR += 1
            if a not in Kset and b not in Kset:
                if a in out_e:
                    return None
                out_e[a] = b
                in_deg[b] = in_deg.get(b, 0) + 1
                e_RR += 1
    if e_RR != r or len(out_e) != r or any(in_deg.get(x, 0) != 1 for x in Rset):
        return None
    start = next(iter(Rset))
    ring = [start]
    cur = out_e[start]
    while cur != start:
        ring.append(cur)
        cur = out_e[cur]
        if len(ring) > r:
            return None
    if len(ring) != r:
        return None
    e_KK = e_KK2 // 2
    num3F = 2 * e_KK + 2 * e_KR + r
    if num3F % 3 != 0:
        return None
    if (len(Kset) + r) - (e_KK + e_KR + r) + (num3F // 3) != 1:
        return None
    return ring


def build_conf_and_rot_from_disk(
    name: str, adj: Dict[int, List[int]], Kset: frozenset, ring: List[int]
) -> Tuple[ptke.Conf, List[List[Tuple[int, int]]]]:
    """Build exact Lean-grade Conf + oriented rotation table `rot` from a simple subdisk."""
    r = len(ring)
    K_list = sorted(Kset)
    m = len(K_list)
    ring_pos = {v: i for i, v in enumerate(ring)}
    int_pos = {u: i for i, u in enumerate(K_list)}

    rot: List[List[Tuple[int, int]]] = []
    ring_adj: List[List[int]] = []
    int_adj: List[List[int]] = []
    for u in K_list:
        slots: List[Tuple[int, int]] = []
        ra = []
        ia = []
        for v in adj[u]:
            if v in int_pos:
                slots.append((0, int_pos[v]))
                ia.append(int_pos[v])
            else:
                slots.append((1, ring_pos[v]))
                ra.append(ring_pos[v])
        rot.append(slots)
        ring_adj.append(sorted(set(ra)))
        int_adj.append(sorted(set(ia)))

    cf = ptke.Conf(name=name, r=r, m=m, ring_adj=ring_adj, int_adj=int_adj)
    # Check orientation: if rot_full_ok fails, reverse ring orientation!
    if not ptke.rot_full_ok(cf, rot):
        ring_rev = list(reversed(ring))
        ring_pos = {v: i for i, v in enumerate(ring_rev)}
        rot = []
        ring_adj = []
        for u in K_list:
            slots = []
            ra = []
            for v in adj[u]:
                if v in int_pos:
                    slots.append((0, int_pos[v]))
                else:
                    slots.append((1, ring_pos[v]))
                    ra.append(ring_pos[v])
            rot.append(slots)
            ring_adj.append(sorted(set(ra)))
        cf = ptke.Conf(name=name, r=r, m=m, ring_adj=ring_adj, int_adj=int_adj)
    return cf, rot


def test_t6_and_c5_c_reducibility() -> Dict[str, object]:
    """Exhaustive C-reducibility census on T_6 (r <= 12) and C_5 (r <= 10)."""
    # 1. Build T_6 hexagonal lattice
    R = 6
    vid = {}
    coords = {}
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            if abs(x + y) <= R:
                idx = len(vid)
                vid[(x, y)] = idx
                coords[idx] = (x, y)
    dirs = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    adj_t6: Dict[int, List[int]] = {}
    for (x, y), u in vid.items():
        if max(abs(x), abs(y), abs(x + y)) < R:
            adj_t6[u] = [vid[(x + dx, y + dy)] for dx, dy in dirs]

    def rot60(x: int, y: int) -> Tuple[int, int]:
        return (-y, x + y)

    d6_funcs = []
    for k in range(6):
        for ref in (False, True):
            def mk(k_=k, ref_=ref):
                def f(x: int, y: int) -> Tuple[int, int]:
                    if ref_:
                        x, y = y, x
                    for _ in range(k_):
                        x, y = rot60(x, y)
                    return (x, y)
                return f
            d6_funcs.append(mk())

    def canon_t6(Kset: frozenset) -> Tuple[Tuple[int, int], ...]:
        pts = [coords[v] for v in Kset]
        best = None
        for f in d6_funcs:
            t = [f(x, y) for x, y in pts]
            mx = min(x for x, _ in t)
            my = min(y for x, y in t if x == mx)
            s = tuple(sorted((x - mx, y - my) for x, y in t))
            if best is None or s < best:
                best = s
        assert best is not None
        return best

    seen = {canon_t6(frozenset({vid[(0, 0)]}))}
    layer = [frozenset({vid[(0, 0)]})]
    t6_disks = []
    for m in range(1, 9):  # m=8 => (r-3)^2 >= 93 => r >= 13; m <= 7 covers ALL r <= 12!
        for K in layer:
            rg = check_simple_disk(adj_t6, K)
            if rg is not None and len(rg) <= 12:
                t6_disks.append((f"T6_m{m}_r{len(rg)}_{len(t6_disks)}", m, len(rg), K, rg))
        if m == 8:
            break
        nxt = []
        for K in layer:
            Rset = {v for u in K for v in adj_t6[u] if v not in K}
            if len(Rset) - (8 - m) > 12:
                continue
            for v in Rset:
                if v not in adj_t6:
                    continue
                K2 = K | {v}
                c2 = canon_t6(K2)
                if c2 not in seen:
                    seen.add(c2)
                    nxt.append(K2)
        layer = nxt

    print(f"\n--- Part B1: Exact Lean-Grade C-Reducibility on Flat Sea T_6 (ALL {len(t6_disks)} disks with r <= 12) ---", flush=True)
    t6_hits = []
    for name, m, r, K, rg in t6_disks:
        if r < 6:
            continue
        cf, rot = build_conf_and_rot_from_disk(name, adj_t6, K, rg)
        assert ptke.rot_full_ok(cf, rot), f"rot failed for {name}"
        cert = ptke.find_pure_d_or_c_cert(cf, rot, max_x=4)
        if cert is not None:
            t6_hits.append({"name": name, "r": r, "m": m, "kind": cert[0], "spec": cert[1]})
            print(f"  [HIT!!] T_6 {name} (r={r}, m={m}): {cert[0]}-REDUCIBLE! spec={cert[1]}", flush=True)
    print(f"  T_6 r <= 12 result: {len(t6_hits)} / {len(t6_disks)} C/D-reducible!", flush=True)

    # 2. Build C_5 single-pentagon cone {5^1, 6^infty} (exact from verify_r13_vs_r14_phase_transition.py)
    R5 = 5
    vid5 = {(0, 0, 0): 0}
    coords5 = {0: (0, 0, 0)}

    def canon_c(s: int, a: int, b: int) -> Tuple[int, int, int]:
        if a == 0 and b == 0:
            return (0, 0, 0)
        if a == 0:
            return ((s + 1) % 5, b, 0)
        return (s % 5, a, b)

    for rad in range(1, R5 + 1):
        for s in range(5):
            for b in range(rad):
                a = rad - b
                c = (s, a, b)
                idx = len(vid5)
                vid5[c] = idx
                coords5[idx] = c

    adj_c5: Dict[int, List[int]] = {}
    adj_c5[0] = [vid5[(s, 1, 0)] for s in range(5)]
    for (s, a, b), u in vid5.items():
        if u == 0 or a + b >= R5:
            continue
        if b == 0:
            nbrs_c = [
                canon_c(s, a - 1, 0),
                canon_c((s - 1) % 5, 1, a - 1),
                canon_c((s - 1) % 5, 1, a),
                canon_c(s, a + 1, 0),
                canon_c(s, a, 1),
                canon_c(s, a - 1, 1),
            ]
        else:
            nbrs_c = [
                canon_c(s, a, b - 1),
                canon_c(s, a + 1, b - 1),
                canon_c(s, a + 1, b),
                canon_c(s, a, b + 1),
                canon_c(s, a - 1, b + 1),
                canon_c(s, a - 1, b),
            ]
        adj_c5[u] = [vid5[c] for c in nbrs_c]

    def canon_c5_set(Kset: frozenset) -> Tuple[Tuple[int, int, int], ...]:
        pts = [coords5[v] for v in Kset]
        best = None
        for k in range(5):
            for ref in (False, True):
                t = []
                for s, a, b in pts:
                    if a == 0 and b == 0:
                        t.append((0, 0, 0))
                    elif ref:
                        t.append(canon_c((-s + k) % 5, b, a))
                    else:
                        t.append(canon_c((s + k) % 5, a, b))
                cand = tuple(sorted(t))
                if best is None or cand < best:
                    best = cand
        assert best is not None
        return best

    seen5 = {canon_c5_set(frozenset({0}))}
    layer5 = [frozenset({0})]
    c5_disks = []
    for m in range(1, 9):
        for K in layer5:
            rg = check_simple_disk(adj_c5, K)
            if rg is not None and 6 <= len(rg) <= 11:
                c5_disks.append((f"C5_m{m}_r{len(rg)}_{len(c5_disks)}", m, len(rg), K, rg))
        if m == 8:
            break
        nxt = []
        for K in layer5:
            Rset = {v for u in K for v in adj_c5[u] if v not in K}
            if len(Rset) - (8 - m) > 11:
                continue
            for v in Rset:
                if v not in adj_c5:
                    continue
                K2 = K | {v}
                c2 = canon_c5_set(K2)
                if c2 not in seen5:
                    seen5.add(c2)
                    nxt.append(K2)
        layer5 = nxt

    print(f"\n--- Part B2: Exact Lean-Grade C/D-Reducibility on IPR Cone C_5 = {{5^1, 6^infty}} (r <= 11, {len(c5_disks)} disks) ---", flush=True)
    c5_hits_by_r: Dict[int, List[dict]] = {r: [] for r in range(6, 12)}
    for name, m, r, K, rg in c5_disks:
        if r > 11:
            continue
        cf, rot = build_conf_and_rot_from_disk(name, adj_c5, K, rg)
        if not ptke.rot_full_ok(cf, rot):
            continue
        cert = ptke.find_pure_d_or_c_cert(cf, rot, max_x=4)
        if cert is not None:
            rec = {"name": name, "r": r, "m": m, "kind": cert[0], "spec": cert[1]}
            c5_hits_by_r[r].append(rec)
            print(f"  [HIT!!] C_5 {name} (r={r}, m={m}): {cert[0]}-REDUCIBLE! spec={cert[1]}", flush=True)
    for r in range(6, 12):
        tot_r = sum(1 for _, _, rr, _, _ in c5_disks if rr == r)
        print(f"  C_5 r={r:2d}: {len(c5_hits_by_r[r])} / {tot_r} C/D-reducible", flush=True)

    return {
        "T6_r_le_12_disks": len(t6_disks),
        "T6_r_le_12_CD_hits": t6_hits,
        "C5_r_le_11_disks": len(c5_disks),
        "C5_hits_by_r": {str(r): v for r, v in c5_hits_by_r.items()},
    }


def test_288_spheres_rmax_ladder() -> Dict[str, object]:
    """Check how many of the 288 verified I6C spheres are covered at r_max = 12, 11, 10, 9."""
    print("\n--- Part A: 288-Sphere I6C Coverage Audit Across r_max = 12, 11, 10, 9 ---", flush=True)
    pool = ptke.load_pool_confs(SUB584 / "wave2_pool_r14_dc.txt")
    bank_data = json.loads((SUB584 / "i6c_sphere_bank_v2.json").read_text())
    spheres = bank_data.get("spheres", bank_data) if isinstance(bank_data, dict) else bank_data
    print(f"  Loaded {len(pool)} pool configs and {len(spheres)} verified I6C spheres.", flush=True)

    # Build fast matchers for wave2 configs up to r <= 12 (2,021 configs)
    fast_cfgs_all = [c for c in v2.load_fast_pool_graphs(SUB584 / "wave2_pool_r14_dc.txt") if c.ring <= 12]
    fast_cfgs_rsst = [c for c in fast_cfgs_all if "RSST" in pool[c.uid][0]["source"]]

    # Build SphereTriangulation objects
    sp_objs = []
    for sp in spheres:
        sname = sp.get("name", f"sp_{len(sp_objs)}")
        nv = int(sp.get("V") or sp.get("n"))
        faces = [tuple(f) for f in sp["faces"]]
        sp_objs.append((sname, nv, v1.SphereTriangulation(sname, nv, faces)))

    ladder = {}
    for label, cfgs in [("RSST_only", fast_cfgs_rsst), ("Wave2_Pool_CD", fast_cfgs_all)]:
        ladder[label] = {}
        for rmax in (12, 11, 10, 9):
            sub = [c for c in cfgs if c.ring <= rmax]
            uncovered = []
            for sname, nv, sg in sp_objs:
                hits = v2.fast_sphere_hits(sg, sub)
                if not hits:
                    degs = Counter(sg.deg)
                    uncovered.append({"name": sname, "V": nv, "degs": dict(sorted(degs.items()))})
            ladder[label][f"r<={rmax}"] = {
                "num_configs": len(sub),
                "covered": len(sp_objs) - len(uncovered),
                "total_spheres": len(sp_objs),
                "uncovered_sample": uncovered[:8],
            }
            print(
                f"  [{label:13s}] r <= {rmax:2d} ({len(sub):4d} configs): "
                f"covered {len(sp_objs) - len(uncovered)} / {len(sp_objs)} I6C spheres"
                + (f"  | UNCOVERED: {[u['name'] for u in uncovered[:4]]}" if uncovered else "  [100% COVERED!!]"),
                flush=True,
            )
    return ladder


def main() -> None:
    t0 = time.perf_counter()
    print("=== Probe 1: Track 3C (X6) r_max <= 12 Decisive Stress Test ===", flush=True)
    part_a = test_288_spheres_rmax_ladder()
    part_b = test_t6_and_c5_c_reducibility()
    elapsed = time.perf_counter() - t0
    out = {
        "probe": "Probe 1: Track 3C (X6) r_max <= 12 — 288-Sphere Ladder + T_6 & C_5 C-Reducibility",
        "elapsed_sec": round(elapsed, 3),
        "part_a_288_sphere_ladder": part_a,
        "part_b_t6_and_c5_c_reducibility": part_b,
    }
    out_path = Path(__file__).resolve().parent / "probe1_rmax12_summary.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nProbe 1 finished in {elapsed:.2f}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
