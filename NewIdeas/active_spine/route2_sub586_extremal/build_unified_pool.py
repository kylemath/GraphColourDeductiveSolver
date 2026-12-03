#!/usr/bin/env python3
"""
Builds:
  1. rules281_s20.txt (SCALE 20, PARTS3B 281 — exact mirror-closed pure 2-ball rules from Route 1 / 4ca57d306)
  2. active_586.txt (the 586 RSST configs from Route 1)
  3. unified_pool_r14.txt & unified_pool_r14_meta.json:
     - [0..632]: RSST 633 configs (all r <= 14, 249 D + 384 C)
     - [633..]: External configs from pool_configs.json strictly with ring <= 14
     - Plus Route 3's 1,340 newly discovered r = 9..14 Pure-D configurations (converted to planar cyclic rotations
       and verified for exact triangular face structure & self-rotOK!).
"""

import collections
import json
import math
from pathlib import Path

ARCHIVE = Path("/Users/kylemathewson/GraphColouringAssorted/GraphColourScratchArchive")
REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
OUT_DIR = REPO / "NewIdeas/active_spine/route2_sub586_extremal"
ROUTE3 = REPO / "NewIdeas/active_spine/route3_steinberger_r14"

POOL_TXT = ARCHIVE / "backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt"
POOL_JSON = ARCHIVE / "backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"
RULES_586_2520 = ARCHIVE / "GCOct26/overnight_campaign/expedition_v2/verified/rules_pb_c586_drop1_mc.txt"
ACTIVE_586_SRC = ARCHIVE / "archive/4ct_studio/sub586/active_586_drop593.txt"


def build_rules281_s20():
    lines = [l.strip() for l in RULES_586_2520.read_text().splitlines() if l.strip()]
    assert lines[0] == "SCALE 2520"
    assert lines[1] == "PARTS3B 281"
    out = ["SCALE 20", "PARTS3B 281"]
    for line in lines[2:]:
        toks = line.split()
        w = int(toks[3])
        assert w % 126 == 0, f"Weight {w} not divisible by 126"
        toks[3] = str(w // 126)
        out.append(" ".join(toks))
    (OUT_DIR / "rules281_s20.txt").write_text("\n".join(out) + "\n")
    act_ids = sorted({int(x) for x in ACTIVE_586_SRC.read_text().split()})
    assert len(act_ids) == 586
    (OUT_DIR / "active_586.txt").write_text("\n".join(str(x) for x in act_ids) + "\n")
    print(f"[1/3] Wrote rules281_s20.txt (SCALE 20, 281 parts) and active_586.txt ({len(act_ids)} configs).")


def reconstruct_near_triangulation_rot(r: int, m: int, edges):
    """
    Given ring 0..r-1 (cyclic outer face 0 -> 1 -> ... -> r-1 -> 0) and interior vertices r..r+m-1,
    plus all non-ring edges (u, v), compute the exact CCW cyclic rotation rot[a] (for a in 0..m-1)
    using Tutte's barycentric harmonic planar embedding (100% exact for 2-connected near-triangulations
    where every interior vertex has >= 3 neighbors and all interior faces are triangles!).
    Verifies every interior face is a triangle and matches verify_config_self_rotok!
    """
    n = r + m
    adj = [set() for _ in range(n)]
    for i in range(r):
        j = (i + 1) % r
        adj[i].add(j)
        adj[j].add(i)
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)

    # Check degrees of interior vertices >= 5
    for a in range(m):
        if len(adj[r + a]) < 5:
            return None

    # Tutte barycentric coordinates: place ring 0..r-1 on unit circle CCW: angle = 2*pi*i/r
    xs = [0.0] * n
    ys = [0.0] * n
    for i in range(r):
        ang = 2.0 * math.pi * i / r
        xs[i] = math.cos(ang)
        ys[i] = math.sin(ang)

    # Solve linear system for interior vertices r..r+m-1 via Gauss-Seidel / exact Gaussian elimination
    # Since m <= 16, direct Gaussian elimination on m x m matrix is tiny and exact!
    A = [[0.0] * m for _ in range(m)]
    bx = [0.0] * m
    by = [0.0] * m
    for a in range(m):
        u = r + a
        deg_u = float(len(adj[u]))
        A[a][a] = deg_u
        for nb in adj[u]:
            if nb < r:
                bx[a] += xs[nb]
                by[a] += ys[nb]
            else:
                A[a][nb - r] -= 1.0

    # Gaussian elimination with partial pivoting
    M_mat = [A[i][:] + [bx[i], by[i]] for i in range(m)]
    for col in range(m):
        piv = max(range(col, m), key=lambda row: abs(M_mat[row][col]))
        if abs(M_mat[piv][col]) < 1e-12:
            return None
        M_mat[col], M_mat[piv] = M_mat[piv], M_mat[col]
        div = M_mat[col][col]
        for j in range(col, m + 2):
            M_mat[col][j] /= div
        for row in range(m):
            if row != col and abs(M_mat[row][col]) > 1e-15:
                factor = M_mat[row][col]
                for j in range(col, m + 2):
                    M_mat[row][j] -= factor * M_mat[col][j]

    for a in range(m):
        xs[r + a] = M_mat[a][m]
        ys[r + a] = M_mat[a][m + 1]

    # Build CCW cyclic order around all n vertices
    rot_all = {}
    for u in range(n):
        nbs = sorted(adj[u], key=lambda nb: math.atan2(ys[nb] - ys[u], xs[nb] - xs[u]))
        rot_all[u] = nbs

    # Verify planar faces: outer face must be (0, r-1, r-2, ..., 1) of length r,
    # and all other faces must be triangles (2*E - r == 3 * F_int)!
    succ = {}
    for u, nbs in rot_all.items():
        d = len(nbs)
        for k in range(d):
            # Around u CCW, dart (v -> u) is followed by (u -> prev_CCW(v)) for CCW interior faces
            # Let's check: if ring is CCW 0 -> 1 -> ... -> r-1, interior is to the LEFT of i -> (i+1)%r.
            # If dart (u -> v) bounds face on its LEFT, next dart is (v -> prev_CCW_at_v(u))!
            v = nbs[k]
            rv = rot_all[v]
            idx_u = rv.index(u)
            succ[(u, v)] = (v, rv[(idx_u - 1) % len(rv)])

    seen = set()
    tri_faces = 0
    outer_faces = 0
    for dart in succ:
        if dart in seen:
            continue
        cyc = []
        cur = dart
        while cur not in seen:
            seen.add(cur)
            cyc.append(cur[0])
            cur = succ[cur]
        if len(cyc) == 3:
            tri_faces += 1
        elif len(cyc) == r and set(cyc) == set(range(r)):
            # Check cyclic order is 0 -> r-1 -> ... -> 1 (clockwise = outer face on its left!)
            i0 = cyc.index(0)
            cyc_rot = [cyc[(i0 + k) % r] for k in range(r)]
            expected = [0] + list(range(r - 1, 0, -1))
            if cyc_rot == expected:
                outer_faces += 1
            else:
                return None
        else:
            return None

    total_undir_edges = sum(len(adj[u]) for u in range(n)) // 2
    if outer_faces != 1 or 3 * tri_faces + r != 2 * total_undir_edges:
        return None
    if n - total_undir_edges + (tri_faces + 1) != 2:
        return None

    # Format rot for interior vertices 0..m-1 (corresponding to r..r+m-1):
    # Check orientation convention of pool_configs.json (let's verify self_rotok!)
    rot_out = []
    ring_sets = [set() for _ in range(m)]
    for a in range(m):
        u = r + a
        row = []
        for nb in rot_all[u]:
            if nb < r:
                row.append((1, nb))
                ring_sets[a].add(nb)
            else:
                row.append((0, nb - r))
        rot_out.append(row)

    # Check verify_config_self_rotok
    for a in range(m):
        g = len(rot_out[a])
        for k in range(g):
            s0 = rot_out[a][k]
            s1 = rot_out[a][(k + 1) % g]
            if s1[0] == 0 and s0[0] == 1 and s0[1] not in ring_sets[s1[1]]:
                return None
            if s0[0] == 0 and s1[0] == 1 and s1[1] not in ring_sets[s0[1]]:
                return None
    return rot_out


def main():
    build_rules281_s20()

    raw_pool = json.loads(POOL_JSON.read_text())
    cfgs_json = raw_pool["configs"] if isinstance(raw_pool, dict) else raw_pool
    assert len(cfgs_json) == 4095

    kept = []
    skipped_r15 = 0
    for c in cfgs_json:
        if c["id"] >= 633 and c["ring"] > 14:
            skipped_r15 += 1
            continue
        rot = []
        for row in c["rot"]:
            rot.append([(0 if kind == "I" else 1, int(val)) for kind, val in row])
        kept.append({
            "orig_id": c["id"],
            "name": c["name"],
            "source": c["source"],
            "kind": c["kind"],
            "tier": c.get("tier", "X"),
            "rim_pinned": int(c.get("rim_pinned", 0)),
            "ring": c["ring"],
            "m": c["m"],
            "deg": c["deg"],
            "rot": rot,
            "kc_line": c.get("kc_line", ""),
        })
    print(f"[2/3] From pool_configs.json: kept {len(kept)} r<=14 configs (633 RSST + {len(kept)-633} ext; skipped {skipped_r15} with r>14).")

    # Also load Route 3's 1,340 newly discovered r = 9..14 Pure-D configurations!
    r3_files = [
        "benders_discovered_pured_bank.txt",
        "phase3_extra_pured_bank.txt",
        "phase3_extra_pured_bank_r2.txt",
        "phase4_crown_non2ball_cfgs.txt",
        "phase5_crown15_cfgs.txt",
        "phase6_crown15_cfgs.txt",
        "phase6_diamond12_cfgs.txt",
    ]
    r3_added = 0
    r3_failed = 0
    for fname in r3_files:
        fpath = ROUTE3 / fname
        if not fpath.exists():
            continue
        for idx, line in enumerate(fpath.read_text().splitlines()):
            line = line.strip()
            if not line.startswith("CFG "):
                continue
            toks = line.split()
            r_val = int(toks[2].split("=")[1])
            m_val = int(toks[3].split("=")[1])
            if r_val > 14:
                continue
            edges = []
            for tok in toks[7:]:
                if ":" in tok:
                    u, v = tok.split(":")
                    edges.append((int(u), int(v)))
            rot = reconstruct_near_triangulation_rot(r_val, m_val, edges)
            if rot is None:
                r3_failed += 1
                continue
            degs = [len(row) for row in rot]
            kept.append({
                "orig_id": 100000 + r3_added,
                "name": f"r3_{fname.split('_')[0]}_{idx}_r{r_val}_m{m_val}",
                "source": "ROUTE3_PURED",
                "kind": "D",
                "tier": "D",
                "rim_pinned": 0,
                "ring": r_val,
                "m": m_val,
                "deg": degs,
                "rot": rot,
                "r3_edges": edges,
            })
            r3_added += 1

    print(f"[3/3] Reconstructed {r3_added} Route-3 r<=14 Pure-D configs (failed={r3_failed}). Total unified r<=14 pool: {len(kept)} configs!")

    # Write unified_pool_r14.txt in exact pool_input.txt format (with dummy 1-rule header + CONFIGS N)
    out_lines = [
        "SCALE 20",
        "PARTS 1",
        "dummy 5 0 5 9 5 9 0 5 9 5 9 0 5 9 5 9 0 5 9 5 9 0 5 9 5 9 0",
        f"CONFIGS {len(kept)}",
    ]
    meta = []
    for new_id, c in enumerate(kept):
        if new_id < 633:
            assert c["orig_id"] == new_id, f"RSST index mismatch at {new_id}"
        hdr = f"{new_id} {c['name']} {c['source']} {c['kind']} {c['tier']} {c['rim_pinned']} {c['ring']} {c['m']}"
        out_lines.append(hdr)
        for row in c["rot"]:
            rtoks = [str(len(row))]
            for kind, val in row:
                rtoks.extend([str(kind), str(val)])
            out_lines.append("  " + " ".join(rtoks))
        meta.append({
            "id": new_id,
            "orig_id": c["orig_id"],
            "name": c["name"],
            "source": c["source"],
            "kind": c["kind"],
            "ring": c["ring"],
            "m": c["m"],
            "deg": c["deg"],
            "rot": c["rot"],
        })

    (OUT_DIR / "unified_pool_r14.txt").write_text("\n".join(out_lines) + "\n")
    (OUT_DIR / "unified_pool_r14_meta.json").write_text(json.dumps(meta))
    print(f"Saved unified_pool_r14.txt and unified_pool_r14_meta.json ({len(kept)} configs).")


if __name__ == "__main__":
    main()
