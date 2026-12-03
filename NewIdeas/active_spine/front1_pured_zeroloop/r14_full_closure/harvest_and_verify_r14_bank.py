#!/usr/bin/env python3
"""
Step 1: Harvest, deduplicate (modulo 2r planar disk isomorphism), structurally validate,
and exact-verify (zero-truncation 3-cone `dred_exact`, 4 workers, `nice -n 5`) a unified
`r <= 14` Pure-D configuration bank from ALL five sources:
  1. `RSST_249`       — `FourColor/Discharging/DischargingData633.lean` + `FastTangleData633.lean`
  2. `GOAL1_RAW_1308` — `NewIdeas/archive/goal1_pured_zeroloop_spine/_raw_synthesized_pured_patches.py`
  3. `POOL_R16`       — `~/GraphColouringAssorted/.../w16_bridge/pool_r16.txt` (`kind == D, r <= 14`)
  4. `SW_EXPANDED`    — `~/GraphColouringAssorted/.../compact_rules/sw_pool_expanded.txt` (`kind == D, r <= 14`)
  5. `ROUTE3_1340`    — `NewIdeas/active_spine/route3_steinberger_r14/*{bank,cfgs}*.txt`

Outputs:
  `NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure/unified_pured_r14_bank.json`
"""
from __future__ import annotations

from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
FRONT1 = HERE.parent
REPO = HERE.parents[3]
ROUTE3 = REPO / "NewIdeas" / "active_spine" / "route3_steinberger_r14"
ARCHIVE_G1 = REPO / "NewIdeas" / "archive" / "goal1_pured_zeroloop_spine"
SCRATCH = Path.home() / "GraphColouringAssorted" / "GraphColourScratchArchive" / "dissipation" / "race_to_corners"

sys.path.insert(0, str(REPO / "referee_kit"))
import generate_from_first_principles as gfp  # noqa: E402

DRED_BIN = ROUTE3 / "dred_exact"
assert DRED_BIN.is_file(), f"Missing read-only dred_exact binary at {DRED_BIN}"


def canonical_planar_cfg_sig(r: int, m: int, rot: list[list[tuple[bool, int]]]) -> tuple:
    """Exact 2r-dihedral planar disk isomorphism canonical signature (ring-anchored BFS)."""
    # Precompute for each ring vertex t the unique interior neighbor across ring edge (t, (t+1)%r)
    ring_edge_int: dict[tuple[int, int], int] = {}
    for a in range(m):
        row = rot[a]
        ga = len(row)
        for k in range(ga):
            u, w = row[k], row[(k + 1) % ga]
            if u[0] and w[0]:
                ring_edge_int[(u[1], w[1])] = a

    best = None
    for mirror in (False, True):
        # Remap rot under mirror if needed: reverse each row and reflect ring index t -> (r - 1 - t)
        if not mirror:
            cur_rot = rot
            edge_map = ring_edge_int
        else:
            cur_rot = [[(is_r, (r - 1 - v) if is_r else v) for is_r, v in reversed(row)] for row in rot]
            edge_map = {}
            for a in range(m):
                row = cur_rot[a]
                ga = len(row)
                for k in range(ga):
                    u, w = row[k], row[(k + 1) % ga]
                    if u[0] and w[0]:
                        edge_map[(u[1], w[1])] = a
        for sh in range(r):
            # Relabel ring t -> (t - sh) % r; BFS interior vertices starting from ring edges (0,1), (1,2), ...
            int_id: dict[int, int] = {}
            order: list[int] = []
            for t_new in range(r):
                t_old = (t_new + sh) % r
                t2_old = (t_old + 1) % r
                a0 = edge_map.get((t_old, t2_old))
                if a0 is not None and a0 not in int_id:
                    int_id[a0] = len(order)
                    order.append(a0)
            q_idx = 0
            while q_idx < len(order):
                a = order[q_idx]
                q_idx += 1
                row = cur_rot[a]
                # Start row at its minimum mapped-id neighbor (deterministic anchor)
                mapped_row = [((v - sh) % r if is_r else r + int_id.get(v, m + 999)) for is_r, v in row]
                # Find smallest already-assigned entry to break rotation ambiguity cleanly
                min_k = min(range(len(row)), key=lambda k: (mapped_row[k], k))
                for off in range(len(row)):
                    is_r, v = row[(min_k + off) % len(row)]
                    if not is_r and v not in int_id:
                        int_id[v] = len(order)
                        order.append(v)
            # Encode normalized rotation table
            enc_rows = []
            for a in order:
                row = cur_rot[a]
                mrow = [((0, (v - sh) % r) if is_r else (1, int_id[v])) for is_r, v in row]
                # Rotate row to lex-min cyclic shift
                g = len(mrow)
                best_row = min(tuple(mrow[k:] + mrow[:k]) for k in range(g))
                enc_rows.append(best_row)
            sig = (r, m, tuple(enc_rows))
            if best is None or sig < best:
                best = sig
    assert best is not None
    return best


def check_rotation_coherence(r: int, m: int, degs: list[int], rot: list[list[tuple[bool, int]]]) -> bool:
    """Exact facial-triangle & boundary coherence check on a planar disk rotation table."""
    if not (4 <= r <= 14 and m >= 1 and len(degs) == m and len(rot) == m):
        return False
    for a in range(m):
        row = rot[a]
        g = degs[a]
        if g < 5 or len(row) != g or len(set(row)) != g:
            return False
        for is_r, v in row:
            if is_r:
                if not (0 <= v < r):
                    return False
            else:
                if not (0 <= v < m) or v == a:
                    return False
    # Check every interior edge (a, b) has matching reversed adjacent triangles
    for a in range(m):
        row_a = rot[a]
        ga = len(row_a)
        for k, (is_r, v) in enumerate(row_a):
            if not is_r:
                b = v
                x = row_a[(k - 1) % ga]
                y = row_a[(k + 1) % ga]
                row_b = rot[b]
                gb = len(row_b)
                try:
                    kb = row_b.index((False, a))
                except ValueError:
                    return False
                # Opposite cyclic order around shared facial triangles (a, b, x) and (a, b, y)
                if row_b[(kb + 1) % gb] != x or row_b[(kb - 1) % gb] != y:
                    return False
            else:
                # Ring vertex t: if next neighbor around a is also ring, must be (t+1)%r
                nxt = row_a[(k + 1) % ga]
                if nxt[0] and nxt[1] != (v + 1) % r:
                    return False
    # Check every ring edge (t, (t+1)%r) appears in exactly one interior vertex's rotation
    ring_edge_hits = Counter()
    for a in range(m):
        row_a = rot[a]
        ga = len(row_a)
        for k in range(ga):
            u = row_a[k]
            w = row_a[(k + 1) % ga]
            if u[0] and w[0]:
                if w[1] != (u[1] + 1) % r:
                    return False
                ring_edge_hits[u[1]] += 1
    if any(ring_edge_hits[t] != 1 for t in range(r)):
        return False
    return True


def rot_to_edge_list(r: int, m: int, rot: list[list[tuple[bool, int]]]) -> list[tuple[int, int]]:
    """Extract unique undirected non-ring edges in `dred_exact` vertex numbering (0..r-1 ring, r..r+m-1 int)."""
    edges = set()
    for a in range(m):
        u = r + a
        for is_r, v in rot[a]:
            w = v if is_r else r + v
            edges.add((min(u, w), max(u, w)))
    return sorted(edges)


def reconstruct_rot_from_edges(r: int, m: int, edges: list[tuple[int, int]]) -> tuple[list[int], list[list[tuple[bool, int]]]] | None:
    """Reconstruct exact consistently-oriented planar rotation table from `(r, m, edges)`."""
    n = r + m
    adj: list[set[int]] = [set() for _ in range(n)]
    ring_edges = set()
    for t in range(r):
        u, v = t, (t + 1) % r
        ring_edges.add((min(u, v), max(u, v)))
    for u, v in edges:
        if u == v or not (0 <= u < n and 0 <= v < n):
            return None
        adj[u].add(v)
        adj[v].add(u)
    # Build undirected cyclic order around each interior vertex a (vertex r + a)
    cycles: list[list[int]] = []
    for a in range(m):
        va = r + a
        nbrs = sorted(adj[va])
        g = len(nbrs)
        if g < 5:
            return None
        nbr_set = set(nbrs)
        # Induced link edges among nbrs: interior-touching edges in adj + ring boundary edges
        link_adj: dict[int, list[int]] = {u: [] for u in nbrs}
        for u in nbrs:
            for w in nbrs:
                if u >= w:
                    continue
                is_e = (w in adj[u]) if (u >= r or w >= r) else ((u, w) in ring_edges)
                if is_e:
                    link_adj[u].append(w)
                    link_adj[w].append(u)
        # Find simple Hamiltonian cycle of length g (usually every vertex has deg 2 in link_adj)
        if all(len(link_adj[u]) == 2 for u in nbrs):
            cyc = [nbrs[0]]
            prev, cur = nbrs[0], link_adj[nbrs[0]][0]
            while cur != nbrs[0] and len(cyc) <= g:
                cyc.append(cur)
                n0, n1 = link_adj[cur]
                nxt = n1 if n0 == prev else n0
                prev, cur = cur, nxt
            if len(cyc) != g or cur != nbrs[0]:
                return None
        else:
            # Rare case: chord in neighborhood (e.g. non-chordless link); backtrack Hamiltonian cycle
            # Preferring edges that share a common facial triangle (two common neighbors or ring edge)
            used = {nbrs[0]}
            cyc_found = None

            def bt(path: list[int]) -> bool:
                nonlocal cyc_found
                if len(path) == g:
                    if nbrs[0] in link_adj[path[-1]]:
                        cyc_found = list(path)
                        return True
                    return False
                u = path[-1]
                for w in link_adj[u]:
                    if w not in used:
                        used.add(w)
                        path.append(w)
                        if bt(path):
                            return True
                        path.pop()
                        used.remove(w)
                return False

            if not bt([nbrs[0]]) or cyc_found is None:
                return None
            cyc = cyc_found
        cycles.append(cyc)

    # Orient all interior cycles consistently with ring 0 -> 1 -> ... -> r-1 -> 0
    oriented: list[list[int] | None] = [None] * m
    q: deque[int] = deque()
    for a in range(m):
        cyc = cycles[a]
        g = len(cyc)
        found_dir = 0
        for k in range(g):
            u, w = cyc[k], cyc[(k + 1) % g]
            if u < r and w < r:
                if w == (u + 1) % r:
                    found_dir = 1
                    break
                elif u == (w + 1) % r:
                    found_dir = -1
                    break
        if found_dir != 0:
            oriented[a] = cyc if found_dir == 1 else list(reversed(cyc))
            q.append(a)
    if not q:
        return None
    while q:
        a = q.popleft()
        ca = oriented[a]
        assert ca is not None
        ga = len(ca)
        for k, v in enumerate(ca):
            if v >= r:
                b = v - r
                if oriented[b] is None:
                    x = ca[(k - 1) % ga]
                    y = ca[(k + 1) % ga]
                    cb = cycles[b]
                    gb = len(cb)
                    kb = cb.index(r + a)
                    if cb[(kb + 1) % gb] == x and cb[(kb - 1) % gb] == y:
                        oriented[b] = cb
                    elif cb[(kb - 1) % gb] == x and cb[(kb + 1) % gb] == y:
                        oriented[b] = list(reversed(cb))
                    else:
                        return None
                    q.append(b)
    if any(c is None for c in oriented):
        return None
    rot = [[(v < r, v if v < r else v - r) for v in c] for c in oriented]  # type: ignore[union-attr]
    degs = [len(row) for row in rot]
    if not check_rotation_coherence(r, m, degs, rot):
        # Try opposite global ring orientation (in case edge list was mirrored)
        rot_rev = [list(reversed(row)) for row in rot]
        # Wait: reversing ring order changes (t, t+1) to (t+1, t), so remap ring t -> (r - 1 - t)
        rot_mir = [[(is_r, (r - 1 - v) if is_r else v) for is_r, v in reversed(row)] for row in rot]
        if check_rotation_coherence(r, m, degs, rot_mir):
            return degs, rot_mir
        return None
    return degs, rot


def parse_pool_txt(path: Path, src_tag: str) -> list[tuple[str, int, int, list[int], list[list[tuple[bool, int]]]]]:
    out = []
    lines = path.read_text(encoding="utf-8").splitlines()
    i = 0
    while i < len(lines) and not lines[i].startswith("CONFIGS"):
        i += 1
    if i >= len(lines):
        return out
    n_cfgs = int(lines[i].split()[1])
    i += 1
    for _ in range(n_cfgs):
        parts = lines[i].split()
        cid, name, kind, r, m = int(parts[0]), parts[1], parts[3], int(parts[6]), int(parts[7])
        i += 1
        degs = []
        rot = []
        for _a in range(m):
            toks = [int(x) for x in lines[i].split()]
            i += 1
            g = toks[0]
            degs.append(g)
            row = [(toks[1 + 2 * k] == 1, toks[2 + 2 * k]) for k in range(g)]
            rot.append(row)
        if kind == "D" and r <= 14:
            out.append((f"{src_tag}:{cid}:{name}", r, m, degs, rot))
    return out


def parse_route3_txt(path: Path) -> list[tuple[str, int, int, list[int], list[list[tuple[bool, int]]]]]:
    out = []
    src_tag = path.stem
    for idx, line in enumerate(path.read_text(encoding="utf-8").splitlines()):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        m_r = re.search(r"\br=(\d+)\b", line)
        m_m = re.search(r"\bm=(\d+)\b", line)
        m_e = re.search(r"\bedges=(\d+)\s+(.*)$", line)
        if not (m_r and m_m and m_e):
            continue
        r = int(m_r.group(1))
        m = int(m_m.group(1))
        if r > 14:
            continue
        ne = int(m_e.group(1))
        edge_toks = m_e.group(2).split()[:ne]
        edges = []
        for tok in edge_toks:
            u_s, v_s = tok.split(":")
            edges.append((int(u_s), int(v_s)))
        rec = reconstruct_rot_from_edges(r, m, edges)
        if rec is None:
            continue
        degs, rot = rec
        out.append((f"R3:{src_tag}:{idx}", r, m, degs, rot))
    return out


def run_dred_batch(batch: list[tuple[int, int, int, list[tuple[int, int]]]]) -> list[tuple[int, bool, int, int]]:
    lines = []
    for idx, r, m, edges in batch:
        eflat = " ".join(f"{u} {v}" for u, v in edges)
        lines.append(f"C{idx} {r} {m} {len(edges)} {eflat}")
    inp = "\n".join(lines) + "\n"
    res = subprocess.run(
        ["nice", "-n", "5", str(DRED_BIN)],
        input=inp,
        capture_output=True,
        text=True,
        check=True,
    )
    out = []
    for line in res.stdout.splitlines():
        if not line.startswith("C"):
            continue
        toks = line.split()
        idx = int(toks[0][1:])
        kv = dict(t.split("=") for t in toks[1:] if "=" in t)
        out.append((idx, kv["D"] == "true", int(kv["S0"]), int(kv["rounds"])))
    assert len(out) == len(batch), f"dred_exact output count mismatch: {len(out)} vs {len(batch)}"
    return out


def main() -> None:
    t0 = time.perf_counter()
    print("=== Harvesting ALL r <= 14 Pure-D Sources ===")

    raw_items: list[tuple[str, int, int, list[int], list[list[tuple[bool, int]]]]] = []
    src_raw_counts = Counter()

    # 1. RSST 249 Pure-D
    _, cfgs633 = gfp.parse_schemas_and_configs(str(REPO / "FourColor" / "Discharging" / "DischargingData633.lean"))
    _, _, _, _, _, cprogs = gfp.parse_unified_tangle_data(str(REPO / "FourColor" / "Tangles" / "FastTangleData633.lean"))
    for cid in range(633):
        if cid not in cprogs:
            _, r, m, degs, rot = cfgs633[cid]
            raw_items.append((f"RSST:{cid}", r, m, list(degs), [list(rw) for rw in rot]))
            src_raw_counts["RSST_249"] += 1

    # 2. Archived Goal 1 synthesized 1,308 patches
    sys.path.insert(0, str(ARCHIVE_G1))
    import _raw_synthesized_pured_patches as rsp  # noqa: E402
    for idx, (r, m, degs, rot) in enumerate(rsp.RAW_EXTRA_PURED_PATCHES):
        if r <= 14:
            raw_items.append((f"G1RAW:{idx}", int(r), int(m), list(degs), [list(rw) for rw in rot]))
            src_raw_counts["GOAL1_RAW_1308"] += 1

    # 3. Archive pool_r16.txt (kind == D, r <= 14)
    p16 = SCRATCH / "team_southwest" / "w16_bridge" / "pool_r16.txt"
    items_p16 = parse_pool_txt(p16, "POOL16")
    raw_items.extend(items_p16)
    src_raw_counts["POOL_R16"] += len(items_p16)

    # 4. Archive sw_pool_expanded.txt (kind == D, r <= 14)
    psw = SCRATCH / "team_southwest" / "compact_rules" / "sw_pool_expanded.txt"
    items_sw = parse_pool_txt(psw, "SWEXP")
    raw_items.extend(items_sw)
    src_raw_counts["SW_EXPANDED"] += len(items_sw)

    # 5. Route 3's 7 newly discovered Pure-D banks (read-only!)
    r3_files = [
        "benders_discovered_pured_bank.txt",
        "phase3_extra_pured_bank.txt",
        "phase3_extra_pured_bank_r2.txt",
        "phase4_crown_non2ball_cfgs.txt",
        "phase5_crown15_cfgs.txt",
        "phase6_crown15_cfgs.txt",
        "phase6_diamond12_cfgs.txt",
    ]
    for fn in r3_files:
        fp = ROUTE3 / fn
        if fp.is_file():
            its = parse_route3_txt(fp)
            raw_items.extend(its)
            src_raw_counts["ROUTE3_1340"] += len(its)

    print(f"Raw harvested counts: {dict(src_raw_counts)} (total={len(raw_items)})", flush=True)

    # Deduplicate modulo exact 2r planar disk isomorphism + coherence check
    seen_sigs: set = set()
    uniq_cfgs = []
    src_unique_counts = Counter()
    incoherent = 0
    for tag, r, m, degs, rot in raw_items:
        if not check_rotation_coherence(r, m, degs, rot):
            incoherent += 1
            continue
        sig = canonical_planar_cfg_sig(r, m, rot)
        if sig in seen_sigs:
            continue
        seen_sigs.add(sig)
        src_bucket = tag.split(":")[0]
        src_unique_counts[src_bucket] += 1
        uniq_cfgs.append((len(uniq_cfgs), tag, r, m, degs, rot))

    print(
        f"Deduplicated coherent r<=14 candidates: {len(uniq_cfgs)} "
        f"(dropped incoherent={incoherent}, new-by-source={dict(src_unique_counts)}) "
        f"[{time.perf_counter()-t0:.2f}s]",
        flush=True,
    )

    # Exact 3-cone dred_exact verification across 4 worker threads (nice -n 5)
    t_ver = time.perf_counter()
    jobs = [(cid, r, m, rot_to_edge_list(r, m, rot)) for cid, _, r, m, _, rot in uniq_cfgs]
    n_workers = 4
    chunk_size = 64
    batches = [jobs[i : i + chunk_size] for i in range(0, len(jobs), chunk_size)]
    ver_map: dict[int, tuple[bool, int, int]] = {}
    done_cnt = 0
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        for res_b in ex.map(run_dred_batch, batches):
            for cid, is_d, s0, rds in res_b:
                ver_map[cid] = (is_d, s0, rds)
            done_cnt += len(res_b)
            if done_cnt % 2048 < chunk_size or done_cnt == len(jobs):
                print(f"  [dred_exact] verified {done_cnt}/{len(jobs)} ({time.perf_counter()-t_ver:.1f}s)", flush=True)

    verified = []
    false_pos = []
    by_r = Counter()
    by_max_deg = Counter()
    by_src = Counter()
    for cid, tag, r, m, degs, rot in uniq_cfgs:
        is_d, s0, rds = ver_map[cid]
        if not is_d:
            false_pos.append((tag, r, m, degs))
            continue
        new_id = len(verified)
        by_r[r] += 1
        by_max_deg[max(degs)] += 1
        by_src[tag.split(":")[0]] += 1
        verified.append({
            "id": new_id,
            "tag": tag,
            "r": r,
            "m": m,
            "degs": degs,
            "rot": [[(1 if is_r else 0, v) for is_r, v in row] for row in rot],
            "S0": s0,
            "rounds": rds,
        })

    print(f"\n=== EXACT 3-CONE `dred_exact` VERIFICATION COMPLETE ({time.perf_counter()-t_ver:.2f}s) ===")
    print(f"  Verified Pure-D (r <= 14): {len(verified)} / {len(uniq_cfgs)} (false_positives_rejected={len(false_pos)})")
    if false_pos:
        print(f"  Rejected samples: {false_pos[:10]}")
    print(f"  Unique by first source: {dict(by_src)}")
    print(f"  By ring size r: {sorted(by_r.items())}")
    print(f"  By max_deg: {sorted(by_max_deg.items())}")

    out_path = HERE / "unified_pured_r14_bank.json"
    out_path.write_text(json.dumps({
        "meta": {
            "total_verified_pured_r14": len(verified),
            "false_positives_rejected": len(false_pos),
            "raw_counts": dict(src_raw_counts),
            "unique_by_source": dict(by_src),
            "by_r": {str(k): v for k, v in sorted(by_r.items())},
            "by_max_deg": {str(k): v for k, v in sorted(by_max_deg.items())},
        },
        "configs": verified,
    }), encoding="utf-8")
    print(f"Saved {out_path} ({out_path.stat().st_size / 1e6:.2f} MB) in total {time.perf_counter()-t0:.2f}s.")


if __name__ == "__main__":
    main()
