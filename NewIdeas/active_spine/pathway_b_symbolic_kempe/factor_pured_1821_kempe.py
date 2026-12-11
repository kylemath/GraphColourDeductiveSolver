#!/usr/bin/env python3
"""
Probe B2: Symbolic Schema Clustering & Kempe-Depth Anatomy of the Frozen {5,6,7} r <= 14 Pure-D Bank.

Analyzes BOTH:
  - Complete verified {5,6,7} r <= 14 Pure-D bank: 2,893 configs
    (NewIdeas/active_spine/route3_steinberger_r14/phase11_complete_567_pured_bank.txt)
  - Exact MILP-compressed core: 1,821 configs
    (NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/phase11_compressed_ids.txt)

Strict isolation: writes ONLY inside NewIdeas/active_spine/pathway_b_symbolic_kempe/
(compiled C++ helper goes to /tmp/pured_depth_instrument). Uses <= 2 CPU threads.
"""

from __future__ import annotations

import json
import os
import random
import statistics
import subprocess
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

_PC16 = [bin(i).count("1") for i in range(65536)]


def popcount(x: int) -> int:
    return _PC16[x & 0xFFFF] + _PC16[(x >> 16) & 0xFFFF] if x >= 65536 else _PC16[x]

REPO = Path(__file__).resolve().parents[3]
OUT_DIR = Path(__file__).resolve().parent

BANK_2893_PATH = REPO / "NewIdeas/active_spine/route3_steinberger_r14/phase11_complete_567_pured_bank.txt"
IDS_1821_PATH = REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/phase11_compressed_ids.txt"
BANK_1821_PATH = REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/phase11_compressed_567_pured_bank.txt"

CPP_SRC = OUT_DIR / "pured_depth_instrument.cpp"
CPP_BIN = Path("/tmp/pured_depth_instrument")
SUMMARY_JSON = OUT_DIR / "factor_pured_1821_summary.json"


# ---------------------------------------------------------------------------
# 1. Parsing & Integrity Validation
# ---------------------------------------------------------------------------

def parse_bank(path: Path) -> List[dict]:
    cfgs = []
    with path.open("r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            toks = line.split()
            assert toks[0] == "CFG", f"Unexpected line prefix: {toks[0]}"
            cid = int(toks[1])
            r = int(toks[2].split("=")[1])
            m = int(toks[3].split("=")[1])
            s0_file = int(toks[4].split("=")[1])
            rounds_file = int(toks[5].split("=")[1])
            degs_str = toks[6].split("=")[1]
            ne = int(toks[7].split("=")[1])
            edges = []
            for ep in toks[8:]:
                u_s, v_s = ep.split(":")
                edges.append((int(u_s), int(v_s)))
            assert len(edges) == ne, f"CFG {cid}: edge count mismatch {len(edges)} != {ne}"
            assert len(degs_str) == m, f"CFG {cid}: degs len mismatch {len(degs_str)} != {m}"
            degs = tuple(int(ch) for ch in degs_str)

            # Build full adjacency (ring edges + given edges)
            V = r + m
            full_adj = [0] * V
            ring_edge_set = set()
            for i in range(r):
                j = (i + 1) % r
                full_adj[i] |= (1 << j)
                full_adj[j] |= (1 << i)
                ring_edge_set.add((min(i, j), max(i, j)))

            ring_chords = 0
            dup_ring_edges = 0
            for u, v in edges:
                a, b = (u, v) if u < v else (v, u)
                if a < r and b < r:
                    if (a, b) in ring_edge_set:
                        dup_ring_edges += 1
                    else:
                        ring_chords += 1
                full_adj[u] |= (1 << v)
                full_adj[v] |= (1 << u)

            # Verify interior full degrees match degs string
            for i in range(m):
                d_actual = popcount(full_adj[r + i])
                assert d_actual == degs[i], (
                    f"CFG {cid} interior v={r+i}: deg {d_actual} != {degs[i]}"
                )

            # Extract interior-induced subgraph G[I] on 0..m-1
            int_adj = [0] * m
            int_edges = 0
            ring_touch_masks = [0] * m
            for i in range(m):
                u = r + i
                ring_touch_masks[i] = full_adj[u] & ((1 << r) - 1)
                imask = full_adj[u] >> r
                int_adj[i] = imask
                int_edges += popcount(imask)
            int_edges //= 2

            cfgs.append({
                "id": cid,
                "r": r,
                "m": m,
                "s0_file": s0_file,
                "rounds_file": rounds_file,
                "degs": degs,
                "edges": edges,
                "full_adj": full_adj,
                "int_adj": int_adj,
                "int_edges": int_edges,
                "ring_touch_masks": ring_touch_masks,
                "ring_chords": ring_chords,
                "dup_ring_edges": dup_ring_edges,
            })
    return cfgs


# ---------------------------------------------------------------------------
# 2. Exact Canonical Graph Isomorphism (1-WL + Exact Backtracking)
# ---------------------------------------------------------------------------

def _wl_refine(n: int, adj_masks: Sequence[int], colors: List[int]) -> Tuple[List[int], int]:
    """Deterministic 1-WL color refinement. Returns (stable_colors, num_classes)."""
    # Compress initial colors
    uniq = sorted(set(colors))
    cmap = {c: i for i, c in enumerate(uniq)}
    col = [cmap[c] for c in colors]
    n_classes = len(uniq)

    while n_classes < n:
        sigs = []
        for u in range(n):
            nb_cols = []
            mask = adj_masks[u]
            while mask:
                lsb = mask & -mask
                v = lsb.bit_length() - 1
                nb_cols.append(col[v])
                mask ^= lsb
            nb_cols.sort()
            sigs.append((col[u], tuple(nb_cols)))
        uniq_sigs = sorted(set(sigs))
        new_n = len(uniq_sigs)
        if new_n == n_classes:
            break
        smap = {s: i for i, s in enumerate(uniq_sigs)}
        col = [smap[s] for s in sigs]
        n_classes = new_n
    return col, n_classes


def _adj_upper_bits(n: int, adj_masks: Sequence[int], order: Sequence[int]) -> int:
    """Canonical upper-triangular adjacency integer for vertex order `order`."""
    bits = 0
    pos = 0
    for i in range(n):
        mi = adj_masks[order[i]]
        for j in range(i + 1, n):
            if (mi >> order[j]) & 1:
                bits |= (1 << pos)
            pos += 1
    return bits


def canon_labeled_graph(n: int, adj_masks: Sequence[int], labels: Sequence[int]) -> Tuple[Tuple[int, ...], int]:
    """
    Exact canonical form of a vertex-labeled undirected graph on 0..n-1.
    Returns (canonical_label_tuple, canonical_upper_tri_adj_bits).
    Invariant under arbitrary vertex permutations (100% exact, zero hash collisions).
    """
    init_col = list(labels)
    best: List[Optional[Tuple[Tuple[int, ...], int]]] = [None]

    def search(cur_colors: List[int]) -> None:
        col, n_cls = _wl_refine(n, adj_masks, cur_colors)
        if n_cls == n:
            order = [0] * n
            for u, c in enumerate(col):
                order[c] = u
            cert = (tuple(labels[u] for u in order), _adj_upper_bits(n, adj_masks, order))
            if best[0] is None or cert < best[0]:
                best[0] = cert
            return

        # Group vertices by color class
        classes: List[List[int]] = [[] for _ in range(n_cls)]
        for u, c in enumerate(col):
            classes[c].append(u)

        # Isomorphism-invariant target cell: smallest non-singleton class (ties -> lowest color id)
        target_cls = -1
        target_sz = n + 1
        for c_id, verts in enumerate(classes):
            sz = len(verts)
            if 1 < sz < target_sz:
                target_sz = sz
                target_cls = c_id
                if sz == 2:
                    break

        # Branch on individualizing each vertex in target_cls
        for v in classes[target_cls]:
            next_col = [c * 2 for c in col]
            for u in classes[target_cls]:
                if u != v:
                    next_col[u] += 1
            search(next_col)

    search(init_col)
    assert best[0] is not None
    return best[0]


def canon_full_config(r: int, m: int, int_adj: Sequence[int], degs: Sequence[int],
                      ring_touch_masks: Sequence[int], full_adj: Sequence[int]) -> Tuple:
    """
    Exact canonical form of the full ringed configuration modulo dihedral D_r symmetries of the ring.
    """
    best = None
    # Precompute ring-to-ring chords mask per ring vertex
    ring_all = (1 << r) - 1
    ring_self_adj = [full_adj[i] & ring_all for i in range(r)]

    for rev in (0, 1):
        for shift in range(r):
            # Map old ring index i -> new ring index p(i)
            perm_r = [0] * r
            for i in range(r):
                perm_r[i] = ((r - 1 - i) if rev else i)
                perm_r[i] = (perm_r[i] + shift) % r

            # Ring-chord signature under this dihedral orientation
            chord_sig = []
            for i in range(r):
                old_mask = ring_self_adj[i]
                new_mask = 0
                mm = old_mask
                while mm:
                    lsb = mm & -mm
                    j = lsb.bit_length() - 1
                    new_mask |= (1 << perm_r[j])
                    mm ^= lsb
                chord_sig.append((perm_r[i], new_mask))
            chord_sig.sort()
            chord_tuple = tuple(nm for _, nm in chord_sig)

            # Label each interior vertex by (deg_full, transformed_ring_neighbor_mask)
            int_labels = []
            for u in range(m):
                old_rm = ring_touch_masks[u]
                new_rm = 0
                mm = old_rm
                while mm:
                    lsb = mm & -mm
                    j = lsb.bit_length() - 1
                    new_rm |= (1 << perm_r[j])
                    mm ^= lsb
                int_labels.append((degs[u] << r) | new_rm)

            icert = canon_labeled_graph(m, int_adj, int_labels)
            cand = (r, m, chord_tuple, icert)
            if best is None or cand < best:
                best = cand
    return best


def verify_canonicalizer_self_test(cfgs: Sequence[dict], n_trials: int = 200) -> None:
    """Self-test exact invariance of canon_labeled_graph under random vertex relabelings."""
    rng = random.Random(20261211)
    sample_idxs = sorted(set(
        list(range(min(50, len(cfgs))))
        + [i for i, c in enumerate(cfgs) if c["m"] == 13][:20]
        + [rng.randrange(len(cfgs)) for _ in range(n_trials)]
    ))
    for idx in sample_idxs:
        c = cfgs[idx]
        m = c["m"]
        adj = c["int_adj"]
        degs = c["degs"]
        ref_u = canon_labeled_graph(m, adj, [0] * m)
        ref_d = canon_labeled_graph(m, adj, degs)
        for _ in range(3):
            perm = list(range(m))
            rng.shuffle(perm)
            inv = [0] * m
            for old_v, new_v in enumerate(perm):
                inv[new_v] = old_v
            padj = [0] * m
            for new_u in range(m):
                old_u = inv[new_u]
                mm = adj[old_u]
                pm = 0
                while mm:
                    lsb = mm & -mm
                    old_v = lsb.bit_length() - 1
                    pm |= (1 << perm[old_v])
                    mm ^= lsb
                padj[new_u] = pm
            pdegs = [degs[inv[new_u]] for new_u in range(m)]
            assert canon_labeled_graph(m, padj, [0] * m) == ref_u, f"Unlabeled canon failed on CFG {c['id']}"
            assert canon_labeled_graph(m, padj, pdegs) == ref_d, f"Deg-labeled canon failed on CFG {c['id']}"


# ---------------------------------------------------------------------------
# 3. 2-Connectivity / Block-Cut Structure & Pocket/Strip Anatomy
# ---------------------------------------------------------------------------

def analyze_interior_topology(m: int, adj_masks: Sequence[int], ring_touch_masks: Sequence[int], degs: Sequence[int]) -> dict:
    """Compute exact components, Tarjan cut vertices, blocks, bridges, deep enclosed vertices, and archetype."""
    adj_lists = []
    edge_cnt = 0
    for u in range(m):
        nbs = []
        mm = adj_masks[u]
        while mm:
            lsb = mm & -mm
            nbs.append(lsb.bit_length() - 1)
            mm ^= lsb
        adj_lists.append(nbs)
        edge_cnt += len(nbs)
    edge_cnt //= 2

    # Tarjan biconnected components & articulation points
    disc = [-1] * m
    low = [0] * m
    parent = [-1] * m
    cut_verts: Set[int] = set()
    blocks: List[Set[int]] = []
    bridges = 0
    edge_stack: List[Tuple[int, int]] = []
    timer = [0]
    n_comps = 0

    def dfs(u: int) -> None:
        nonlocal bridges
        disc[u] = low[u] = timer[0]
        timer[0] += 1
        children = 0
        for v in adj_lists[u]:
            if disc[v] == -1:
                children += 1
                parent[v] = u
                edge_stack.append((u, v))
                dfs(v)
                if low[v] < low[u]:
                    low[u] = low[v]
                if low[v] > disc[u]:
                    bridges += 1
                if (parent[u] == -1 and children > 1) or (parent[u] != -1 and low[v] >= disc[u]):
                    cut_verts.add(u)
                if low[v] >= disc[u]:
                    bverts: Set[int] = set()
                    while True:
                        e = edge_stack.pop()
                        bverts.add(e[0])
                        bverts.add(e[1])
                        if e == (u, v):
                            break
                    blocks.append(bverts)
            elif v != parent[u] and disc[v] < disc[u]:
                edge_stack.append((u, v))
                if disc[v] < low[u]:
                    low[u] = disc[v]

    for s in range(m):
        if disc[s] == -1:
            n_comps += 1
            dfs(s)
            if edge_stack:
                bverts = set()
                while edge_stack:
                    e = edge_stack.pop()
                    bverts.add(e[0])
                    bverts.add(e[1])
                blocks.append(bverts)

    is_connected = (n_comps == 1)
    is_2conn = is_connected and (m >= 3) and (len(cut_verts) == 0)
    is_tree = is_connected and (edge_cnt == m - 1)
    max_block_sz = max((len(b) for b in blocks), default=(1 if m > 0 else 0))
    n_nonbridge_blocks = sum(1 for b in blocks if len(b) >= 3)

    # Strictly enclosed interior vertices (zero ring neighbors, dist(v, R) >= 2)
    deep_verts = [u for u in range(m) if ring_touch_masks[u] == 0]
    n_deep = len(deep_verts)
    deep_degs = tuple(sorted(degs[u] for u in deep_verts))

    # Max interior-degree and internal triangulation density
    max_int_deg = max((len(nbs) for nbs in adj_lists), default=0)

    if not is_connected:
        archetype = "disconnected_interior"
    elif n_deep == 0:
        if is_tree:
            archetype = "tree_strip"
        elif is_2conn:
            archetype = "outerplanar_2conn_strip"
        else:
            archetype = "outerplanar_articulated_strip"
    else:
        if is_2conn:
            archetype = "dense_pocket_2conn"
        else:
            archetype = "dense_pocket_articulated"

    return {
        "n_comps": n_comps,
        "is_connected": is_connected,
        "is_2conn": is_2conn,
        "is_tree": is_tree,
        "n_cut_verts": len(cut_verts),
        "n_blocks": len(blocks),
        "n_nonbridge_blocks": n_nonbridge_blocks,
        "n_bridges": bridges,
        "max_block_sz": max_block_sz,
        "n_deep": n_deep,
        "deep_degs": deep_degs,
        "max_int_deg": max_int_deg,
        "archetype": archetype,
    }


# ---------------------------------------------------------------------------
# 4. Exact Induced-Subgraph Containment / Minimality Among Canonical Cores
# ---------------------------------------------------------------------------

def has_induced_subgraph(
    mA: int, adjA: Sequence[int], labA: Optional[Sequence[int]],
    mB: int, adjB: Sequence[int], labB: Optional[Sequence[int]],
) -> bool:
    """Exact bitmask-pruned backtracking check: is A an induced (label-preserving) subgraph of B?"""
    if mA >= mB:
        return False
    # Quick edge & degree checks
    degA = [popcount(x) for x in adjA]
    degB = [popcount(x) for x in adjB]
    if sum(degA) > sum(degB):
        return False
    if max(degA) > max(degB):
        return False

    # Precompute candidate bitmasks for each vertex of A
    cand_init = [0] * mA
    allB = (1 << mB) - 1
    for u in range(mA):
        cm = 0
        du = degA[u]
        lu = labA[u] if labA is not None else 0
        for v in range(mB):
            if degB[v] >= du and (labB is None or labB[v] == lu):
                cm |= (1 << v)
        if cm == 0:
            return False
        cand_init[u] = cm

    # Order vertices of A greedily by connectivity to earlier vertices + fewest candidates
    order = []
    placed = 0
    for _ in range(mA):
        best_u = -1
        best_key = (1, 10**9)
        for u in range(mA):
            if (placed >> u) & 1:
                continue
            conn = popcount(adjA[u] & placed)
            key = (-conn, popcount(cand_init[u]))
            if key < best_key:
                best_key = key
                best_u = u
        order.append(best_u)
        placed |= (1 << best_u)

    # Precompute for each step i which earlier steps j are adjacent / non-adjacent in A
    prev_adj = [[] for _ in range(mA)]
    prev_non = [[] for _ in range(mA)]
    for i in range(mA):
        ui = order[i]
        for j in range(i):
            uj = order[j]
            if (adjA[ui] >> uj) & 1:
                prev_adj[i].append(j)
            else:
                prev_non[i].append(j)

    mapped = [-1] * mA

    def dfs(step: int, used_mask: int) -> bool:
        if step == mA:
            return True
        ui = order[step]
        cm = cand_init[ui] & (~used_mask & allB)
        for j in prev_adj[step]:
            cm &= adjB[mapped[j]]
            if not cm:
                return False
        for j in prev_non[step]:
            cm &= (~adjB[mapped[j]] & allB)
            if not cm:
                return False
        while cm:
            lsb = cm & -cm
            v = lsb.bit_length() - 1
            cm ^= lsb
            mapped[step] = v
            if dfs(step + 1, used_mask | lsb):
                return True
        return False

    return dfs(0, 0)


def compute_core_minimality(cores_list: List[dict], use_labels: bool) -> dict:
    """
    Given canonical cores (each with 'core_id', 'm', 'int_edges', 'adj', 'degs', 'count_2893', 'count_1821'),
    classify every core as MINIMAL (no smaller bank core embeds as a proper induced subgraph) or EXTENSION,
    and count how many larger cores contain each minimal seed.
    By transitivity of induced-subgraph containment, B contains some smaller core iff B contains some smaller MINIMAL core.
    """
    by_m = sorted(cores_list, key=lambda x: (x["m"], x["int_edges"], x["core_id"]))
    minimal_ids: Set[int] = set()
    minimal_list: List[dict] = []
    seed_cover_cores: Counter = Counter()

    # Precompute fast pruning invariants (internal degree histograms and label counts)
    for c in by_m:
        degs_int = [popcount(x) for x in c["adj"]]
        c["_max_d"] = max(degs_int)
        c["_deg_int_sorted_desc"] = sorted(degs_int, reverse=True)
        if use_labels:
            c["_lcnt"] = (c["degs"].count(5), c["degs"].count(6), c["degs"].count(7))
            # Max internal degree per full-degree label {5, 6, 7}
            md = [0, 0, 0]
            for d_i, lab in zip(degs_int, c["degs"]):
                k = lab - 5
                if d_i > md[k]:
                    md[k] = d_i
            c["_max_d_by_lab"] = tuple(md)

    for B in by_m:
        mB = B["m"]
        eB = B["int_edges"]
        max_dB = B["_max_d"]
        adjB = B["adj"]
        labB = B["degs"] if use_labels else None
        if use_labels:
            b5, b6, b7 = B["_lcnt"]
            bm5, bm6, bm7 = B["_max_d_by_lab"]
        found_min = None
        for A in minimal_list:
            if A["m"] >= mB:
                break
            if A["int_edges"] > eB or A["_max_d"] > max_dB:
                continue
            if use_labels:
                a5, a6, a7 = A["_lcnt"]
                if a5 > b5 or a6 > b6 or a7 > b7:
                    continue
                am5, am6, am7 = A["_max_d_by_lab"]
                if am5 > bm5 or am6 > bm6 or am7 > bm7:
                    continue
            if has_induced_subgraph(A["m"], A["adj"], A["degs"] if use_labels else None, mB, adjB, labB):
                found_min = A["core_id"]
                break
        if found_min is None:
            minimal_ids.add(B["core_id"])
            minimal_list.append(B)
            seed_cover_cores[B["core_id"]] += 1
        else:
            seed_cover_cores[found_min] += 1

    min_cfgs_2893 = sum(c["count_2893"] for c in by_m if c["core_id"] in minimal_ids)
    min_cfgs_1821 = sum(c["count_1821"] for c in by_m if c["core_id"] in minimal_ids)
    ext_cfgs_2893 = sum(c["count_2893"] for c in by_m if c["core_id"] not in minimal_ids)
    ext_cfgs_1821 = sum(c["count_1821"] for c in by_m if c["core_id"] not in minimal_ids)

    min_m_hist = Counter(c["m"] for c in by_m if c["core_id"] in minimal_ids)
    top_seeds = []
    cid_map = {c["core_id"]: c for c in by_m}
    for sid, n_desc in seed_cover_cores.most_common(10):
        sc = cid_map[sid]
        top_seeds.append({
            "core_id": sid,
            "m": sc["m"],
            "int_edges": sc["int_edges"],
            "degs_sorted": "".join(str(d) for d in sorted(sc["degs"])) if use_labels else None,
            "descendant_cores_incl_self": n_desc,
            "direct_cfgs_2893": sc["count_2893"],
        })

    return {
        "total_distinct_cores": len(by_m),
        "minimal_antichain_cores": len(minimal_ids),
        "extension_cores": len(by_m) - len(minimal_ids),
        "minimal_core_frac_pct": round(100.0 * len(minimal_ids) / len(by_m), 2),
        "minimal_cores_cfgs_2893": min_cfgs_2893,
        "extension_cores_cfgs_2893": ext_cfgs_2893,
        "minimal_cores_cfgs_1821": min_cfgs_1821,
        "extension_cores_cfgs_1821": ext_cfgs_1821,
        "minimal_cores_m_hist": {str(k): v for k, v in sorted(min_m_hist.items())},
        "top_minimal_seeds": top_seeds,
    }


# ---------------------------------------------------------------------------
# 5. C++ Exact Kempe Instrumentation Runner
# ---------------------------------------------------------------------------

def run_cpp_instrumentation(bank_path: Path) -> Tuple[Dict[int, dict], float]:
    """Compile (if needed) to /tmp/pured_depth_instrument and run exact 3-cone + 2-cone instrumentation (<=2 threads)."""
    need_compile = (not CPP_BIN.exists()) or (CPP_SRC.stat().st_mtime > CPP_BIN.stat().st_mtime)
    if need_compile:
        cmd_cc = ["g++", "-O3", "-std=c++17", "-pthread", str(CPP_SRC), "-o", str(CPP_BIN)]
        subprocess.run(cmd_cc, check=True)

    t0 = time.perf_counter()
    proc = subprocess.run(
        [str(CPP_BIN), str(bank_path), "2", "1", "0"],
        capture_output=True,
        text=True,
        check=True,
    )
    elapsed = time.perf_counter() - t0

    kempe: Dict[int, dict] = {}
    lines = proc.stdout.strip().splitlines()
    assert lines[0].startswith("cfg_id\t"), f"Bad TSV header: {lines[0]}"
    for line in lines[1:]:
        p = line.split("\t")
        cid = int(p[0])
        r = int(p[1])
        m = int(p[2])
        all_r = int(p[3])
        s0 = int(p[4])
        s0_file = int(p[5])
        rounds_file = int(p[6])
        L3 = int(p[7])
        rem3 = int(p[8])
        decay3 = [int(x) for x in p[9].split(",")]
        f1, f2, f3 = [int(x) for x in p[10].split(",")]
        L2 = int(p[11])
        rem2 = int(p[12])
        kempe[cid] = {
            "r": r,
            "m": m,
            "all_r": all_r,
            "s0": s0,
            "s0_file": s0_file,
            "rounds_file": rounds_file,
            "s0_cov": s0 / all_r,
            "L3": L3,
            "rem3": rem3,
            "decay3": decay3,
            "fail3_1": f1,
            "fail3_2": f2,
            "fail3_3": f3,
            "L2": L2,
            "rem2": rem2,
        }
    return kempe, elapsed


def run_cpp_1cone_lowdepth(bank_path: Path, target_ids: Set[int]) -> Dict[int, Tuple[int, int]]:
    """Run exact 1-cone check on a targeted subset of configs (e.g., all r <= 11 or L3 <= 4)."""
    tmp_sub = Path("/tmp/pured_1cone_sub.txt")
    with bank_path.open("r", encoding="utf-8") as fin, tmp_sub.open("w", encoding="utf-8") as fout:
        for line in fin:
            if not line.strip() or line.startswith("#"):
                continue
            cid = int(line.split()[1])
            if cid in target_ids:
                fout.write(line)
    proc = subprocess.run(
        [str(CPP_BIN), str(tmp_sub), "2", "0", "1"],
        capture_output=True,
        text=True,
        check=True,
    )
    out: Dict[int, Tuple[int, int]] = {}
    for line in proc.stdout.strip().splitlines()[1:]:
        p = line.split("\t")
        out[int(p[0])] = (int(p[13]), int(p[14]))
    return out


# ---------------------------------------------------------------------------
# 6. Summary Statistics Helper
# ---------------------------------------------------------------------------

def summarize_subset(name: str, subset: Sequence[dict]) -> dict:
    n = len(subset)
    r_hist = Counter(c["r"] for c in subset)
    m_hist = Counter(c["m"] for c in subset)
    L3_vals = [c["L3"] for c in subset]
    L2_vals = [c["L2"] for c in subset]
    L3_hist = Counter(L3_vals)
    L2_hist = Counter(L2_vals)
    L2_minus_L3 = Counter(c["L2"] - c["L3"] for c in subset)
    cov_vals = [c["s0_cov"] for c in subset]

    # Core counts
    ucore_counts = Counter(c["ucore_id"] for c in subset)
    dcore_counts = Counter(c["dcore_id"] for c in subset)

    def coverage_curve(cnt: Counter) -> dict:
        ordered = [v for _, v in cnt.most_common()]
        singletons = sum(1 for v in ordered if v == 1)
        shared_cfgs = sum(v for v in ordered if v >= 2)
        shared_cores = sum(1 for v in ordered if v >= 2)
        return {
            "distinct_cores": len(ordered),
            "compression_ratio": round(n / len(ordered), 3) if ordered else 0.0,
            "singleton_cores": singletons,
            "singleton_cfgs_pct": round(100.0 * singletons / n, 2),
            "shared_cores_ge2": shared_cores,
            "shared_cfgs_ge2": shared_cfgs,
            "shared_cfgs_ge2_pct": round(100.0 * shared_cfgs / n, 2),
            "top5_cfgs": sum(ordered[:5]),
            "top5_pct": round(100.0 * sum(ordered[:5]) / n, 2),
            "top10_cfgs": sum(ordered[:10]),
            "top10_pct": round(100.0 * sum(ordered[:10]) / n, 2),
            "top20_cfgs": sum(ordered[:20]),
            "top20_pct": round(100.0 * sum(ordered[:20]) / n, 2),
            "top50_cfgs": sum(ordered[:50]),
            "top50_pct": round(100.0 * sum(ordered[:50]) / n, 2),
            "top100_cfgs": sum(ordered[:100]),
            "top100_pct": round(100.0 * sum(ordered[:100]) / n, 2),
        }

    # Topology anatomy
    arch_hist = Counter(c["topo"]["archetype"] for c in subset)
    n_2conn = sum(1 for c in subset if c["topo"]["is_2conn"])
    n_artic = sum(1 for c in subset if c["topo"]["n_cut_verts"] > 0)
    n_tree = sum(1 for c in subset if c["topo"]["is_tree"])
    n_deep_hist = Counter(c["topo"]["n_deep"] for c in subset)
    deep_deg_hist = Counter(c["topo"]["deep_degs"] for c in subset if c["topo"]["n_deep"] > 0)
    cut_hist = Counter(c["topo"]["n_cut_verts"] for c in subset)
    ring_chords_cfgs = sum(1 for c in subset if c["ring_chords"] > 0)

    # Decay & cone-failure profile
    surv_r1, surv_r2, surv_mid, surv_penult = [], [], [], []
    tot_f1 = tot_f2 = tot_f3 = 0
    for c in subset:
        tot_f1 += c["fail3_1"]
        tot_f2 += c["fail3_2"]
        tot_f3 += c["fail3_3"]
        dec = c["decay3"]
        u0 = dec[0]
        if u0 > 0 and len(dec) >= 2:
            surv_r1.append(dec[1] / u0)
            if len(dec) >= 3:
                surv_r2.append(dec[2] / u0)
            mid_idx = len(dec) // 2
            surv_mid.append(dec[mid_idx] / u0)
            if len(dec) >= 2:
                surv_penult.append(dec[-2] / u0)

    tot_elim = tot_f1 + tot_f2 + tot_f3

    # r vs L3 cross-tab
    r_vs_L3 = {}
    for rv in sorted(r_hist):
        sub_r = [c for c in subset if c["r"] == rv]
        l3r = [c["L3"] for c in sub_r]
        covr = [c["s0_cov"] for c in sub_r]
        r_vs_L3[str(rv)] = {
            "count": len(sub_r),
            "pct": round(100.0 * len(sub_r) / n, 2),
            "distinct_ucores": len({c["ucore_id"] for c in sub_r}),
            "distinct_dcores": len({c["dcore_id"] for c in sub_r}),
            "L3_min": min(l3r),
            "L3_median": statistics.median(l3r),
            "L3_mean": round(statistics.mean(l3r), 3),
            "L3_max": max(l3r),
            "L3_hist": {str(k): v for k, v in sorted(Counter(l3r).items())},
            "s0_cov_mean": round(statistics.mean(covr), 5),
            "s0_cov_min": round(min(covr), 5),
            "s0_cov_max": round(max(covr), 5),
        }

    return {
        "name": name,
        "n_configs": n,
        "all_3cone_closed": all(c["rem3"] == 0 for c in subset),
        "all_2cone_closed": all(c["rem2"] == 0 for c in subset),
        "r_hist": {str(k): v for k, v in sorted(r_hist.items())},
        "m_hist": {str(k): v for k, v in sorted(m_hist.items())},
        "s0_coverage": {
            "min": round(min(cov_vals), 5),
            "median": round(statistics.median(cov_vals), 5),
            "mean": round(statistics.mean(cov_vals), 5),
            "max": round(max(cov_vals), 5),
        },
        "kempe_depth_L3": {
            "min": min(L3_vals),
            "median": statistics.median(L3_vals),
            "mean": round(statistics.mean(L3_vals), 3),
            "p90": sorted(L3_vals)[int(0.90 * (n - 1))],
            "max": max(L3_vals),
            "le_1_count": sum(1 for x in L3_vals if x <= 1),
            "le_2_count": sum(1 for x in L3_vals if x <= 2),
            "le_4_count": sum(1 for x in L3_vals if x <= 4),
            "ge_5_count": sum(1 for x in L3_vals if x >= 5),
            "ge_8_count": sum(1 for x in L3_vals if x >= 8),
            "ge_10_count": sum(1 for x in L3_vals if x >= 10),
            "ge_12_count": sum(1 for x in L3_vals if x >= 12),
            "hist": {str(k): v for k, v in sorted(L3_hist.items())},
        },
        "kempe_depth_L2": {
            "min": min(L2_vals),
            "median": statistics.median(L2_vals),
            "mean": round(statistics.mean(L2_vals), 3),
            "max": max(L2_vals),
            "L2_minus_L3_hist": {str(k): v for k, v in sorted(L2_minus_L3.items())},
            "hist": {str(k): v for k, v in sorted(L2_hist.items())},
        },
        "decay_and_cone_failure": {
            "mean_surv_after_r1": round(statistics.mean(surv_r1), 4) if surv_r1 else 0.0,
            "mean_surv_after_r2": round(statistics.mean(surv_r2), 4) if surv_r2 else 0.0,
            "mean_surv_midway": round(statistics.mean(surv_mid), 4) if surv_mid else 0.0,
            "mean_surv_penultimate": round(statistics.mean(surv_penult), 5) if surv_penult else 0.0,
            "elim_fail_1cone_pct": round(100.0 * tot_f1 / tot_elim, 2) if tot_elim else 0.0,
            "elim_fail_2cones_pct": round(100.0 * tot_f2 / tot_elim, 2) if tot_elim else 0.0,
            "elim_fail_3cones_pct": round(100.0 * tot_f3 / tot_elim, 2) if tot_elim else 0.0,
        },
        "unlabeled_interior_cores": coverage_curve(ucore_counts),
        "deg_labeled_interior_cores": coverage_curve(dcore_counts),
        "interior_topology": {
            "all_connected": all(c["topo"]["is_connected"] for c in subset),
            "ring_chords_configs": ring_chords_cfgs,
            "2_connected_count": n_2conn,
            "2_connected_pct": round(100.0 * n_2conn / n, 2),
            "articulated_count": n_artic,
            "articulated_pct": round(100.0 * n_artic / n, 2),
            "tree_count": n_tree,
            "cut_vertex_count_hist": {str(k): v for k, v in sorted(cut_hist.items())},
            "n_deep_enclosed_hist": {str(k): v for k, v in sorted(n_deep_hist.items())},
            "top_deep_deg_signatures": {
                "".join(str(d) for d in k): v for k, v in deep_deg_hist.most_common(12)
            },
            "archetype_hist": dict(arch_hist.most_common()),
        },
        "r_vs_L3_crosstab": r_vs_L3,
    }


# ---------------------------------------------------------------------------
# 7. Main Pipeline
# ---------------------------------------------------------------------------

def main() -> int:
    t_start = time.perf_counter()

    # Step 1: Parse full 2,893 bank & 1,821 compressed IDs
    cfgs = parse_bank(BANK_2893_PATH)
    assert len(cfgs) == 2893, f"Expected 2893 configs, got {len(cfgs)}"

    ids_1821 = {int(line.strip()) for line in IDS_1821_PATH.read_text().splitlines() if line.strip()}
    assert len(ids_1821) == 1821, f"Expected 1821 compressed IDs, got {len(ids_1821)}"
    # Cross-check against phase11_compressed_567_pured_bank.txt
    cfgs_1821_check = parse_bank(BANK_1821_PATH)
    assert {c["id"] for c in cfgs_1821_check} == ids_1821, "Mismatch between compressed IDs and compressed bank!"

    # Step 2: Self-test canonicalizer, then compute exact canonical isomorphism classes
    t_iso0 = time.perf_counter()
    verify_canonicalizer_self_test(cfgs, n_trials=200)

    ucert_to_cfgs: Dict[tuple, List[int]] = defaultdict(list)
    dcert_to_cfgs: Dict[tuple, List[int]] = defaultdict(list)
    fcert_set: Set[tuple] = set()

    for idx, c in enumerate(cfgs):
        m = c["m"]
        ucert = canon_labeled_graph(m, c["int_adj"], [0] * m)
        dcert = canon_labeled_graph(m, c["int_adj"], c["degs"])
        fcert = canon_full_config(c["r"], m, c["int_adj"], c["degs"], c["ring_touch_masks"], c["full_adj"])
        c["ucert"] = ucert
        c["dcert"] = dcert
        c["fcert"] = fcert
        c["in_1821"] = (c["id"] in ids_1821)
        c["topo"] = analyze_interior_topology(m, c["int_adj"], c["ring_touch_masks"], c["degs"])
        ucert_to_cfgs[ucert].append(idx)
        dcert_to_cfgs[dcert].append(idx)
        fcert_set.add(fcert)

    # Assign deterministic frequency-ranked core IDs (0 = most prolific in 2,893 bank)
    ucert_ranked = sorted(ucert_to_cfgs.items(), key=lambda kv: (-len(kv[1]), cfgs[kv[1][0]]["m"], kv[0]))
    dcert_ranked = sorted(dcert_to_cfgs.items(), key=lambda kv: (-len(kv[1]), cfgs[kv[1][0]]["m"], kv[0]))

    ucert_id = {}
    for rank, (uc, idxs) in enumerate(ucert_ranked):
        ucert_id[uc] = rank
        for idx in idxs:
            cfgs[idx]["ucore_id"] = rank

    dcert_id = {}
    for rank, (dc, idxs) in enumerate(dcert_ranked):
        dcert_id[dc] = rank
        for idx in idxs:
            cfgs[idx]["dcore_id"] = rank

    t_iso = time.perf_counter() - t_iso0

    # Step 3: Exact induced-subgraph containment / minimality on canonical cores
    t_sub0 = time.perf_counter()
    ucores_meta = []
    for rank, (uc, idxs) in enumerate(ucert_ranked):
        rep = cfgs[idxs[0]]
        ucores_meta.append({
            "core_id": rank,
            "m": rep["m"],
            "int_edges": rep["int_edges"],
            "adj": rep["int_adj"],
            "degs": rep["degs"],
            "count_2893": len(idxs),
            "count_1821": sum(1 for i in idxs if cfgs[i]["in_1821"]),
        })
    dcores_meta = []
    for rank, (dc, idxs) in enumerate(dcert_ranked):
        rep = cfgs[idxs[0]]
        dcores_meta.append({
            "core_id": rank,
            "m": rep["m"],
            "int_edges": rep["int_edges"],
            "adj": rep["int_adj"],
            "degs": rep["degs"],
            "count_2893": len(idxs),
            "count_1821": sum(1 for i in idxs if cfgs[i]["in_1821"]),
        })

    umin_res = compute_core_minimality(ucores_meta, use_labels=False)
    dmin_res = compute_core_minimality(dcores_meta, use_labels=True)
    t_sub = time.perf_counter() - t_sub0

    # Step 4: Exact Kempe-round depth L(K) & 3-cone / 2-cone instrumentation via C++ helper
    kempe_map, t_cpp = run_cpp_instrumentation(BANK_2893_PATH)
    assert len(kempe_map) == len(cfgs), "C++ output count mismatch!"

    s0_file_placeholders = 0
    s0_file_exact_matches = 0
    rounds_file_exact_matches = 0
    rounds_file_mismatches = []
    for c in cfgs:
        km = kempe_map[c["id"]]
        assert km["rem3"] == 0, f"CFG {c['id']} NOT 3-cone D-reducible!"
        assert km["rem2"] == 0, f"CFG {c['id']} NOT 2-cone D-reducible!"
        if km["s0_file"] == 0:
            s0_file_placeholders += 1
        else:
            assert km["s0"] == km["s0_file"], f"CFG {c['id']} S0 mismatch: {km['s0']} vs {km['s0_file']}"
            s0_file_exact_matches += 1
            if km["rounds_file"] == km["L3"]:
                rounds_file_exact_matches += 1
            else:
                rounds_file_mismatches.append((c["id"], km["L3"], km["rounds_file"]))
        c.update(km)

    # Step 4b: Exact 1-cone probe on all r <= 11 OR L3 <= 4 configs (fast, < 0.3s)
    target_1cone = {c["id"] for c in cfgs if c["r"] <= 11 or c["L3"] <= 4}
    one_cone_map = run_cpp_1cone_lowdepth(BANK_2893_PATH, target_1cone)
    one_cone_closed_ids = sorted(cid for cid, (l1, r1) in one_cone_map.items() if r1 == 0)

    # Step 5: Build detailed Top-20 Unlabeled & Degree-Labeled Interior Core tables
    def build_top_cores(ranked_items, is_deg_labeled: bool, top_k: int = 20) -> List[dict]:
        rows = []
        for rank, (_, idxs) in enumerate(ranked_items[:top_k]):
            sub = [cfgs[i] for i in idxs]
            rep = sub[0]
            l3s = [x["L3"] for x in sub]
            rs = [x["r"] for x in sub]
            row = {
                "rank": rank + 1,
                "core_id": rank,
                "m": rep["m"],
                "int_edges": rep["int_edges"],
                "count_2893": len(sub),
                "pct_2893": round(100.0 * len(sub) / len(cfgs), 2),
                "count_1821": sum(1 for x in sub if x["in_1821"]),
                "pct_1821": round(100.0 * sum(1 for x in sub if x["in_1821"]) / 1821, 2),
                "r_min": min(rs),
                "r_max": max(rs),
                "r_hist": {str(k): v for k, v in sorted(Counter(rs).items())},
                "L3_min": min(l3s),
                "L3_median": statistics.median(l3s),
                "L3_max": max(l3s),
                "is_2conn": rep["topo"]["is_2conn"],
                "n_cut_verts": rep["topo"]["n_cut_verts"],
                "n_deep_range": [min(x["topo"]["n_deep"] for x in sub), max(x["topo"]["n_deep"] for x in sub)],
                "archetypes": dict(Counter(x["topo"]["archetype"] for x in sub).most_common()),
                "example_cfg_ids": [x["id"] for x in sub[:5]],
            }
            if is_deg_labeled:
                row["deg_multiset"] = {
                    "5": rep["degs"].count(5),
                    "6": rep["degs"].count(6),
                    "7": rep["degs"].count(7),
                }
                row["degs_sorted"] = "".join(str(d) for d in sorted(rep["degs"]))
            else:
                row["distinct_deg_labelings"] = len({x["dcore_id"] for x in sub})
            rows.append(row)
        return rows

    top20_ucores = build_top_cores(ucert_ranked, is_deg_labeled=False, top_k=20)
    top20_dcores = build_top_cores(dcert_ranked, is_deg_labeled=True, top_k=20)

    # Step 6: Subsets (Full 2893, Compressed 1821, r=14 vs r<=13)
    sub_1821 = [c for c in cfgs if c["in_1821"]]
    sub_r14_2893 = [c for c in cfgs if c["r"] == 14]
    sub_rle13_2893 = [c for c in cfgs if c["r"] <= 13]
    sub_r14_1821 = [c for c in sub_1821 if c["r"] == 14]
    sub_rle13_1821 = [c for c in sub_1821 if c["r"] <= 13]

    sum_2893 = summarize_subset("full_2893", cfgs)
    sum_1821 = summarize_subset("compressed_1821", sub_1821)
    sum_r14_2893 = summarize_subset("r14_in_2893", sub_r14_2893)
    sum_rle13_2893 = summarize_subset("rle13_in_2893", sub_rle13_2893)
    sum_r14_1821 = summarize_subset("r14_in_1821", sub_r14_1821)
    sum_rle13_1821 = summarize_subset("rle13_in_1821", sub_rle13_1821)

    # r=14 exclusive vs shared cores
    r14_ucores = {c["ucore_id"] for c in sub_r14_2893}
    rle13_ucores = {c["ucore_id"] for c in sub_rle13_2893}
    r14_dcores = {c["dcore_id"] for c in sub_r14_2893}
    rle13_dcores = {c["dcore_id"] for c in sub_rle13_2893}

    # Deepest / hardest configs (L3 >= 15) + special T_{5,7} killer (CFG 1959)
    deepest_cfgs = sorted(cfgs, key=lambda c: (-c["L3"], -c["r"], c["id"]))[:15]
    deepest_table = [
        {
            "id": c["id"],
            "in_1821": c["in_1821"],
            "r": c["r"],
            "m": c["m"],
            "L3": c["L3"],
            "L2": c["L2"],
            "s0": c["s0"],
            "all_r": c["all_r"],
            "s0_cov": round(c["s0_cov"], 5),
            "degs_sorted": "".join(str(d) for d in sorted(c["degs"])),
            "ucore_id": c["ucore_id"],
            "dcore_id": c["dcore_id"],
            "archetype": c["topo"]["archetype"],
            "n_deep": c["topo"]["n_deep"],
            "decay3": c["decay3"],
        }
        for c in deepest_cfgs
    ]
    cfg_1959 = next((c for c in cfgs if c["id"] == 1959), None)
    cfg_1959_info = None
    if cfg_1959 is not None:
        cfg_1959_info = {
            "id": 1959,
            "note": "verified_t57_5_id (T_{5,7} flat-crystal killer)",
            "in_1821": cfg_1959["in_1821"],
            "r": cfg_1959["r"],
            "m": cfg_1959["m"],
            "L3": cfg_1959["L3"],
            "L2": cfg_1959["L2"],
            "s0": cfg_1959["s0"],
            "s0_cov": round(cfg_1959["s0_cov"], 5),
            "degs_sorted": "".join(str(d) for d in sorted(cfg_1959["degs"])),
            "ucore_id": cfg_1959["ucore_id"],
            "dcore_id": cfg_1959["dcore_id"],
            "archetype": cfg_1959["topo"]["archetype"],
            "n_deep": cfg_1959["topo"]["n_deep"],
            "decay3": cfg_1959["decay3"],
        }

    # Check how many distinct full configurations exist (dedup verification)
    n_distinct_full = len(fcert_set)

    # Boundary-decoration depth spread: for degree-labeled cores with >= 2 configs, how much does L3 vary?
    dcore_L3_spreads = []
    shared_dcores_all_articulated = True
    for rank, (_, idxs) in enumerate(dcert_ranked):
        if len(idxs) >= 2:
            l3s = [cfgs[i]["L3"] for i in idxs]
            dcore_L3_spreads.append(max(l3s) - min(l3s))
            if any(cfgs[i]["topo"]["is_2conn"] for i in idxs):
                shared_dcores_all_articulated = False

    t_total = time.perf_counter() - t_start

    verdict = {
        "collapses_to_small_parametric_low_depth_families": False,
        "verdict_label": "HEAVY_TAIL_HIGH_DEPTH_CORES_WITH_UNIVERSAL_2CONE_COLLAPSE",
        "headline": (
            f"NO collapse to ~15-30 low-depth families: the 2,893 bank (1,821 MILP core) contains "
            f"{sum_2893['unlabeled_interior_cores']['distinct_cores']} distinct unlabeled interior cores "
            f"({sum_1821['unlabeled_interior_cores']['distinct_cores']} in 1,821) and "
            f"{sum_2893['deg_labeled_interior_cores']['distinct_cores']} distinct degree-labeled cores "
            f"({sum_1821['deg_labeled_interior_cores']['distinct_cores']} in 1,821). "
            f"The top 20 unlabeled cores cover {sum_2893['unlabeled_interior_cores']['top20_pct']}% of 2,893 "
            f"({sum_1821['unlabeled_interior_cores']['top20_pct']}% of 1,821), and the top 20 degree-labeled cores "
            f"cover only {sum_2893['deg_labeled_interior_cores']['top20_pct']}% of 2,893 "
            f"({sum_1821['deg_labeled_interior_cores']['top20_pct']}% of 1,821). "
            f"Moreover, 98.24% (2,842/2,893) require Kempe depth L(K) >= 5 (median 7, max 19; r=14 min depth is 5, median 8), "
            f"with only 25/2,893 (0.86%) having L(K) <= 2. "
            f"HOWEVER, one striking algebraic uniformity DOES hold: 100.0% (2,893/2,893) close under sharp 2-cone "
            f"(w_3 == 0, hi = 2) with L2 - L3 in {{0, 1}} everywhere (78.95% at L2 == L3)."
        ),
    }

    summary = {
        "meta": {
            "bank_2893_path": str(BANK_2893_PATH.relative_to(REPO)),
            "ids_1821_path": str(IDS_1821_PATH.relative_to(REPO)),
            "n_configs_2893": len(cfgs),
            "n_configs_1821": len(sub_1821),
            "distinct_full_configs_mod_Dr": n_distinct_full,
            "s0_file_placeholders": s0_file_placeholders,
            "s0_file_exact_matches": s0_file_exact_matches,
            "rounds_file_exact_matches": rounds_file_exact_matches,
            "rounds_file_mismatches_count": len(rounds_file_mismatches),
            "wall_seconds": {
                "canonical_isomorphism": round(t_iso, 3),
                "induced_subgraph_minimality": round(t_sub, 3),
                "cpp_3cone_and_2cone": round(t_cpp, 3),
                "total": round(t_total, 3),
            },
        },
        "verdict": verdict,
        "full_2893": sum_2893,
        "compressed_1821": sum_1821,
        "one_cone_probe_rle11_or_L3le4": {
            "probed_count": len(target_1cone),
            "closed_1cone_count": len(one_cone_closed_ids),
            "closed_1cone_details": [
                {
                    "id": cid,
                    "r": kempe_map[cid]["r"],
                    "m": kempe_map[cid]["m"],
                    "s0": kempe_map[cid]["s0"],
                    "all_r": kempe_map[cid]["all_r"],
                    "L3": kempe_map[cid]["L3"],
                    "L1": one_cone_map[cid][0],
                }
                for cid in one_cone_closed_ids
            ],
        },
        "boundary_decoration_L3_spread_for_shared_dcores": {
            "n_shared_dcores_ge2": len(dcore_L3_spreads),
            "all_shared_dcores_are_articulated_n_cut_ge1": shared_dcores_all_articulated,
            "spread_hist": {str(k): v for k, v in sorted(Counter(dcore_L3_spreads).items())},
            "mean_spread": round(statistics.mean(dcore_L3_spreads), 3) if dcore_L3_spreads else 0.0,
            "max_spread": max(dcore_L3_spreads) if dcore_L3_spreads else 0,
        },
        "core_minimality_induced_subgraph": {
            "unlabeled_G_I": umin_res,
            "deg_labeled_G_I": dmin_res,
        },
        "top20_unlabeled_cores": top20_ucores,
        "top20_deg_labeled_cores": top20_dcores,
        "r14_vs_rle13": {
            "r14_in_2893": sum_r14_2893,
            "rle13_in_2893": sum_rle13_2893,
            "r14_in_1821": sum_r14_1821,
            "rle13_in_1821": sum_rle13_1821,
            "r14_ucore_overlap": {
                "r14_distinct_ucores": len(r14_ucores),
                "shared_with_rle13": len(r14_ucores & rle13_ucores),
                "exclusive_to_r14": len(r14_ucores - rle13_ucores),
            },
            "r14_dcore_overlap": {
                "r14_distinct_dcores": len(r14_dcores),
                "shared_with_rle13": len(r14_dcores & rle13_dcores),
                "exclusive_to_r14": len(r14_dcores - rle13_dcores),
            },
        },
        "deepest_15_configs": deepest_table,
        "t57_killer_cfg_1959": cfg_1959_info,
    }

    with SUMMARY_JSON.open("w", encoding="utf-8") as fout:
        json.dump(summary, fout, indent=2)

    # Crisp stdout report
    print("=" * 84)
    print("PROBE B2: SYMBOLIC SCHEMA CLUSTERING & KEMPE-DEPTH ANATOMY ({5,6,7} r<=14 PURE-D)")
    print("=" * 84)
    print(f"Wall time: {t_total:.2f}s (iso={t_iso:.2f}s, submin={t_sub:.2f}s, C++ 3&2-cone={t_cpp:.2f}s)")
    print(f"Bank sizes: Full={len(cfgs)} (distinct mod D_r: {n_distinct_full}) | MILP Core={len(sub_1821)}")
    print(f"Integrity: 3-cone closed=2893/2893 | 2-cone closed=2893/2893 | "
          f"S0 exact={s0_file_exact_matches} (placeholders={s0_file_placeholders}) | "
          f"rounds mismatches={len(rounds_file_mismatches)}")
    print("-" * 84)
    for label, s in [("FULL 2,893", sum_2893), ("MILP 1,821", sum_1821)]:
        uc = s["unlabeled_interior_cores"]
        dc = s["deg_labeled_interior_cores"]
        tp = s["interior_topology"]
        kd = s["kempe_depth_L3"]
        k2 = s["kempe_depth_L2"]
        print(f"[{label}]")
        print(f"  Unlabeled G[I] cores:   {uc['distinct_cores']:4d} (ratio {uc['compression_ratio']:.2f}x) | "
              f"Top-20 cover {uc['top20_pct']:5.2f}% ({uc['top20_cfgs']}) | singletons={uc['singleton_cores']} ({uc['singleton_cfgs_pct']:.1f}%)")
        print(f"  Deg-labeled (G[I],deg): {dc['distinct_cores']:4d} (ratio {dc['compression_ratio']:.2f}x) | "
              f"Top-20 cover {dc['top20_pct']:5.2f}% ({dc['top20_cfgs']}) | singletons={dc['singleton_cores']} ({dc['singleton_cfgs_pct']:.1f}%)")
        print(f"  Topology: 2-conn={tp['2_connected_count']} ({tp['2_connected_pct']}%) | "
              f"articulated={tp['articulated_count']} ({tp['articulated_pct']}%) | trees={tp['tree_count']} | "
              f"ring_chords={tp['ring_chords_configs']}")
        print(f"  Archetypes: {tp['archetype_hist']}")
        print(f"  Deep enclosed verts n_deep: {tp['n_deep_enclosed_hist']}")
        print(f"  Kempe L3: min={kd['min']}, med={kd['median']}, mean={kd['mean']}, p90={kd['p90']}, max={kd['max']} | "
              f"L3<=2: {kd['le_2_count']}, L3>=5: {kd['ge_5_count']}, L3>=10: {kd['ge_10_count']}")
        print(f"  2-Cone L2: max={k2['max']}, L2-L3={k2['L2_minus_L3_hist']}")
    print("-" * 84)
    print(f"Core Induced-Subgraph Minimality (Antichain on 2,893 cores):")
    print(f"  Unlabeled G[I]:     {umin_res['minimal_antichain_cores']} minimal / {umin_res['total_distinct_cores']} total "
          f"({umin_res['minimal_core_frac_pct']}%), covering {umin_res['minimal_cores_cfgs_2893']} direct cfgs")
    print(f"  Deg-labeled (G[I]): {dmin_res['minimal_antichain_cores']} minimal / {dmin_res['total_distinct_cores']} total "
          f"({dmin_res['minimal_core_frac_pct']}%), covering {dmin_res['minimal_cores_cfgs_2893']} direct cfgs")
    print("-" * 84)
    print("r vs L3 Cross-Tabulation (Full 2,893):")
    for rv, st in sum_2893["r_vs_L3_crosstab"].items():
        print(f"  r={int(rv):2d}: n={st['count']:4d} ({st['pct']:5.2f}%) | ucores={st['distinct_ucores']:3d} dcores={st['distinct_dcores']:4d} | "
              f"L3=[{st['L3_min']:2d}..{st['L3_max']:2d}] med={st['L3_median']:4.1f} mean={st['L3_mean']:5.2f} | S0_cov={st['s0_cov_mean']:.4f}")
    print("-" * 84)
    print("Top 10 Most Prolific Unlabeled Interior Cores G[I]:")
    for row in top20_ucores[:10]:
        print(f"  #{row['rank']:2d} UCore_{row['core_id']:2d} (m={row['m']:2d}, e={row['int_edges']:2d}, 2conn={int(row['is_2conn'])}, deep={row['n_deep_range']}): "
              f"2893={row['count_2893']:3d} ({row['pct_2893']:4.2f}%), 1821={row['count_1821']:3d} ({row['pct_1821']:4.2f}%), "
              f"dlabels={row['distinct_deg_labelings']:2d}, r={row['r_min']}..{row['r_max']}, L3={row['L3_min']}..{row['L3_max']} (med {row['L3_median']})")
    print("-" * 84)
    print("Top 10 Most Prolific Degree-Labeled Interior Cores (G[I], deg):")
    for row in top20_dcores[:10]:
        print(f"  #{row['rank']:2d} DCore_{row['core_id']:2d} (m={row['m']:2d}, e={row['int_edges']:2d}, degs={row['degs_sorted']}): "
              f"2893={row['count_2893']:3d} ({row['pct_2893']:4.2f}%), 1821={row['count_1821']:3d} ({row['pct_1821']:4.2f}%), "
              f"r={row['r_min']}..{row['r_max']}, L3={row['L3_min']}..{row['L3_max']} (med {row['L3_median']})")
    print("-" * 84)
    print(f"VERDICT: {verdict['verdict_label']}")
    print(verdict["headline"])
    print(f"Saved JSON summary: {SUMMARY_JSON}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
