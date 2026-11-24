#!/usr/bin/env python3
"""
referee_kit/generate_from_first_principles.py
=============================================
First-Principles Generator & Auditor for the Four-Colour Formal Proof (`novelCore`).

Demonstrates and executes—using ONLY Python 3's standard library—how every finite
certificate in Tier 2 (`79` prime tangles & `K3Prog` derivations, `66` discharging
rules & 3-gram ceiling, and `39,235` link-word branch-and-bound closures) is
generated deterministically from three transparent inputs:
  1. `schemas35`      : The 35 human-readable 2-ball rule schemas (`w ∈ {1, 2}`, scale 10)
  2. `rsst633Configs` : The 633 RSST planar configuration cyclic rotations (`I b` / `R t`)
  3. `seedK3`         : A single proper 3-cycle `[(w, 2), (v, 1), (u, 0)]`

Modes (explicit build-vs-generation flag):
  • Default (`--from-scratch`, used for paper reporting & standalone verification):
      Generates the 66 oriented rules (`rules66` at `scaleM10 = 10`), derives the 3-gram
      sector ceiling from raw rule max-SAT, compiles `K3Prog` triangle programs directly
      from atom graphs by greedy triangle-ear peeling, synthesizes all 17,620 prime tangle
      entries (`dict79Exec`) from `seedK3`, discovers 2-ball configuration embeddings + B&B
      closures from scratch across all 39,235 canonical link words (`5 <= d <= 14`), AND
      cross-verifies all 57 committed pure-kernel `Damped*` shards (`DampedRules05..14`,
      `DampedGauge*`, `DampedDeg05..14`).
  • `--use-cached`:
      Replays and verifies `dict79Exec` and all 57 committed pure-kernel `Damped*` shards
      (`4,941` embeddings, `6,245` gauge checkpoints, `10` `[5..9]^{5d}` roots, `439,558` leaves).
  • `--emit-shards`:
      Writes standalone hex witness shards `CertD05.lean` .. `CertD14.lean` directly from
      first-principles 2-ball witness discovery.
"""

from __future__ import annotations

import argparse
import ast
import glob
import os
import re
import sys
import time
from collections import defaultdict
from itertools import permutations
from typing import Dict, List, Optional, Set, Tuple

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DISC_DIR = os.path.join(REPO_ROOT, "FourColor", "Discharging")
FAST_DIR = os.path.join(REPO_ROOT, "FourColor", "Tangles")


def set_repo_root(repo_root: str) -> None:
    global REPO_ROOT, DISC_DIR, FAST_DIR
    REPO_ROOT = os.path.abspath(repo_root)
    DISC_DIR = os.path.join(REPO_ROOT, "FourColor", "Discharging")
    FAST_DIR = os.path.join(REPO_ROOT, "FourColor", "Tangles")


# ==============================================================================
# 1. Parse Human-Readable `schemas35` & `rsst633Configs` from `DischargingData633.lean`
# ==============================================================================

def parse_schemas_and_configs(lean_path: str):
    txt = open(lean_path, encoding="utf-8").read()

    # 1A. Parse the 35 1-line rule schemas: ⟨achiral, nU, w, [.sp k lo hi, ...]⟩
    schemas = []
    for m in re.finditer(
        r"⟨(true|false)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*\[([^\]]*)\]⟩", txt
    ):
        achiral = m.group(1) == "true"
        nU = int(m.group(2))
        w = int(m.group(3))
        conds_s = m.group(4).strip()
        conds = []
        if conds_s:
            for part in conds_s.split(","):
                toks = part.strip().split()
                kind = toks[0]
                nums = [int(x) for x in toks[1:]]
                conds.append((kind, nums))
        schemas.append((achiral, nU, w, conds))
    assert len(schemas) == 35, f"Expected 35 schemas, found {len(schemas)}"

    # 1B. Parse the 633 1-line RSST configurations: mkCfg id ring #[#[R 1, I 1, ...], ...]
    cfgs = []
    for m in re.finditer(r"mkCfg\s+(\d+)\s+(\d+)\s+#\[(.*)\]", txt):
        cid = int(m.group(1))
        ring = int(m.group(2))
        inner = m.group(3)
        rows = []
        for rm in re.finditer(r"#\[([^\[\]]*)\]", inner):
            entries = []
            for tok in rm.group(1).split(","):
                t = tok.strip()
                if not t:
                    continue
                kind, val = t.split()
                entries.append((kind == "R", int(val)))
            rows.append(entries)
        deg = [len(r) for r in rows]
        cfgs.append((cid, ring, len(rows), deg, rows))
    assert len(cfgs) == 633, f"Expected 633 configs, found {len(cfgs)}"
    return schemas, cfgs


def valid_rule_pure(rule) -> bool:
    """1-for-1 Python parity check with `DischargingPure.validRulePure`."""
    nU, w, su = rule
    if not (5 <= nU <= 8 and w != 0 and len(su) == nU):
        return False
    for sp_r, hat_r, fans_r in su:
        if not (5 <= sp_r[0] <= sp_r[1] <= 9 and 5 <= hat_r[0] <= hat_r[1] <= 9):
            return False
        if not all(5 <= f[0] <= f[1] <= 9 for f in fans_r):
            return False
        if not (
            all(f == (5, 9) for f in fans_r)
            or (sp_r[0] == sp_r[1] and 6 <= sp_r[0] <= 8 and len(fans_r) == sp_r[0] - 5)
        ):
            return False
    return True


def expand_schemas_to_rules(schemas):
    """Expands the 35 schemas into 66 oriented rules (`rules66`) and their mirror involution (`mirrorPerm66`)."""
    rules = []
    mirror_perm = []
    for achiral, nU, w, conds in schemas:
        assert 5 <= nU <= 8 and w in (1, 2), f"Invalid rule header: nU={nU}, w={w}"
        sp = [(5, 9)] * nU
        hat = [(5, 9)] * nU
        fans: List[List[Tuple[int, int]]] = [[] for _ in range(nU)]
        for kind, nums in conds:
            if kind == ".sp":
                k, lo, hi = nums
                assert 0 <= k < nU and 5 <= lo <= hi <= 9, f"Invalid .sp: {nums}"
                sp[k] = (lo, hi)
            elif kind == ".hat":
                k, lo, hi = nums
                assert 0 <= k < nU and 5 <= lo <= hi <= 9, f"Invalid .hat: {nums}"
                hat[k] = (lo, hi)
            else:
                assert kind == ".fan", f"Unknown rule condition kind: {kind}"
        for kind, nums in conds:
            if kind == ".fan":
                k, fi, lo, hi = nums
                assert 0 <= k < nU and 5 <= lo <= hi <= 9, f"Invalid .fan range: {nums}"
                assert sp[k][0] == sp[k][1], (
                    f".fan constraint on spoke {k} requires lo == hi (`validRulePure`), got {sp[k]}"
                )
                assert 6 <= sp[k][0] <= 8, f".fan spoke degree out of [6..8]: {sp[k]}"
                nf = sp[k][0] - 5
                assert 0 <= fi < nf, f".fan index {fi} out of range 0..{nf - 1}"
                if not fans[k]:
                    fans[k] = [(5, 9)] * nf
                fans[k][fi] = (lo, hi)
        su = tuple((sp[k], hat[k], tuple(fans[k])) for k in range(nU))
        p = (nU, w, su)
        assert valid_rule_pure(p), f"Expanded rule failed validRulePure: {p}"
        if achiral:
            mirror_perm.append(len(rules))
            rules.append(p)
        else:
            msu = tuple(
                (
                    su[(4 + 2 * nU - k) % nU][0],
                    su[(5 + 2 * nU - k) % nU][1],
                    tuple(reversed(su[(4 + 2 * nU - k) % nU][2])),
                )
                for k in range(nU)
            )
            mp = (nU, w, msu)
            assert valid_rule_pure(mp), f"Mirrored rule failed validRulePure: {mp}"
            idx = len(rules)
            mirror_perm.extend([idx + 1, idx])
            rules.append(p)
            rules.append(mp)
    return rules, mirror_perm


# ==============================================================================
# 2. First-Principles `K3Prog` Triangle-Ear Compiler & `seedK3` Synthesizer
# ==============================================================================

ALL_PERMS4 = list(permutations(range(4)))


def parse_atom_graphs(lean_path: str):
    """Extracts the 79 prime atom graph topologies + cached canonTables from FastTangleData633.lean."""
    txt = open(lean_path, encoding="utf-8").read()
    atoms = []
    arr_pat = r"#\[(?:#\[[^\]]*\]\s*,?\s*)*\]"

    def parse_arr2d(s: str) -> List[List[int]]:
        parts = re.findall(r"#\[([^\[\]]*)\]", s.strip()[2:-1])
        return [[int(x.strip()) for x in p.split(",") if x.strip()] if p.strip() else [] for p in parts]

    for m in re.finditer(
        rf'def (capL_\d+|capR_\d+) : CapAtomSpec :=\s*\{{\s*'
        rf'idName := "([^"]+)", nRing := (\d+), mLocal := (\d+), poleU := (\d+), poleV := (\d+),\s*'
        rf'ringAdj := ({arr_pat})\s*,\s*intAdj := ({arr_pat})\s*,\s*canonTable := #\[(.*?)\]\s*\}}',
        txt,
        re.S,
    ):
        kind = "L" if m.group(1).startswith("capL") else "R"
        n_ring, m_loc, pu, pv = map(int, m.group(3, 4, 5, 6))
        ring_adj = parse_arr2d(m.group(7))
        int_adj = parse_arr2d(m.group(8))
        ct = {int(a): int(b) for a, b in re.findall(r"\((\d+),\s*(\d+)\)", m.group(9))}
        atoms.append((kind, m.group(2), (n_ring, m_loc, pu, pv, ring_adj, int_adj), ct))

    for m in re.finditer(
        rf'def (bimod_\d+) : BimodAtomSpec :=\s*\{{\s*'
        rf'idName := "([^"]+)", nTop := (\d+), nBot := (\d+), mLocal := (\d+), '
        rf'lu1 := (\d+), lv1 := (\d+), lu2 := (\d+), lv2 := (\d+),\s*'
        rf'topAdj := ({arr_pat})\s*,\s*botAdj := ({arr_pat})\s*,\s*intAdj := ({arr_pat})\s*,\s*'
        rf'canonTable := #\[(.*?)\]\s*\}}',
        txt,
        re.S,
    ):
        n_top, n_bot, m_loc, u1, v1, u2, v2 = map(int, m.group(3, 4, 5, 6, 7, 8, 9))
        top_adj = parse_arr2d(m.group(10))
        bot_adj = parse_arr2d(m.group(11))
        int_adj = parse_arr2d(m.group(12))
        ct = {}
        for em in re.finditer(r"\((\d+),\s*#\[([^\]]+)\]\)", m.group(13)):
            ct[int(em.group(1))] = tuple(int(x.strip()) for x in em.group(2).split(","))
        atoms.append(("M", m.group(2), (n_top, n_bot, m_loc, u1, v1, u2, v2, top_adj, bot_adj, int_adj), ct))

    assert len(atoms) == 79, f"Expected 79 prime atoms, found {len(atoms)}"
    return atoms


def build_atom_edges_and_ports(kind: str, spec) -> Tuple[Set[Tuple[int, int]], Set[int]]:
    """Builds the undirected simple graph of an atom and its boundary port set."""
    edges: Set[Tuple[int, int]] = set()

    def add_e(u: int, v: int):
        if u != v:
            edges.add((min(u, v), max(u, v)))

    if kind in ("L", "R"):
        n_ring, m_loc, pu, pv, ring_adj, int_adj = spec
        # Vertices: 0..n_ring-1 are open arc vertices; n_ring..n_ring+m_loc-1 are local vertices
        for i in range(n_ring - 1):
            add_e(i, i + 1)
        for u in range(m_loc):
            for r in ring_adj[u]:
                add_e(n_ring + u, r)
            for v in int_adj[u]:
                add_e(n_ring + u, n_ring + v)
        ports = set(range(n_ring)) | {n_ring + pu, n_ring + pv}
        return edges, ports
    else:
        n_top, n_bot, m_loc, u1, v1, u2, v2, top_adj, bot_adj, int_adj = spec
        # Vertices: 0..n_top-1 top arc; n_top..n_top+n_bot-1 bot arc; base..base+m_loc-1 local
        base = n_top + n_bot
        for i in range(n_top - 1):
            add_e(i, i + 1)
        for i in range(n_bot - 1):
            add_e(n_top + i, n_top + i + 1)
        for u in range(m_loc):
            for r in top_adj[u]:
                add_e(base + u, r)
            for r in bot_adj[u]:
                add_e(base + u, n_top + r)
            for v in int_adj[u]:
                add_e(base + u, base + v)
        ports = set(range(base)) | {base + u1, base + v1, base + u2, base + v2}
        return edges, ports


def compile_k3prog_from_graph(edges: Set[Tuple[int, int]], ports: Set[int]):
    """
    First-principles `K3Prog` compiler from raw atom adjacency:
    Greedily grows a connected triangle tree from a root triangle `seedK3(u, v, w)`,
    covering remaining bare chords via the 2-triangle `spokeGadget` (`glueK3` + `glueK3`
    + `forgetVertex`) and forgetting interior hubs as soon as all incident edges are covered.
    """
    adj: Dict[int, Set[int]] = defaultdict(set)
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)

    tris = []
    verts = sorted(adj.keys())
    for i, u in enumerate(verts):
        for v in verts[i + 1 :]:
            if v in adj[u]:
                for w in verts[verts.index(v) + 1 :]:
                    if w in adj[u] and w in adj[v]:
                        tris.append((u, v, w))

    assert tris, "Every prime tangle atom contains at least one triangle"
    # Root at triangle with maximum degree sum
    u0, v0, w0 = max(tris, key=lambda t: len(adj[t[0]]) + len(adj[t[1]]) + len(adj[t[2]]))
    ops = [("seed", u0, v0, w0)]
    active_verts = {u0, v0, w0}
    covered = {(min(u0, v0), max(u0, v0)), (min(v0, w0), max(v0, w0)), (min(u0, w0), max(u0, w0))}
    used_tris = {(u0, v0, w0)}
    forgotten: Set[int] = set()
    fresh_id = (max(verts) + 100) if verts else 100

    def has_uncovered(v: int) -> bool:
        return any((min(v, y), max(v, y)) not in covered for y in adj[v])

    def maybe_forget():
        for x in sorted(active_verts - ports - forgotten):
            if not has_uncovered(x):
                # Keep `x` if some active neighbor `u` with uncovered edges needs `x` as its spokeGadget anchor
                needed = any(
                    has_uncovered(u)
                    and not any(
                        z != x and z not in forgotten and (min(u, z), max(u, z)) in covered
                        for z in adj[u]
                    )
                    for u in (adj[x] & (active_verts - forgotten))
                )
                if not needed:
                    ops.append(("forget", x))
                    forgotten.add(x)

    maybe_forget()
    while covered < edges:
        # Prefer gluing a triangle sharing 2 already-active vertices (ear step)
        best = None
        for t in tris:
            if t in used_tris:
                continue
            t_set = set(t)
            if t_set & forgotten:
                continue
            shared = t_set & active_verts
            new_e = sum(
                1 for a, b in ((t[0], t[1]), (t[1], t[2]), (t[0], t[2]))
                if (min(a, b), max(a, b)) not in covered
            )
            if new_e == 0:
                used_tris.add(t)
                continue
            if len(shared) >= 2:
                cand = (len(shared), new_e, t)
                if best is None or cand > best:
                    best = cand
        if best is not None:
            _, _, t = best
            used_tris.add(t)
            in_act = [x for x in t if x in active_verts]
            out_act = [x for x in t if x not in active_verts]
            if len(in_act) == 3:
                a, b, w = in_act
            else:
                a, b = in_act[0], in_act[1]
                w = out_act[0]
            ops.append(("glue", a, b, w))
            active_verts.update(t)
            for x, y in ((t[0], t[1]), (t[1], t[2]), (t[0], t[2])):
                covered.add((min(x, y), max(x, y)))
            maybe_forget()
            continue

        # Otherwise cover an uncovered edge incident to `active_verts` via 2-triangle `spokeGadget`
        rem_incident = [
            (u, v) for (u, v) in sorted(edges - covered)
            if (u in active_verts or v in active_verts) and u not in forgotten and v not in forgotten
        ]
        assert rem_incident, "Disconnected atom graph"
        u, v = rem_incident[0]
        if u not in active_verts:
            u, v = v, u
        # Pick an active neighbor `r` of `u` already in `covered` to anchor `spokeGadget(u, r, v; aux)`
        r_cands = [
            x for x in sorted(active_verts - forgotten)
            if x != u and x != v and (min(u, x), max(u, x)) in covered
        ]
        r = r_cands[0]
        aux = fresh_id
        fresh_id += 1
        # spokeGadget (SingleRuleK3.lean line 316): glue (u, r, aux), glue (u, aux, v), forget aux
        ops.append(("glue", u, r, aux))
        ops.append(("glue", u, aux, v))
        ops.append(("forget", aux))
        active_verts.add(v)
        covered.add((min(u, v), max(u, v)))
        maybe_forget()

    return ops


def eval_k3prog_from_seed(ops) -> List[Tuple[Tuple[int, int], ...]]:
    """Evaluates a `K3Prog` directly from the single canonical `seedK3` root `[(w,2),(v,1),(u,0)]`."""
    assert ops[0][0] == "seed"
    _, u0, v0, w0 = ops[0]
    frontier: List[Tuple[Tuple[int, int], ...]] = [((w0, 2), (v0, 1), (u0, 0))]
    for op in ops[1:]:
        if op[0] == "glue":
            _, a, b, w = op
            nxt = []
            for st in frontier:
                d = dict(st)
                cas = [d[a]] if a in d else [0, 1, 2, 3]
                cbs = [d[b]] if b in d else [0, 1, 2, 3]
                cws = [d[w]] if w in d else [0, 1, 2, 3]
                for ca in cas:
                    for cb in cbs:
                        if ca == cb:
                            continue
                        for cw in cws:
                            if cw == ca or cw == cb:
                                continue
                            st2 = list(st)
                            if a not in d:
                                st2.append((a, ca))
                            if b not in d:
                                st2.append((b, cb))
                            if w not in d:
                                st2.append((w, cw))
                            nxt.append(tuple(st2))
            frontier = nxt
        else:
            _, h = op
            seen = set()
            deduped = []
            for st in frontier:
                st2 = tuple((k, c) for (k, c) in st if k != h)
                if st2 not in seen:
                    seen.add(st2)
                    deduped.append(st2)
            frontier = deduped
    return frontier


def canon_arc(n: int, cols: Tuple[int, ...]) -> int:
    mp = [-1, -1, -1, -1]
    nxt = 0
    code = 0
    for i in range(n):
        c = cols[i]
        if mp[c] == -1:
            mp[c] = nxt
            nxt += 1
        code |= mp[c] << (2 * i)
    return code


def decode_arc(n: int, code: int) -> Tuple[int, ...]:
    return tuple((code >> (2 * i)) & 3 for i in range(n))


def synth_canon_table(kind: str, spec, frontier):
    if kind in ("L", "R"):
        n_ring, _, pu, pv, _, _ = spec
        acc: Dict[int, int] = {}
        for st in frontier:
            d = dict(st)
            raw_arc = tuple(d[i] for i in range(n_ring))
            cc = canon_arc(n_ring, raw_arc)
            dec = decode_arc(n_ring, cc)
            cu0, cv0 = d[n_ring + pu], d[n_ring + pv]
            mask = acc.get(cc, 0)
            for p in ALL_PERMS4:
                if tuple(p[c] for c in raw_arc) == dec:
                    mask |= 1 << (4 * p[cu0] + p[cv0])
            acc[cc] = mask
        return dict(sorted(acc.items()))
    else:
        n_top, n_bot, _, u1, v1, u2, v2, _, _, _ = spec
        base = n_top + n_bot
        n_arc = n_top + n_bot
        acc_m: Dict[int, List[int]] = {}
        for st in frontier:
            d = dict(st)
            raw_arc = tuple(d[i] for i in range(n_arc))
            cc = canon_arc(n_arc, raw_arc)
            dec = decode_arc(n_arc, cc)
            cu1, cv1, cu2, cv2 = d[base + u1], d[base + v1], d[base + u2], d[base + v2]
            mat = acc_m.setdefault(cc, [0] * 16)
            for p in ALL_PERMS4:
                if tuple(p[c] for c in raw_arc) == dec:
                    mat[4 * p[cu1] + p[cv1]] |= 1 << (4 * p[cu2] + p[cv2])
        return {k: tuple(v) for k, v in sorted(acc_m.items())}


# ==============================================================================
# 3. First-Principles 3-Gram Ceiling & 2-Ball B&B Link-Word Closure
# ==============================================================================

def cp3gram_formula(b: int, c: int, d: int) -> int:
    b5 = lambda x: 2 if x == 0 else (1 if x == 1 else 0)
    b6 = lambda x: 3 if x == 0 else (2 if x == 1 else 0)
    if c == 0:
        return 2 + b5(b) + b5(d)
    if c == 1:
        return b6(b) + b6(d)
    if c == 2:
        if b <= 1 and d <= 1:
            return b6(b) + b6(d)
        if (b == 0 and d == 2) or (b == 2 and d == 0):
            return 3
        if b <= 1 or d <= 1:
            return 2
        return 0
    if c == 3:
        return 4 if (b == 0 and d == 0) else 0
    return 0


def build_Z(d: int, link: List[int]) -> List[int]:
    Z: List[int] = []
    for i in range(d):
        L = link[i]
        if L == 9:
            Z.extend([1 + 2 * d + 3 * i, 1000 + 2 * i, 1000 + 2 * i + 1, 1 + 2 * d + 3 * i + 2, 1 + d + i])
        else:
            Z.extend([1 + 2 * d + 3 * i + j0 for j0 in range(L - 5)] + [1 + d + i])
    return Z


def verify_emb_pure(
    d: int, link: List[int], cfg, phi: Tuple[int, ...], sigma: int, shifts: Tuple[int, ...],
    Z: Optional[List[int]] = None, z_idx: Optional[Dict[int, int]] = None
):
    _, ring, m, deg, rows = cfg
    assert sigma in (-1, 1), f"Invalid sigma: {sigma}"
    assert len(shifts) == m and all(0 <= sh < g for sh, g in zip(shifts, deg)), (
        f"Invalid shifts {shifts} for degrees {deg}"
    )
    if not (len(link) == d and d >= 5 and all(5 <= L <= 9 for L in link) and ring > 0 and m > 0):
        return None
    if len(phi) != m:
        return None
    if Z is None:
        Z = build_Z(d, link)
    M = len(Z)
    if z_idx is None:
        z_idx = {v: idx for idx, v in enumerate(Z)}
    phi_set = set(phi)
    if len(phi_set) != m:
        return None
    deg5_hats = {phi[a] for a in range(m) if deg[a] == 5 and 1 + d <= phi[a] < 1 + 2 * d}

    def is_pinch(t: int) -> bool:
        return Z[t] in deg5_hats

    rep = list(range(M))
    for u in range(M):
        cur = u
        for _ in range(M):
            u1 = (cur + 1) % M
            if is_pinch(u1):
                cur = u1
            else:
                break
        rep[u] = cur
    for u in range(M):
        if is_pinch((u + 1) % M) and rep[u] != rep[(u + 1) % M]:
            return None

    rf_rows = []
    for a in range(m):
        hv = phi[a]
        g = deg[a]
        if hv == 0:
            if d != g:
                return None
            rfa = [1 + i for i in range(d)]
        elif 1 <= hv <= d:
            i = hv - 1
            L = link[i]
            if not (L <= 8 and L == g):
                return None
            rfa = (
                [0, 1 + (i + d - 1) % d, 1 + d + (i + d - 1) % d]
                + [1 + 2 * d + 3 * i + j0 for j0 in range(L - 5)]
                + [1 + d + i, 1 + (i + 1) % d]
            )
        elif 1 + d <= hv < 1 + 2 * d:
            if not (5 <= g <= 8) or hv not in z_idx:
                return None
            i = hv - 1 - d
            t = z_idx[hv]
            base = [Z[(t + 1) % M], 1 + (i + 1) % d, 1 + i, Z[(t - 1) % M], 2000 + rep[(t - 1) % M]]
            rfa = base if g == 5 else base + [3000 + 10 * a + s for s in range(g - 6)] + [2000 + rep[t]]
        elif 1 + 2 * d <= hv < 1 + 5 * d:
            if not (5 <= g <= 8) or hv not in z_idx:
                return None
            q = hv - 1 - 2 * d
            i, j = q // 3, (q % 3) + 1
            if link[i] >= 9 and j == 2:
                return None
            t = z_idx[hv]
            rfa = (
                [Z[(t + 1) % M], 1 + i, Z[(t - 1) % M], 2000 + rep[(t - 1) % M]]
                + [3000 + 10 * a + s for s in range(g - 5)]
                + [2000 + rep[t]]
            )
        else:
            return None
        if len(rfa) != g or len(set(rfa)) != g:
            return None
        rf_rows.append(rfa)

    rho = {}
    for a in range(m):
        g, sh = deg[a], shifts[a]
        for k, (is_r, v) in enumerate(rows[a]):
            fv = rf_rows[a][(sh + sigma * k) % g]
            if is_r and v not in rho:
                rho[v] = fv
    if len(rho) != ring:
        return None
    for a in range(m):
        g, sh = deg[a], shifts[a]
        for k, (is_r, v) in enumerate(rows[a]):
            fv = rf_rows[a][(sh + sigma * k) % g]
            if not is_r:
                if fv != phi[v]:
                    return None
            else:
                if fv in phi_set or rho[v] != fv:
                    return None

    reqs = []
    for a in range(m):
        hv, g = phi[a], deg[a]
        if 1 + d <= hv < 1 + 2 * d:
            reqs.append((100 + (hv - 1 - d), g))
        elif 1 + 2 * d <= hv < 1 + 5 * d:
            reqs.append((200 + (hv - 1 - 2 * d), g))
    return tuple(sorted(set(reqs)))


def build_2ball_anchor_index(cfgs):
    """Indexes (cid, a0, sh0, sigma, req_d, spoke_reqs) by 1-ring 3-gram (L_prev, L_cur, L_next)."""
    rev_slot = {}
    for cid, _, m, deg, rows in cfgs:
        for u in range(m):
            for k, (is_r, b) in enumerate(rows[u]):
                if not is_r:
                    rev_slot[(cid, u, b)] = k

    buckets = defaultdict(list)
    for cid, _, m, deg, rows in cfgs:
        # Case A: vertex c0 maps to center 0 (deg[c0] == d), first interior neighbor b0 maps to 1+i
        for c0 in range(m):
            d0 = deg[c0]
            if not (5 <= d0 <= 14):
                continue
            k_c0 = next((k for k in range(d0) if not rows[c0][k][0]), None)
            if k_c0 is None:
                continue
            b0 = rows[c0][k_c0][1]
            gb = deg[b0]
            if not (5 <= gb <= 8):
                continue
            kb = rev_slot[(cid, b0, c0)]
            for sigma in (-1, 1):
                sh_b = (-sigma * kb) % gb
                # Every interior neighbor rows[c0][(k_c0 + off) % d0] maps to 1 + (i + sigma * off) % d0
                spoke_reqs = []
                valid_a = True
                for off in range(1, d0):
                    ir_n, bn = rows[c0][(k_c0 + off) % d0]
                    if not ir_n:
                        if not (5 <= deg[bn] <= 8):
                            valid_a = False
                            break
                        spoke_reqs.append(((sigma * off) % d0, deg[bn]))
                if not valid_a:
                    continue
                req_map = dict(spoke_reqs)
                Lps = [req_map[d0 - 1]] if (d0 - 1) in req_map else range(5, 10)
                Lns = [req_map[1]] if 1 in req_map else range(5, 10)
                extra = tuple((off, dg) for off, dg in spoke_reqs if off not in (1, d0 - 1))
                for Lp in Lps:
                    for Ln in Lns:
                        buckets[(Lp, gb, Ln)].append((cid, b0, sh_b, sigma, d0, extra))

        # Case B: 0 is ring vertex t0 of cfg; pick unique first interior vertex a0 adjacent to R(t0)
        ring = cfgs[cid][1]
        for t0 in range(ring):
            adj_t0 = [(a, k) for a in range(m) for k in range(deg[a]) if rows[a][k] == (True, t0)]
            if not adj_t0:
                continue
            a0, k0 = adj_t0[0]
            g0 = deg[a0]
            if not (5 <= g0 <= 8):
                continue
            for sigma in (-1, 1):
                sh0 = (-sigma * k0) % g0
                kp = (k0 + sigma) % g0
                kn = (k0 - sigma) % g0
                irp, bp = rows[a0][kp]
                irn, bn = rows[a0][kn]
                if not irp and not (5 <= deg[bp] <= 8):
                    continue
                if not irn and not (5 <= deg[bn] <= 8):
                    continue
                # Walk consecutive 1-ring spokes touching R(t0) in both directions
                extra_b = []
                valid_b = True
                # Walk +1 direction (slot g-1 -> 1 + (i + step) % d)
                u_cur, k_zero = a0, k0
                for step in range(1, m):
                    gu = deg[u_cur]
                    ir_nxt, b_nxt = rows[u_cur][(k_zero - sigma) % gu]
                    if ir_nxt:
                        break
                    if not (5 <= deg[b_nxt] <= 8):
                        valid_b = False
                        break
                    kb_prev = rev_slot[(cid, b_nxt, u_cur)]
                    # In rfRow(1 + i + step), `u_cur` is at slot 1, so slot 0 (`0`) is at `(kb_prev - sigma) % deg[b_nxt]`
                    k_zero = (kb_prev - sigma) % deg[b_nxt]
                    if not rows[b_nxt][k_zero][0]:
                        valid_b = False
                        break
                    if step >= 2:
                        extra_b.append((step, deg[b_nxt]))
                    u_cur = b_nxt
                # Walk -1 direction (slot 1 -> 1 + (i - step) % d)
                u_cur, k_zero = a0, k0
                for step in range(1, m):
                    gu = deg[u_cur]
                    ir_prv, b_prv = rows[u_cur][(k_zero + sigma) % gu]
                    if ir_prv:
                        break
                    if not (5 <= deg[b_prv] <= 8):
                        valid_b = False
                        break
                    kb_nxt = rev_slot[(cid, b_prv, u_cur)]
                    # In rfRow(1 + i - step), `u_cur` is at slot deg-1, so slot 0 (`0`) is at `(kb_nxt + sigma) % deg[b_prv]`
                    k_zero = (kb_nxt + sigma) % deg[b_prv]
                    if not rows[b_prv][k_zero][0]:
                        valid_b = False
                        break
                    if step >= 2:
                        extra_b.append((-step, deg[b_prv]))
                    u_cur = b_prv
                if not valid_b:
                    continue
                Lps = range(5, 10) if irp else [deg[bp]]
                Lns = range(5, 10) if irn else [deg[bn]]
                extra_t = tuple(extra_b)
                for Lp in Lps:
                    for Ln in Lns:
                        buckets[(Lp, g0, Ln)].append((cid, a0, sh0, sigma, 0, extra_t))
    return buckets, rev_slot


def find_2ball_embs(d: int, link: List[int], cfgs, buckets, rev_slot, plus_l=None, minus_l=None):
    Z = build_Z(d, link)
    M = len(Z)
    z_idx = {v: idx for idx, v in enumerate(Z)}

    row_memo: Dict[Tuple[int, int], Optional[List[int]]] = {}

    def base_row(hv: int, g: int):
        key = (hv, g)
        if key in row_memo:
            return row_memo[key]
        res = _base_row_raw(hv, g)
        row_memo[key] = res
        return res

    def _base_row_raw(hv: int, g: int):
        if hv == 0:
            return [1 + i for i in range(d)] if d == g else None
        if 1 <= hv <= d:
            i = hv - 1
            L = link[i]
            if L <= 8 and L == g:
                return (
                    [0, 1 + (i + d - 1) % d, 1 + d + (i + d - 1) % d]
                    + [1 + 2 * d + 3 * i + j0 for j0 in range(L - 5)]
                    + [1 + d + i, 1 + (i + 1) % d]
                )
            return None
        if 1 + d <= hv < 1 + 2 * d:
            if 5 <= g <= 8 and hv in z_idx:
                i = hv - 1 - d
                t = z_idx[hv]
                return [Z[(t + 1) % M], 1 + (i + 1) % d, 1 + i, Z[(t - 1) % M]] + [2000] * (g - 4)
            return None
        if 1 + 2 * d <= hv < 1 + 5 * d:
            if 5 <= g <= 8 and hv in z_idx:
                q = hv - 1 - 2 * d
                i, j = q // 3, (q % 3) + 1
                if link[i] >= 9 and j == 2:
                    return None
                t = z_idx[hv]
                return [Z[(t + 1) % M], 1 + i, Z[(t - 1) % M]] + [2000] * (g - 3)
            return None
        return None

    var_set = (
        {vc for _, cs in (plus_l + (minus_l or [])) for vc, _ in cs}
        if plus_l is not None
        else None
    )
    seen_reqs = set()
    min_sets: List[set] = []
    out = []
    for i in range(d):
        Lc = link[i]
        if Lc > 8:
            continue
        Lp, Ln = link[(i - 1) % d], link[(i + 1) % d]
        hv0 = 1 + i
        for cid, a0, sh0, sigma, req_d, extra_reqs in buckets[(Lp, Lc, Ln)]:
            if req_d != 0 and req_d != d:
                continue
            if extra_reqs and not all(link[(i + off) % d] == dg for off, dg in extra_reqs):
                continue
            cfg = cfgs[cid]
            _, _, m, deg, rows = cfg
            phi = [-1] * m
            shifts = [-1] * m
            phi[a0] = hv0
            shifts[a0] = sh0
            used = {hv0}
            q = [a0]
            ok = True
            head = 0
            while head < len(q):
                u = q[head]
                head += 1
                gu, shu, hvu = deg[u], shifts[u], phi[u]
                rfa = base_row(hvu, gu)
                if rfa is None:
                    ok = False
                    break
                for k, (is_r, b) in enumerate(rows[u]):
                    if is_r:
                        continue
                    fv = rfa[(shu + sigma * k) % gu]
                    if fv >= 2000:
                        ok = False
                        break
                    if req_d == 0 and fv == 0:
                        ok = False
                        break
                    if phi[b] == -1:
                        if fv in used:
                            ok = False
                            break
                        rfb = base_row(fv, deg[b])
                        if rfb is None or hvu not in rfb:
                            ok = False
                            break
                        slot_b = rfb.index(hvu)
                        kb = rev_slot[(cid, b, u)]
                        shifts[b] = (slot_b - sigma * kb) % deg[b]
                        phi[b] = fv
                        used.add(fv)
                        q.append(b)
                    elif phi[b] != fv:
                        ok = False
                        break
                if not ok:
                    break
            if ok and len(q) == m:
                pt, st = tuple(phi), tuple(shifts)
                rq = verify_emb_pure(d, link, cfg, pt, sigma, st, Z=Z, z_idx=z_idx)
                if rq is not None and rq not in seen_reqs:
                    if var_set is not None and not all(v in var_set for v, _ in rq):
                        continue
                    rq_s = set(rq)
                    if any(s0 <= rq_s for s0 in min_sets):
                        continue
                    seen_reqs.add(rq)
                    # Evict any strict supersets of rq_s so minimal witnesses stay compact (<= 128)
                    if any(rq_s < s0 for s0 in min_sets):
                        keep = [idx for idx, s0 in enumerate(min_sets) if not (rq_s < s0)]
                        min_sets = [min_sets[idx] for idx in keep]
                        out = [out[idx] for idx in keep]
                    min_sets.append(rq_s)
                    out.append((cid, pt, sigma, st, rq))
        if plus_l is not None and out:
            cand = out if len(out) <= 128 else select_bnb_witness_subset(d, plus_l, minus_l, out)
            if cand is not None and verify_word_bnb(d, plus_l, minus_l, [e[4] for e in cand]):
                return cand
    if plus_l is not None and len(out) > 128:
        cand = select_bnb_witness_subset(d, plus_l, minus_l, out)
        if cand is not None:
            return cand
    return out[:128]


# ==============================================================================
# 4. Symbolic Rule-Sum Builder & Register-Bitmask Branch-and-Bound Verifier
# ==============================================================================

def npriv(L: int) -> int:
    return 0 if L == 5 else (3 if L >= 9 else L - 5)


def _make_sym_fitter(d: int, link: List[int]):
    assert len(link) == d
    r2_base = [0] * (d + 1)
    for u in range(d):
        r2_base[u + 1] = r2_base[u] + npriv(link[u]) + 1

    def sym_spoke(is_out: bool, i: int, sj: int):
        if is_out:
            return ("c", link[(i + sj) % d])
        L = link[i]
        im1, ip1 = (i - 1) % d, (i + 1) % d
        if sj == 0:
            return ("c", min(d, 9))
        if sj == 1:
            return ("c", link[im1])
        if sj == L - 1:
            return ("c", link[ip1])
        if sj == 2:
            return ("v", 100 + im1)
        if sj == L - 2:
            return ("v", 100 + i)
        return ("v", 200 + 3 * i + (sj - 3))

    def sym_hat(is_out: bool, i: int, sj: int):
        if is_out:
            k = (i + sj) % d
            return ("v", 100 + (k - 1) % d)
        L = link[i]
        im1, im2, ip1, ip2 = (i - 1) % d, (i - 2) % d, (i + 1) % d, (i + 2) % d
        if sj == 0:
            return ("c", link[ip2])
        if sj == 1:
            return ("c", link[im2])
        if sj == L - 1:
            return ("v", 100 + ip1 if link[ip1] == 5 else 200 + 3 * ip1)
        if sj == 2:
            return ("v", 100 + im2 if link[im1] == 5 else 200 + 3 * im1 + (npriv(link[im1]) - 1))
        return ("v", 300 + r2_base[i] + (sj - 3))

    def sym_fan(is_out: bool, i: int, sj: int, nf: int, fi: int):
        if is_out:
            k = (i + sj) % d
            Lk = link[k]
            return ("v", 200 + 3 * k + fi) if (6 <= Lk <= 8 and fi < Lk - 5) else ("x", 0)
        L = link[i]
        im1, im2, ip1 = (i - 1) % d, (i - 2) % d, (i + 1) % d
        m_r2 = r2_base[d]
        if sj == 0:
            return ("c", link[(i + 3 + fi) % d]) if (6 <= d <= 8 and fi < d - 5) else ("x", 0)
        if sj == 1:
            Lm1 = link[im1]
            if 6 <= Lm1 <= 8 and fi < Lm1 - 5:
                return ("v", 100 + im2 if fi == 0 else 200 + 3 * im1 + (fi - 1))
            return ("x", 0)
        if sj == L - 1:
            Lp1 = link[ip1]
            if 6 <= Lp1 <= 8 and fi < Lp1 - 5:
                return ("v", 200 + 3 * ip1 + (fi + 1) if fi + 1 < Lp1 - 5 else 100 + ip1)
            return ("x", 0)
        if sj == 2:
            mc = r2_base[i]
            mp = (mc + m_r2 - 1) % m_r2
            return ("v", 300 + mp if fi == 0 else 400 + 3 * mc + (fi - 1))
        if sj == L - 2:
            mc = r2_base[ip1]
            return ("v", 400 + 3 * mc + fi if fi + 1 < nf else 300 + mc)
        mc = r2_base[i] + (sj - 2)
        return ("v", 400 + 3 * mc + fi)

    def fit_rule(is_out: bool, i: int, rule):
        nU, w, su = rule
        if w == 0 or len(su) != nU:
            return None
        if is_out and not (5 <= d <= 8 and nU == d):
            return None
        if not is_out and not (link[i] <= 8 and nU == link[i]):
            return None
        conds: Dict[int, Tuple[int, int]] = {}

        def add_test(sd, r):
            if r == (5, 9):
                return True
            kind, val = sd
            if kind == "x":
                return False
            if kind == "c":
                return r[0] <= val <= r[1]
            prev = conds.get(val, (5, 9))
            nlo, nhi = max(prev[0], r[0]), min(prev[1], r[1])
            if nlo > nhi:
                return False
            conds[val] = (nlo, nhi)
            return True

        for j in range(nU):
            sj = (nU - 2 + j) % nU
            sp, hat, fans = su[j]
            if not add_test(sym_spoke(is_out, i, sj), sp):
                return None
            if not add_test(sym_hat(is_out, i, sj), hat):
                return None
            if not all(rf == (5, 9) for rf in fans):
                if not (sp[0] == sp[1] and 6 <= sp[0] <= 8 and len(fans) == sp[0] - 5):
                    return None
                for fi, rf in enumerate(fans):
                    if not add_test(sym_fan(is_out, i, sj, len(fans), fi), rf):
                        return None
        return (w, tuple(sorted(conds.items())))

    return fit_rule


def build_in_sector(rules, d: int, link: List[int], i: int):
    """Exact 1-for-1 Python equivalent of `DischargingPure.buildInSectorPure d link i ps`."""
    fit_rule = _make_sym_fitter(d, link)
    plus_s, minus_s = [], []
    if link[i] <= 8:
        for r in rules:
            res = fit_rule(False, i, r)
            if res is not None:
                w, cs = res
                if w > 0:
                    plus_s.append((w, cs))
                else:
                    minus_s.append((-w, cs))
    return plus_s, minus_s


def build_ub(rules, d: int, link: List[int]):
    fit_rule = _make_sym_fitter(d, link)
    plus_l, minus_l = [], []
    for i in range(d):
        if 5 <= d <= 8:
            for r in rules:
                res = fit_rule(True, i, r)
                if res is not None:
                    w, cs = res
                    if w > 0:
                        minus_l.append((w, cs))
                    else:
                        plus_l.append((-w, cs))
        if link[i] <= 8:
            for r in rules:
                res = fit_rule(False, i, r)
                if res is not None:
                    w, cs = res
                    if w > 0:
                        plus_l.append((w, cs))
                    else:
                        minus_l.append((-w, cs))
    return plus_l, minus_l


def eval_exact_sector_maxsat(plus_s, minus_s) -> int:
    """
    Exact 1-for-1 Python equivalent of `DischargingPure.evalMaxsatChecked`:
    Evaluates `max_{alpha in [5..9]^nv} (sum_{plus firing} w - sum_{minus firing} w)`.
    """
    assert len(plus_s) <= 256 and len(minus_s) <= 64
    allc = plus_s + minus_s
    if not allc:
        return 0
    names = sorted({vc for _, cs in allc for vc, _ in cs})
    nv = len(names)
    var_pos = {vc: k for k, vc in enumerate(names)}
    nP, nM = len(plus_s), len(minus_s)
    w_plus = [w for w, _ in plus_s]
    w_minus = [w for w, _ in minus_s]
    init_p = sum(w_plus)
    init_sure_m = sum(w for w, cs in minus_s if not cs)
    if nv == 0:
        return init_p - init_sure_m

    kill_p, keep_p, keep_m, finish_m = [], [], [], [0] * nv
    init_alive_m = 0
    for t, (_, cs) in enumerate(minus_s):
        if cs:
            init_alive_m |= 1 << t
            finish_m[max(var_pos[v] for v, _ in cs)] |= 1 << t

    for vc in names:
        # Compress [5, 6, 7, 8, 9] into exact clause-truth equivalence representatives
        ts = [(lo, hi) for _, cs in allc for v, (lo, hi) in cs if v == vc]
        seen_pats = set()
        reps = []
        for val in (5, 6, 7, 8, 9):
            pat = tuple(lo <= val <= hi for lo, hi in ts)
            if pat not in seen_pats:
                seen_pats.add(pat)
                reps.append(val)
        dp_row, kp_row, km_row = [], [], []
        for val in reps:
            kl = 0
            for t, (_, cs) in enumerate(plus_s):
                if any(v == vc and not (lo <= val <= hi) for v, (lo, hi) in cs):
                    kl |= 1 << t
            dp_row.append(kl)
            kp_row.append(((1 << nP) - 1) ^ kl)
            km = 0
            for t, (_, cs) in enumerate(minus_s):
                if cs and not any(v == vc and not (lo <= val <= hi) for v, (lo, hi) in cs):
                    km |= 1 << t
            km_row.append(km)
        kill_p.append(dp_row)
        keep_p.append(kp_row)
        keep_m.append(km_row)

    def sum_bits(mask: int, ws: List[int]) -> int:
        s = 0
        while mask:
            lsb = mask & -mask
            s += ws[lsb.bit_length() - 1]
            mask ^= lsb
        return s

    best = -10**9

    def search(k: int, cur_p: int, cur_m: int, alive_p: int, alive_m: int):
        nonlocal best
        if cur_p - cur_m <= best:
            return
        if k == nv:
            best = cur_p - cur_m
            return
        row_kl, row_kp, row_km, fin_m = kill_p[k], keep_p[k], keep_m[k], finish_m[k]
        for b in range(len(row_kl)):
            dead_p = alive_p & row_kl[b]
            np = cur_p - sum_bits(dead_p, w_plus)
            nap = alive_p & row_kp[b]
            nam = alive_m & row_km[b]
            nm = cur_m + sum_bits(nam & fin_m, w_minus)
            search(k + 1, np, nm, nap, nam)

    search(0, init_p, init_sure_m, (1 << nP) - 1, init_alive_m)
    return 0 if best == -10**9 else best


def verify_high_degree_tail(rules) -> None:
    """
    1-for-1 Python equivalent of `DischargingSoundness.checkKarpAt`:
    Across all 5^5 = 3,125 5-grams `(a, b, c, dd, e)` in `{0..4}^5` around a hub of degree >= 10
    (represented at `d = 10`, spoke `i = 2` having clamped degree `c + 5`), verifies that the
    exact max-SAT incoming transfer on spoke `i = 2` is bounded by `cp3gram_formula(b, c, dd) <= 6`.
    """
    for a in range(5):
        for b in range(5):
            for c in range(5):
                for dd in range(5):
                    for e in range(5):
                        cp = cp3gram_formula(b, c, dd)
                        assert 0 <= cp <= 6, f"cp3gram out of range [0..6]: {cp}"
                        if c + 5 <= 8:
                            link10 = [a + 5, b + 5, c + 5, dd + 5, e + 5, 9, 9, 9, 9, 9]
                            plus_s2, minus_s2 = build_in_sector(rules, 10, link10, 2)
                            exact_max_in = eval_exact_sector_maxsat(plus_s2, minus_s2)
                            assert exact_max_in <= cp <= 6, (
                                f"5-gram {(a, b, c, dd, e)}: exact_max_in={exact_max_in} > cp={cp}"
                            )


def site_key(c: int):
    if c < 200:
        return (c - 100, 0, 0)
    if c < 300:
        return ((c - 200) // 3, 1, (c - 200) % 3)
    if c < 400:
        return (1000 + (c - 300), 2, 0)
    return (2000 + (c - 400) // 3, 3, (c - 400) % 3)


def _run_word_bnb_core(
    d: int, plus_l, minus_l, req_list: List[Tuple[Tuple[int, int], ...]]
) -> Tuple[bool, List[int]]:
    assert len(plus_l) <= 256, f"Too many plus clauses: {len(plus_l)} > 256"
    assert len(minus_l) <= 64, f"Too many minus clauses: {len(minus_l)} > 64"
    base = 10 * (6 - d)
    init_p = sum(w for w, _ in plus_l)
    init_m = sum(w for w, cs in minus_l if not cs)
    if base + init_p - init_m <= 0:
        return True, []

    allc = plus_l + minus_l
    vars_sorted = sorted({vc for _, cs in allc for vc, _ in cs}, key=site_key)
    var_pos = {vc: k for k, vc in enumerate(vars_sorted)}
    nv = len(vars_sorted)

    plus_by_v: List[List[Tuple[int, int, int]]] = [[] for _ in range(nv)]
    for t, (_, cs) in enumerate(plus_l):
        bit_t = 1 << t
        for v, (lo, hi) in cs:
            plus_by_v[var_pos[v]].append((bit_t, lo, hi))

    minus_by_v: List[List[Tuple[int, int, int]]] = [[] for _ in range(nv)]
    init_alive_m = 0
    finish_m = [0] * nv
    for t, (_, cs) in enumerate(minus_l):
        if cs:
            bit_t = 1 << t
            init_alive_m |= bit_t
            max_k = 0
            for v, (lo, hi) in cs:
                kv = var_pos[v]
                if kv > max_k:
                    max_k = kv
                minus_by_v[kv].append((bit_t, lo, hi))
            finish_m[max_k] |= bit_t

    classes = []
    for k in range(nv):
        ts = [(lo, hi) for _, lo, hi in plus_by_v[k]] + [(lo, hi) for _, lo, hi in minus_by_v[k]]
        p9 = tuple(lo <= 9 <= hi for lo, hi in ts)
        pats = {x: tuple(lo <= x <= hi for lo, hi in ts) for x in (5, 6, 7, 8)}
        c9 = tuple([x for x in (5, 6, 7, 8) if pats[x] == p9] + [9])
        singles = [(x,) for x in (5, 6, 7, 8) if pats[x] != p9]
        classes.append([c9] + singles)

    w_plus = [w for w, _ in plus_l]
    w_minus = [w for w, _ in minus_l]
    nP = len(plus_l)
    all_p_mask = (1 << nP) - 1
    all_m_mask = init_alive_m

    kill_p, keep_p, keep_m = [], [], []
    for k in range(nv):
        kp_row, dp_row, km_row = [], [], []
        pbv = plus_by_v[k]
        mbv = minus_by_v[k]
        for S in classes[k]:
            rep = S[0]
            kl = 0
            for bit_t, lo, hi in pbv:
                if not (lo <= rep <= hi):
                    kl |= bit_t
            dp_row.append(kl)
            kp_row.append(all_p_mask ^ kl)
            dead_m = 0
            for bit_t, lo, hi in mbv:
                if not (lo <= rep <= hi):
                    dead_m |= bit_t
            km_row.append(all_m_mask ^ dead_m)
        kill_p.append(dp_row)
        keep_p.append(kp_row)
        keep_m.append(km_row)

    valid_idx_reqs = [(idx, rq) for idx, rq in enumerate(req_list) if all(v in var_pos for v, _ in rq)]
    valid_reqs = [rq for _, rq in valid_idx_reqs]
    nR = len(valid_reqs)
    all_r_mask = (1 << nR) - 1
    ready_r = [0] * (nv + 1)
    req_by_v: List[List[Tuple[int, int]]] = [[] for _ in range(nv)]
    for r, rq in enumerate(valid_reqs):
        bit_r = 1 << r
        max_dep = 0
        for v, req_val in rq:
            kv = var_pos[v]
            if kv + 1 > max_dep:
                max_dep = kv + 1
            req_by_v[kv].append((bit_r, req_val))
        for dep in range(max_dep, nv + 1):
            ready_r[dep] |= bit_r

    keep_r = []
    for k in range(nv):
        kr_row = []
        rbv = req_by_v[k]
        for S in classes[k]:
            is_single = len(S) == 1
            s0 = S[0]
            dead_r = 0
            for bit_r, req_val in rbv:
                if not (is_single and s0 == req_val):
                    dead_r |= bit_r
            kr_row.append(all_r_mask ^ dead_r)
        keep_r.append(kr_row)

    def sum_bits(mask: int, ws: List[int]) -> int:
        s = 0
        while mask:
            lsb = mask & -mask
            s += ws[lsb.bit_length() - 1]
            mask ^= lsb
        return s

    used_mask = 0

    def dfs(dep: int, cur_p: int, cur_m: int, ap: int, am: int, ar: int) -> bool:
        nonlocal used_mask
        if base + cur_p - cur_m <= 0:
            return True
        hit = ar & ready_r[dep]
        if hit:
            if not (hit & used_mask):
                used_mask |= hit & -hit
            return True
        if dep == nv:
            return False
        for b in range(len(classes[dep])):
            dead_p = ap & kill_p[dep][b]
            np = cur_p - sum_bits(dead_p, w_plus)
            nap = ap & keep_p[dep][b]
            nam = am & keep_m[dep][b]
            nm = cur_m + sum_bits(nam & finish_m[dep], w_minus)
            nar = ar & keep_r[dep][b]
            if not dfs(dep + 1, np, nm, nap, nam, nar):
                return False
        return True

    ok = dfs(0, init_p, init_m, (1 << nP) - 1, init_alive_m, (1 << nR) - 1)
    used_orig_idxs = [valid_idx_reqs[r][0] for r in range(nR) if (used_mask >> r) & 1]
    return ok, used_orig_idxs


def select_bnb_witness_subset(d: int, plus_l, minus_l, embs):
    ok, used_idxs = _run_word_bnb_core(d, plus_l, minus_l, [e[4] for e in embs])
    if not ok or len(used_idxs) > 128:
        return None
    return [embs[idx] for idx in used_idxs]


def verify_word_bnb(d: int, plus_l, minus_l, req_list: List[Tuple[Tuple[int, int], ...]]) -> bool:
    assert len(req_list) <= 128, f"Too many embeddings: {len(req_list)} > 128"
    assert len(plus_l) <= 256, f"Too many plus clauses: {len(plus_l)} > 256"
    assert len(minus_l) <= 64, f"Too many minus clauses: {len(minus_l)} > 64"
    ok, _ = _run_word_bnb_core(d, plus_l, minus_l, req_list)
    return ok


def gen_expected_words(d: int) -> List[List[int]]:
    def is_canon(L: List[int]) -> bool:
        t = tuple(L)
        n = len(t)
        for s in range(n):
            r = tuple(t[(s + j) % n] for j in range(n))
            if r < t:
                return False
            mr = tuple(t[(s - j) % n] for j in range(n))
            if mr < t:
                return False
        return True

    if d <= 8:
        out: List[List[int]] = []

        def go_small(rem: int, pref: List[int]):
            if rem == 0:
                if is_canon(pref):
                    out.append(pref)
                return
            lo = pref[0] if pref else 5
            for v in range(lo, 10):
                go_small(rem - 1, pref + [v])

        go_small(d, [])
        return out

    emax_c = {5: 6, 6: 6, 7: 6, 8: 4, 9: 0}
    out_hi: List[List[int]] = []

    def partial_bound(pref: List[int]) -> int:
        k = len(pref)
        s = 10 * (6 - d)
        for i in range(d):
            if 1 <= i and i + 1 < k:
                s += cp3gram_formula(pref[i - 1] - 5, pref[i] - 5, pref[i + 1] - 5)
            elif i < k:
                s += emax_c[pref[i]]
            else:
                s += 6
        return s

    def go_hi(rem: int, pref: List[int]):
        if rem == 0:
            cyc = 10 * (6 - d) + sum(
                cp3gram_formula(pref[(i - 1) % d] - 5, pref[i] - 5, pref[(i + 1) % d] - 5)
                for i in range(d)
            )
            if cyc > 0 and is_canon(pref):
                out_hi.append(pref)
            return
        lo = pref[0] if pref else 5
        for v in range(lo, 10):
            p2 = pref + [v]
            if partial_bound(p2) > 0:
                go_hi(rem - 1, p2)

    go_hi(d, [])
    return out_hi


# ==============================================================================
# 5. Pure-Kernel `Damped*` Shard Cross-Verifier & CLI Entrypoint
# ==============================================================================

def _parse_b2node(s: str, pos: int = 0):
    n = len(s)
    while pos < n and s[pos].isspace():
        pos += 1
    if s.startswith(".Z", pos):
        return ("Z",), pos + 2
    assert s[pos] == "(", f"Expected '(' in B2Node at {pos}"
    pos += 1
    while pos < n and s[pos].isspace():
        pos += 1
    if s.startswith(".E ", pos):
        pos += 3
        m = re.match(r"\s*(\d+)\s*\)", s[pos:])
        assert m is not None
        return ("E", int(m.group(1))), pos + m.end()
    if s.startswith(".C ", pos):
        pos += 3
        m = re.match(r"\s*(\d+)\s+(true|false)\s*\)", s[pos:])
        assert m is not None
        return ("C", int(m.group(1)), m.group(2) == "true"), pos + m.end()
    if s.startswith(".G ", pos):
        pos += 3
        m = re.match(r"\s*(\d+)\s+(\d+)\s+(true|false)\s*\)", s[pos:])
        assert m is not None
        return ("G", int(m.group(1)), int(m.group(2)), m.group(3) == "true"), pos + m.end()
    if s.startswith(".S ", pos):
        pos += 3
        m = re.match(r"\s*(\d+)\s+(\d+)\s*", s[pos:])
        assert m is not None
        x, mid = int(m.group(1)), int(m.group(2))
        pos += m.end()
        lo, pos = _parse_b2node(s, pos)
        hi, pos = _parse_b2node(s, pos)
        while pos < n and s[pos].isspace():
            pos += 1
        assert s[pos] == ")", f"Expected ')' in B2Node at {pos}"
        return ("S", x, mid, lo, hi), pos + 1
    raise ValueError(f"Unknown B2Node token at {pos}: {s[pos:pos + 24]}")


def _norm_cond_iv(raw):
    if not raw:
        return []
    sr = []
    for c in reversed(raw):
        placed = False
        for idx, x in enumerate(sr):
            if c[0] <= x[0]:
                sr.insert(idx, c)
                placed = True
                break
        if not placed:
            sr.append(c)
    out = []
    cur = sr[0]
    for k2, lo2, hi2 in sr[1:]:
        k1, lo1, hi1 = cur
        if k1 == k2:
            lo, hi = max(lo1, lo2), min(hi1, hi2)
            if hi < lo:
                return None
            cur = (k1, lo, hi)
        else:
            if hi1 < lo1:
                return None
            out.append(cur)
            cur = (k2, lo2, hi2)
    if cur[2] < cur[1]:
        return None
    out.append(cur)
    return out


def _compile_out_rules_damped(d: int, rules):
    if not (5 <= d <= 8):
        return []
    out = []
    for nU, w, subs in rules:
        if nU != d or w <= 0 or len(subs) != d:
            continue
        for i in range(d):
            raw = []
            ok = True
            for j, (sp, hat, fans) in enumerate(subs):
                sj = (d - 2 + j) % d
                k = (i + sj) % d
                c = []
                if sp != (5, 9):
                    c.append((k, sp[0], sp[1]))
                if hat != (5, 9):
                    c.insert(0, (d + (k + d - 1) % d, hat[0], hat[1]))
                if not all(rf == (5, 9) for rf in fans):
                    if sp[0] == sp[1] and 6 <= sp[0] <= 8 and len(fans) == sp[0] - 5:
                        c2 = [(k, sp[0], sp[0])] + c
                        for fi, rf in enumerate(fans):
                            if rf != (5, 9):
                                c2.insert(0, (2 * d + 3 * k + fi, rf[0], rf[1]))
                        c = c2
                    else:
                        ok = False
                        break
                raw.extend(c)
            if ok:
                cs = _norm_cond_iv(raw)
                if cs is not None:
                    out.append((w, cs))
    return out


def _compile_in_at_deg_damped(d: int, i: int, target_deg: int, rule):
    L, w, subs = rule
    if L != target_deg or L > 8 or len(subs) != L or w <= 0:
        return None
    need_prev_fan = any(((L - 2 + j) % L) == 1 and not all(rf == (5, 9) for rf in subs[j][2]) for j in range(L))
    need_prev_hat = any(((L - 2 + j) % L) == 2 and subs[j][1] != (5, 9) for j in range(L))
    need_next_fan = any(((L - 2 + j) % L) == L - 1 and not all(rf == (5, 9) for rf in subs[j][2]) for j in range(L))
    need_next_hat = any(((L - 2 + j) % L) == L - 1 and subs[j][1] != (5, 9) for j in range(L))
    cases_prev = (
        [(6, 6, 6), (7, 7, 7), (8, 8, 8)]
        if need_prev_fan
        else [(5, 5, 5), (6, 6, 6), (7, 7, 7), (8, 9, 8)]
        if need_prev_hat
        else [None]
    )
    cases_next = (
        [(6, 6, 6), (7, 7, 7), (8, 8, 8)]
        if need_next_fan
        else [(5, 5, 5), (6, 9, 6)]
        if need_next_hat
        else [None]
    )
    im1, im2, ip1, ip2 = (i - 1) % d, (i - 2) % d, (i + 1) % d, (i + 2) % d
    d_clamp = min(d, 9)
    brs = []
    for cp in cases_prev:
        for cn in cases_next:
            acc = [(i, L, L)]
            if cp is not None:
                acc = [(im1, cp[0], cp[1])] + acc
            if cn is not None:
                acc = [(ip1, cn[0], cn[1])] + acc
            ok = True
            for j, (sp, hat, fans) in enumerate(subs):
                sj = (L - 2 + j) % L
                if sp != (5, 9):
                    if sj == 0:
                        if not (sp[0] <= d_clamp <= sp[1]):
                            ok = False
                            break
                    elif sj == 1:
                        acc = [(im1, sp[0], sp[1])] + acc
                    elif sj == L - 1:
                        acc = [(ip1, sp[0], sp[1])] + acc
                    elif sj == 2:
                        acc = [(d + im1, sp[0], sp[1])] + acc
                    elif sj == L - 2:
                        acc = [(d + i, sp[0], sp[1])] + acc
                    else:
                        acc = [(2 * d + 3 * i + (sj - 3), sp[0], sp[1])] + acc
                if hat != (5, 9):
                    if sj == 0:
                        acc = [(ip2, hat[0], hat[1])] + acc
                    elif sj == 1:
                        acc = [(im2, hat[0], hat[1])] + acc
                    elif sj == L - 1:
                        if cn is None:
                            ok = False
                            break
                        tgt = (d + ip1) if cn[2] == 5 else (2 * d + 3 * ip1)
                        acc = [(tgt, hat[0], hat[1])] + acc
                    elif sj == 2:
                        if cp is None:
                            ok = False
                            break
                        tgt = (d + im2) if cp[2] == 5 else (2 * d + 3 * im1 + (cp[2] - 6))
                        acc = [(tgt, hat[0], hat[1])] + acc
                    else:
                        ok = False
                        break
                if not all(rf == (5, 9) for rf in fans):
                    if not (sp[0] == sp[1] and 6 <= sp[0] <= 8 and len(fans) == sp[0] - 5):
                        ok = False
                        break
                    for fi, rf in enumerate(fans):
                        if sj == 0:
                            if not (6 <= d <= 8 and fi < d - 5):
                                ok = False
                                break
                            if rf != (5, 9):
                                acc = [((i + 3 + fi) % d, rf[0], rf[1])] + acc
                        elif sj == 1:
                            if cp is None or not (cp[0] == cp[1] and 6 <= cp[2] <= 8 and fi < cp[2] - 5):
                                ok = False
                                break
                            tgt = (d + im2) if fi == 0 else (2 * d + 3 * im1 + (fi - 1))
                            if rf != (5, 9):
                                acc = [(tgt, rf[0], rf[1])] + acc
                        elif sj == L - 1:
                            if cn is None or not (cn[0] == cn[1] and 6 <= cn[2] <= 8 and fi < cn[2] - 5):
                                ok = False
                                break
                            tgt = (2 * d + 3 * ip1 + (fi + 1)) if (fi + 1 < cn[2] - 5) else (d + ip1)
                            if rf != (5, 9):
                                acc = [(tgt, rf[0], rf[1])] + acc
                        else:
                            ok = False
                            break
                    if not ok:
                        break
            if ok:
                cs = _norm_cond_iv(acc)
                if cs is not None:
                    brs.append(cs)
    return (w, brs) if brs else None


def _compile_in_buckets_damped(d: int, rules):
    return [
        tuple([x for r in rules for x in [_compile_in_at_deg_damped(d, i, td, r)] if x is not None] for td in (5, 6, 7, 8))
        for i in range(d)
    ]


def _build_mutex_cliques(rs):
    sr = []
    for r in reversed(rs):
        placed = False
        for idx, x in enumerate(sr):
            if x[0] <= r[0]:
                sr.insert(idx, r)
                placed = True
                break
        if not placed:
            sr.append(r)

    def disjoint(r1, r2):
        for cs1 in r1[1]:
            for cs2 in r2[1]:
                if not any(k1 == k2 and (hi1 < lo2 or hi2 < lo1) for k1, lo1, hi1 in cs1 for k2, lo2, hi2 in cs2):
                    return False
        return True

    clqs = []
    for r in reversed(sr):
        placed = False
        for idx, clq in enumerate(clqs):
            if all(disjoint(r, c) for c in clq):
                clqs[idx] = [r] + clq
                placed = True
                break
        if not placed:
            clqs.append([r])
    return clqs


def _narrow_conds_fast(x: int, blo: int, bhi: int, cs):
    for i, (k, clo, chi) in enumerate(cs):
        if x < k:
            return 1, cs
        if k == x:
            if blo <= chi and clo <= bhi:
                if clo <= blo and bhi <= chi:
                    return 2, cs[:i] + cs[i + 1 :]
                return 1, cs
            return 0, None
    return 1, cs


def _narrow_out_damped(x: int, blo: int, bhi: int, ao, acc: int):
    out = []
    for w, cs in ao:
        st, cs2 = _narrow_conds_fast(x, blo, bhi, cs)
        if st == 0:
            continue
        if not cs2:
            acc += w
        else:
            out.append((w, cs2))
    return out, acc


def _narrow_cliques_in_sec(x: int, blo: int, bhi: int, clqs):
    out_clqs = []
    for clq in clqs:
        nclq = []
        for r in clq:
            w, brs = r
            if len(brs) == 1 and not brs[0]:
                nclq.append(r)
            else:
                nbrs = []
                uncond = False
                for cs in brs:
                    st, cs2 = _narrow_conds_fast(x, blo, bhi, cs)
                    if st == 0:
                        continue
                    if not cs2:
                        uncond = True
                        break
                    nbrs.append(cs2)
                if uncond:
                    nclq.append((w, [[]]))
                elif nbrs:
                    nclq.append((w, nbrs))
        if nclq:
            out_clqs.append(nclq)
    return out_clqs


def _init_narrow_conds(d: int, sp, cs):
    out = []
    for idx, (k, clo, chi) in enumerate(cs):
        if k < d:
            blo, bhi = sp[k]
            if blo <= chi and clo <= bhi:
                if not (clo <= blo and bhi <= chi):
                    out.append((k, clo, chi))
            else:
                return None
        else:
            out.extend(cs[idx:])
            break
    return out


def _init_narrow_out(d: int, sp, out_rules):
    ao, acc = [], 0
    for w, cs in out_rules:
        r = _init_narrow_conds(d, sp, cs)
        if r is None:
            continue
        if not r:
            acc += w
        else:
            ao.append((w, r))
    return ao, acc


def _init_select_and_clique(d: int, sp, in_b):
    ai = []
    for (lo, hi), (r5, r6, r7, r8) in zip(sp, in_b):
        sel = []
        if lo <= 5 <= hi:
            sel.extend(r5)
        if lo <= 6 <= hi:
            sel.extend(r6)
        if lo <= 7 <= hi:
            sel.extend(r7)
        if lo <= 8 <= hi:
            sel.extend(r8)
        clqs = _build_mutex_cliques(sel)
        nclqs = []
        for clq in clqs:
            nclq = []
            for w, brs in clq:
                nbrs = []
                uncond = False
                for cs in brs:
                    r = _init_narrow_conds(d, sp, cs)
                    if r is None:
                        continue
                    if not r:
                        uncond = True
                        break
                    nbrs.append(r)
                if uncond:
                    nclq.append((w, [[]]))
                elif nbrs:
                    nclq.append((w, nbrs))
            if nclq:
                nclqs.append(nclq)
        ai.append(nclqs)
    return ai


def _check_damped_emb_item(d: int, cfgs, item) -> bool:
    cid, phi, is_pos, shs, sp, b2 = item
    if not (0 <= cid < len(cfgs)):
        return False
    _, _, _, deg, _ = cfgs[cid]
    seen_k = set()
    sp_map = {}
    for k, lo, hi in sp:
        if not (0 <= k < d and 5 <= lo <= hi <= 9 and k not in seen_k):
            return False
        seen_k.add(k)
        sp_map[k] = (lo, hi)
    for hv in phi:
        if hv == 0:
            pass
        elif 1 <= hv <= d:
            lo, hi = sp_map.get(hv - 1, (5, 9))
            if not (lo == hi and hi <= 8):
                return False
        elif 1 + d <= hv < 1 + 2 * d:
            i = hv - 1 - d
            ip1 = (i + 1) % d
            lo_i, hi_i = sp_map.get(i, (5, 9))
            lo_n, hi_n = sp_map.get(ip1, (5, 9))
            if not ((lo_i == hi_i or 8 <= lo_i) and ((lo_n == 5 and hi_n == 5) or 6 <= lo_n)):
                return False
        elif 1 + 2 * d <= hv < 1 + 5 * d:
            i, rem = divmod(hv - 1 - 2 * d, 3)
            lo_i, hi_i = sp_map.get(i, (5, 9))
            if not (lo_i == hi_i and 6 + rem <= lo_i <= 8):
                return False
        else:
            return False
    link = [sp_map.get(i, (5, 9))[0] for i in range(d)]
    rq = verify_emb_pure(d, link, cfgs[cid], tuple(phi), 1 if is_pos else -1, tuple(shs))
    if rq is None:
        return False
    b2_set = set(b2)
    for hv, g in zip(phi, deg):
        if 1 + d <= hv < 1 + 2 * d:
            if (d + (hv - 1 - d), g, g) not in b2_set:
                return False
        elif 1 + 2 * d <= hv < 1 + 5 * d:
            if (2 * d + (hv - 1 - 2 * d), g, g) not in b2_set:
                return False
    return True


def _verify_b2_node(allow_root: bool, d: int, emb_reqs, gauge_sps, sec_rel_tbl, box, out_acc: int, ao, ai, node) -> bool:
    tag = node[0]
    if tag == "Z":
        if d <= 8:
            tot_in = sum(max(w for w, _ in clq) for s in ai for clq in s)
            return (10 + tot_in <= out_acc) if d == 5 else (tot_in <= 10 * (d - 6) + out_acc)
        tot_in = 0
        for i in range(d):
            rw = sum(max(w for w, _ in clq) for clq in ai[i])
            cw = cp3gram_formula(box[(i - 1) % d][0] - 5, box[i][0] - 5, box[(i + 1) % d][0] - 5)
            tot_in += rw if rw <= cw else cw
        return tot_in <= 10 * (d - 6)
    if tag == "E":
        eid = node[1]
        if eid >= len(emb_reqs):
            return False
        return all(clo <= box[k][0] and box[k][1] <= chi for k, clo, chi in emb_reqs[eid])
    if tag == "C":
        if not allow_root:
            return False
        s, is_rev = node[1], node[2]
        if s >= d:
            return False
        for k in range(d):
            tk = ((s - k) % d) if is_rev else ((k + s) % d)
            if tk == k:
                continue
            hi_t = box[tk][1]
            lo_o = box[k][0]
            if hi_t < lo_o:
                return True
            if hi_t != lo_o:
                return False
        return False
    if tag == "G":
        if not allow_root:
            return False
        gid, rot, is_rev = node[1], node[2], node[3]
        if gid >= len(gauge_sps) or rot >= d:
            return False
        g_sp = gauge_sps[gid]
        for i0, (hlo, hhi) in enumerate(g_sp):
            tk0 = ((rot - i0) % d) if is_rev else ((i0 + rot) % d)
            b0, b1 = box[tk0]
            if not (hlo <= b0 and b1 <= hhi):
                return False
        return True
    if tag == "S":
        _, x, mid, lo_tr, hi_tr = node
        blo, bhi = box[x]
        if not (x < 5 * d and blo <= mid < bhi):
            return False
        ao1, acc1 = _narrow_out_damped(x, blo, mid, ao, out_acc)
        ao2, acc2 = _narrow_out_damped(x, mid + 1, bhi, ao, out_acc)
        rel = sec_rel_tbl[x]
        ai1 = [_narrow_cliques_in_sec(x, blo, mid, s) if rel[j] else s for j, s in enumerate(ai)]
        ai2 = [_narrow_cliques_in_sec(x, mid + 1, bhi, s) if rel[j] else s for j, s in enumerate(ai)]
        box1 = list(box)
        box1[x] = (blo, mid)
        if not _verify_b2_node(allow_root, d, emb_reqs, gauge_sps, sec_rel_tbl, box1, acc1, ao1, ai1, lo_tr):
            return False
        box2 = list(box)
        box2[x] = (mid + 1, bhi)
        return _verify_b2_node(allow_root, d, emb_reqs, gauge_sps, sec_rel_tbl, box2, acc2, ao2, ai2, hi_tr)
    return False


def verify_committed_damped_shards(rules, cfgs, count_words: bool = True) -> Tuple[int, int, int, int]:
    """
    1-for-1 cross-verifier of all 57 pure-kernel `Damped*` shards (`DampedRules05..14`,
    `DampedGauge*`, `DampedDeg05..14`) against `DampedB2Core.lean`:
      • `compileOutRules` & `compileInBuckets` from `rules66`
      • All `4,941` `EmbWildItem`s via `localSpokeSound` + `verify_emb_pure` + `b2Reqs`
      • All `6,245` shared dihedral gauge checkpoints via `checkGaugeCheckpoint` (`depth <= 1`)
      • All `10` unconstrained `[5..9]^{5d}` roots via `checkRootB2` (`439,558` leaves)
    When `count_words=True`, also enumerates all `39,235` canonical link words (`5 <= d <= 14`)
    and verifies `(tot_words, depth0_ub0_cnt, rule_only_dfs_cnt, emb_witness_cnt)`.
    """
    tot_embs = 0
    tot_gauges = 0
    tot_words = 0
    depth0_ub0_cnt = 0
    rule_only_dfs_cnt = 0
    emb_witness_cnt = 0

    for d in range(5, 15):
        rules_path = os.path.join(DISC_DIR, f"DampedRules{d:02d}.lean")
        deg_path = os.path.join(DISC_DIR, f"DampedDeg{d:02d}.lean")
        assert os.path.exists(rules_path) and os.path.exists(deg_path), f"Missing Damped shard for d={d}"

        rtxt = open(rules_path, encoding="utf-8").read().replace("true", "True").replace("false", "False")
        out_r = ast.literal_eval(re.search(r"def outR : List OutRule :=\s*(.*?)\n\ndef inB", rtxt, re.S).group(1))
        in_b = ast.literal_eval(re.search(r"def inB : List SecBuckets :=\s*(.*?)\n\ndef embs", rtxt, re.S).group(1))
        embs = ast.literal_eval(re.search(r"def embs : List EmbWildItem :=\s*(.*?)\n\ndef embT", rtxt, re.S).group(1))

        assert _compile_out_rules_damped(d, rules) == out_r, f"compileOutRules mismatch on d={d}"
        assert _compile_in_buckets_damped(d, rules) == in_b, f"compileInBuckets mismatch on d={d}"

        emb_reqs = []
        for e in embs:
            assert _check_damped_emb_item(d, cfgs, e), f"Invalid EmbWildItem in DampedRules{d:02d}: {e}"
            emb_reqs.append(sorted(e[4] + e[5], key=lambda c: c[0]))
            tot_embs += 1

        sec_rel_tbl = []
        for x in range(5 * d):
            u = x if x < d else (x - d if x < 2 * d else (x - 2 * d) // 3)
            sec_rel_tbl.append([((u - j) % d <= 2 or (u - j) % d >= d - 2) for j in range(d)])

        gfs = sorted(
            glob.glob(os.path.join(DISC_DIR, f"DampedGauge{d:02d}_*.lean")),
            key=lambda p: int(os.path.splitext(os.path.basename(p))[0].split("_")[1]),
        )
        gauge_sps = []
        b2_init = [(5, 9)] * (4 * d)
        for gf in gfs:
            gt = open(gf, encoding="utf-8").read()
            for gm in re.finditer(r"^\s*\((\[[^\]]*\]),\s*(.+)\),\s*$", gt, re.M):
                sp = ast.literal_eval(gm.group(1))
                tr, _ = _parse_b2node(gm.group(2), 0)
                assert len(sp) == d and all(5 <= lo <= hi <= 9 for lo, hi in sp)
                ao0, acc0 = _init_narrow_out(d, sp, out_r)
                ai0 = _init_select_and_clique(d, sp, in_b)
                assert _verify_b2_node(False, d, emb_reqs, [], sec_rel_tbl, sp + b2_init, acc0, ao0, ai0, tr), (
                    f"Gauge checkpoint failed in {gf}"
                )
                gauge_sps.append(sp)
                tot_gauges += 1

        dtxt = open(deg_path, encoding="utf-8").read()
        rn, _ = _parse_b2node(re.search(r"def rootNode : B2Node :=\s*(.+)", dtxt).group(1), 0)
        sp_init = [(5, 9)] * d
        ao0, acc0 = _init_narrow_out(d, sp_init, out_r)
        ai0 = _init_select_and_clique(d, sp_init, in_b)
        assert _verify_b2_node(True, d, emb_reqs, gauge_sps, sec_rel_tbl, sp_init + b2_init, acc0, ao0, ai0, rn), (
            f"checkRootB2 failed in DampedDeg{d:02d}.lean"
        )

        if count_words:
            words = gen_expected_words(d)
            tot_words += len(words)
            if d <= 8:
                base = 10 * (6 - d)
                for w in words:
                    sp_w = [(x, x) for x in w]
                    ao_w, acc_w = _init_narrow_out(d, sp_w, out_r)
                    plus_l = []
                    for i0, x0 in enumerate(w):
                        if x0 <= 8:
                            for rw, brs in in_b[i0][x0 - 5]:
                                for cs in brs:
                                    rc = _init_narrow_conds(d, sp_w, cs)
                                    if rc is not None:
                                        plus_l.append((rw, tuple((k, (clo, chi)) for k, clo, chi in rc)))
                                        break
                    minus_l = [( 1, ())] * 0  # typed list
                    minus_l = [(rw, tuple((k, (clo, chi)) for k, clo, chi in cs)) for rw, cs in ao_w]
                    if acc_w > 0:
                        minus_l.append((acc_w, ()))
                    init_p = sum(wt for wt, _ in plus_l)
                    if base + init_p - acc_w <= 0:
                        depth0_ub0_cnt += 1
                    elif verify_word_bnb(d, plus_l, minus_l, []):
                        rule_only_dfs_cnt += 1
                    else:
                        emb_witness_cnt += 1
            else:
                emb_witness_cnt += len(words)

    assert tot_embs == 4941 and tot_gauges == 6245, (tot_embs, tot_gauges)
    if count_words:
        assert tot_words == 39235
        assert depth0_ub0_cnt == 23855 and rule_only_dfs_cnt == 3616 and emb_witness_cnt == 11764, (
            tot_words, depth0_ub0_cnt, rule_only_dfs_cnt, emb_witness_cnt
        )
    return tot_words, depth0_ub0_cnt, rule_only_dfs_cnt, emb_witness_cnt


def run_pipeline(
    use_cached: bool = False,
    emit_shards: bool = False,
    quiet: bool = False,
    repo_root: Optional[str] = None,
):
    if repo_root is not None:
        set_repo_root(repo_root)
    t_start = time.time()
    mode_label = "CACHED REPLAY (--use-cached)" if use_cached else "FULL FIRST-PRINCIPLES GENERATION (default)"
    if not quiet:
        print(f"=== First-Principles Certificate Generator [{mode_label}] ===")

    schemas, cfgs = parse_schemas_and_configs(os.path.join(DISC_DIR, "DischargingData633.lean"))
    rules, mperm = expand_schemas_to_rules(schemas)
    assert len(rules) == 66 and all(mperm[mperm[i]] == i for i in range(66))

    # 1. Derive 3-gram ceiling from raw 66-rule max-SAT over all 5^5 = 3,125 5-grams (`checkKarpAt`)
    verify_high_degree_tail(rules)
    if not quiet:
        print(
            "[1/3] Expanded 35 schemas -> 66 mirror-paired positive rules (`rules66`, `scaleM10 = 10`); "
            "exact 5-gram max-SAT <= cp3Gram <= 6 verified across all 3,125 5-grams."
        )

    # 2. Prime tangles: either compile K3Prog from graph topology or check cached `dict79Exec`
    atoms = parse_atom_graphs(os.path.join(FAST_DIR, "FastTangleData633.lean"))
    tot_entries = 0
    tot_gadgets = 0
    if not use_cached:
        for kind, name, spec, cached_ct in atoms:
            edges, ports = build_atom_edges_and_ports(kind, spec)
            ops = compile_k3prog_from_graph(edges, ports)
            tot_gadgets += sum(1 for op in ops if op[0] == "forget" and op[1] >= 100)
            frontier = eval_k3prog_from_seed(ops)
            synth_ct = synth_canon_table(kind, spec, frontier)
            assert synth_ct == cached_ct, f"Mismatch on prime atom {name}"
            tot_entries += len(synth_ct)
        if not quiet:
            print(
                f"[2/3] Compiled 79 K3Prog derivations from raw atom graphs & synthesized all {tot_entries:,} "
                f"`dict79Exec` entries from `seedK3` (0 mismatches)!"
            )
    else:
        tot_entries = sum(len(ct) for _, _, _, ct in atoms)
        if not quiet:
            print(f"[2/3] Loaded {len(atoms)} cached `dict79Exec` prime tangle tables ({tot_entries:,} entries).")

    # 3. 39,235 link words across 5 <= d <= 14 + all 57 pure-kernel `Damped*` shards
    if not use_cached:
        buckets, rev_slot = build_2ball_anchor_index(cfgs)
        scratch_words = 0
        scratch_d0 = 0
        scratch_dfs0 = 0
        scratch_emb = 0
        for d in range(5, 15):
            words = gen_expected_words(d)
            shard_path = os.path.join(DISC_DIR, f"CertD{d:02d}.lean")
            hex_parts = [f"{len(words):06x}"] if emit_shards else []
            for w in words:
                scratch_words += 1
                plus_l, minus_l = build_ub(rules, d, w)
                base = 10 * (6 - d)
                init_p = sum(wt for wt, _ in plus_l)
                init_m = sum(wt for wt, cs in minus_l if not cs)
                if base + init_p - init_m <= 0:
                    assert verify_word_bnb(d, plus_l, minus_l, [])
                    scratch_d0 += 1
                    if emit_shards:
                        hex_parts.extend(f"{x:03x}" for x in w)
                        hex_parts.append("000")
                elif verify_word_bnb(d, plus_l, minus_l, []):
                    scratch_dfs0 += 1
                    if emit_shards:
                        hex_parts.extend(f"{x:03x}" for x in w)
                        hex_parts.append("000")
                else:
                    scratch_emb += 1
                    embs = find_2ball_embs(d, w, cfgs, buckets, rev_slot, plus_l, minus_l)
                    ok = verify_word_bnb(d, plus_l, minus_l, [e[4] for e in embs])
                    assert ok, f"Failed to close link word d={d} w={w} from first principles!"
                    if emit_shards:
                        hex_parts.extend(f"{x:03x}" for x in w)
                        hex_parts.append(f"{len(embs):03x}")
                        for cid, pt, sigma, st, _ in embs:
                            hex_parts.append(f"{cid:03x}{len(pt):03x}")
                            hex_parts.extend(f"{x:03x}" for x in pt)
                            hex_parts.append("002" if sigma == 1 else "000")
                            hex_parts.extend(f"{x:03x}" for x in st)
            if emit_shards:
                hex_s = "".join(hex_parts)
                open(shard_path, "w", encoding="utf-8").write(
                    f'namespace DischargingExec\n\ndef certHexD{d:02d} : String := "{hex_s}"\n\nend DischargingExec\n'
                )
        assert scratch_words == 39235 and scratch_d0 + scratch_dfs0 + scratch_emb == 39235
        if not emit_shards:
            verify_committed_damped_shards(rules, cfgs, count_words=False)
        tot_words = scratch_words
        depth0_ub0_cnt = scratch_d0
        rule_only_dfs_cnt = scratch_dfs0
        tot_imm = scratch_d0 + scratch_dfs0
        tot_emb = scratch_emb
    else:
        tot_words, depth0_ub0_cnt, rule_only_dfs_cnt, tot_emb = verify_committed_damped_shards(
            rules, cfgs, count_words=True
        )
        tot_imm = depth0_ub0_cnt + rule_only_dfs_cnt

    assert len(gen_expected_words(15)) == 0
    assert tot_words == 39235 and tot_imm + tot_emb == 39235, (tot_words, tot_imm, tot_emb)
    elapsed = time.time() - t_start
    if not quiet:
        shard_note = " + 57 Damped* shards verified" if not emit_shards else ""
        print(
            f"[3/3] Closed all {tot_words:,} canonical link words{shard_note} "
            f"({tot_imm:,} zero-witness = {depth0_ub0_cnt:,} depth-0 UB<=0 + {rule_only_dfs_cnt:,} rule-only DFS; "
            f"{tot_emb:,} 2-ball B&B; d>=15 has 0 words) in {elapsed:.2f}s!"
        )
    return {
        "rules": len(rules),
        "schemas": len(schemas),
        "prime_tangles": len(atoms),
        "prime_entries": tot_entries,
        "configs": len(cfgs),
        "total_words": tot_words,
        "imm_words": tot_imm,
        "depth0_ub0_words": depth0_ub0_cnt,
        "rule_only_dfs_words": rule_only_dfs_cnt,
        "emb_words": tot_emb,
        "elapsed_s": round(elapsed, 2),
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument(
        "--use-cached",
        action="store_true",
        help="Use pre-generated hardcoded prime tables and witness shards instead of generating from scratch.",
    )
    ap.add_argument(
        "--from-scratch",
        action="store_true",
        default=True,
        help="Generate prime K3Prog derivations, tangle tables, and 2-ball B&B witnesses from scratch (default).",
    )
    ap.add_argument(
        "--emit-shards",
        action="store_true",
        help="Overwrite CertD05.lean .. CertD14.lean with freshly generated first-principles 2-ball witnesses.",
    )
    ap.add_argument(
        "--repo-root",
        type=str,
        default=None,
        help="Optional override for the repository root path.",
    )
    args = ap.parse_args()
    run_pipeline(
        use_cached=args.use_cached and not args.emit_shards,
        emit_shards=args.emit_shards,
        repo_root=args.repo_root,
    )


if __name__ == "__main__":
    main()
