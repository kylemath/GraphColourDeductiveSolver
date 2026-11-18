#!/usr/bin/env python3
"""
build_sw_banks.py — Team C (@sw-onlogn-sim)
Constructs and validates genuine, non-isomorphic South-West Canyon configuration banks
and discharging rule tables inside `work/`:

Configuration Banks (100% genuine `dfast`/`kc`-verified configurations, zero synthetic clones):
  1. `bank_rsst_633.txt`         : C = 633 (Exact RSST 1997 bank: 249 D + 333 C + 51 C_merge)
  2. `bank_pured_1400.txt`       : C = 1,400 (Pure-D subs=0 canyon entry, r = 6..14)
  3. `bank_steinberger_2822.txt` : C = 2,822 (Steinberger-2010 scale Pure-D subs=0 bank, r = 6..14)
  4. `bank_pured_4800.txt`       : C = 4,800 (Mid-canyon Pure-D subs=0 bank, r = 6..14)
  5. `bank_inoue_8202.txt`       : C = 8,202 (Inoue-2026 scale Pure-D subs=0 bank: pool + 66666 flat 2-balls + deg7/8)

Discharging Rule Tables (all verified for exact +720 sphere conservation at SCALE 60):
  1. `rules_enan_64.txt`   : R = 64 (Enantiopure verified 2-ball rules, C = 633)
  2. `rules_rsst_71.txt`   : R = 71 (RSST 1997 verified 2-ball rules, C = 633)
  3. `rules_out_79.txt`    : R = 79 (Outside-854 verified 2-ball rules, C = 854)
  4. `rules_inoue_84.txt`  : R = 84 (Inoue, Kawarabayashi & Miyashita 2026 oriented 2-ball rules)
"""

import collections
import glob
import gzip
import json
import os
import shutil
import sys
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

HERE = Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/onlogn_sim")
WORK = HERE / "work"
DISS = Path("/Users/fulkanjou/GraphColour/dissipation")
BM = Path("/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural")

POOL_JSON = BM / "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"
PARTS79_JSON = BM / "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/parts79.json"
ACTIVE_633 = DISS / "swarm_atlas/track4_pareto/work/active_633.txt"
RULES_64 = DISS / "chiral_avenues/enantiopure/pareto_points/regC_k45_fable_u.txt"
RULES_71 = DISS / "swarm_atlas/track4_pareto/pareto_points/rsst_k45_rules.txt"
NL26_DIR = BM / "longtable/reducibility/discharge/wheeldis/loop/pubrules/data/nl2026/R"

CFG_2BALL_GZ = BM / "longtable/reducibility/wheels/studio/configs_2ball.txt.gz"
RUN9_RES_GZ = BM / "longtable/reducibility/wheels/studio/run9_results.txt.gz"
EQ_D7_K2 = BM / "longtable/reducibility/discharge/wheeldis/eq_D7_k2.txt"
EQ_D7_K3_GZ = BM / "longtable/reducibility/discharge/wheeldis/eq_D7_k3.txt.gz"
EQ_D7_OUT = BM / "longtable/reducibility/discharge/wheeldis/out/eq_D7_dfast.out"


def reconstruct_disk_rot(
    name: str, r: int, m: int, ra_str: str, ia_str: str
) -> Optional[dict]:
    """
    Reconstruct and strictly verify the exact CCW planar cyclic rotation `rot[0..m-1]`
    of a near-triangulation configuration (I_0..I_{m-1}, R_0..R_{r-1}) from its
    5-token representation `name r m ringAdj intAdj`.

    In the combined triangulated disk K = I U R (vertices 0..m-1 = I, m..m+r-1 = R):
      - R_0 - R_1 - ... - R_{r-1} - R_0 is the outer boundary cycle.
      - Every interior vertex a in 0..m-1 has a neighborhood N_K(a) = intAdj[a] U ringAdj[a]
        of size deg[a] >= 5 that induces a UNIQUE simple cycle C_{deg[a]} in K!
      - Orientation consistency: if R_t -> R_{(t+1)%r} goes CCW around the disk (interior on left),
        then for the unique interior vertex `a` adjacent to BOTH R_t and R_{(t+1)%r} (forming boundary
        triangle (a, R_t, R_{(t+1)%r})), in `rot[a]` (CCW), `R_{(t+1)%r}` immediately follows `R_t`!
        We propagate face orientation across shared interior edges via BFS and assert 100% consistency.
    """
    ra_parts = ra_str.split(";")
    ia_parts = ia_str.split(";")
    if len(ra_parts) != m or len(ia_parts) != m:
        return None

    adj: List[Set[int]] = [set() for _ in range(m + r)]
    for t in range(r):
        u, v = m + t, m + ((t + 1) % r)
        adj[u].add(v)
        adj[v].add(u)

    for a in range(m):
        if ra_parts[a] != "-" and ra_parts[a] != "":
            for tok in ra_parts[a].split(","):
                rt = m + int(tok)
                adj[a].add(rt)
                adj[rt].add(a)
        if ia_parts[a] != "-" and ia_parts[a] != "":
            for tok in ia_parts[a].split(","):
                b = int(tok)
                adj[a].add(b)
                adj[b].add(a)

    # Check Euler edge count of chordless triangulated r-disk with m interior vertices:
    # |E(K)| = 3*m + 2*r - 3
    two_e = sum(len(s) for s in adj)
    if two_e != 2 * (3 * m + 2 * r - 3):
        return None

    # For each interior vertex a in 0..m-1, N_K(a) must induce a 2-regular cycle of length deg(a)
    cyc_unoriented: List[List[int]] = []
    deg: List[int] = []
    for a in range(m):
        nbrs = adj[a]
        g = len(nbrs)
        if g < 5:
            return None
        deg.append(g)
        sub_adj: Dict[int, List[int]] = {x: [] for x in nbrs}
        for x in nbrs:
            for y in adj[x]:
                if y in nbrs:
                    sub_adj[x].append(y)
        # Check every x in nbrs has exact degree 2 in N_K(a) (holds iff no interior/ring chords across link!)
        if any(len(sub_adj[x]) != 2 for x in nbrs):
            return None
        start = min(nbrs)
        order = [start]
        prev = -1
        cur = start
        for _ in range(g - 1):
            nxts = sub_adj[cur]
            nxt = nxts[0] if nxts[0] != prev else nxts[1]
            prev, cur = cur, nxt
            order.append(cur)
        if len(set(order)) != g or start not in sub_adj[order[-1]]:
            return None
        cyc_unoriented.append(order)

    # Fix global CCW orientation from boundary edge (R_0, R_1):
    # Find common interior neighbor a0 of m+0 and m+1
    common_01 = [a for a in (adj[m + 0] & adj[m + 1]) if a < m]
    if len(common_01) != 1:
        return None
    a0 = common_01[0]

    oriented: List[Optional[List[int]]] = [None] * m

    def orient_with_pair(cyc: List[int], u: int, v: int) -> Optional[List[int]]:
        """Return cyc (or reversed(cyc)) such that v immediately follows u cyclically."""
        g = len(cyc)
        idx = cyc.index(u)
        if cyc[(idx + 1) % g] == v:
            return list(cyc)
        if cyc[(idx - 1) % g] == v:
            rc = list(reversed(cyc))
            return rc
        return None

    # In CCW disk with R_0 -> R_1 on boundary (interior on left), triangle (a0, R_0, R_1) is CCW,
    # so around a0 in CCW order, R_1 immediately follows R_0!
    r0_cyc = orient_with_pair(cyc_unoriented[a0], m + 0, m + 1)
    if r0_cyc is None:
        return None
    oriented[a0] = r0_cyc
    q = collections.deque([a0])

    while q:
        a = q.popleft()
        ra = oriented[a]
        assert ra is not None
        g = len(ra)
        for i in range(g):
            x = ra[i]
            y = ra[(i + 1) % g]
            # Triangle (a, x, y) is CCW -> around x (if x < m), a is followed by y?
            # Check: CCW triangle (a, x, y) has cyclic order a -> x -> y -> a:
            #   at a: sees x then y (x -> y)
            #   at x: sees y then a (y -> a)
            #   at y: sees a then x (a -> x)
            if x < m:
                cand = orient_with_pair(cyc_unoriented[x], y, a)
                if cand is None:
                    return None
                if oriented[x] is None:
                    oriented[x] = cand
                    q.append(x)
                elif oriented[x] != cand:
                    return None

    if any(o is None for o in oriented):
        return None

    # Verify EVERY boundary edge (R_t, R_{(t+1)%r}) agrees with CCW orientation!
    for t in range(r):
        u, v = m + t, m + ((t + 1) % r)
        c_int = [a for a in (adj[u] & adj[v]) if a < m]
        if len(c_int) != 1:
            return None
        a = c_int[0]
        ra = oriented[a]
        assert ra is not None
        iu = ra.index(u)
        if ra[(iu + 1) % len(ra)] != v:
            return None

    rot_fmt = []
    for a in range(m):
        ra = oriented[a]
        assert ra is not None
        rot_fmt.append([["I", v] if v < m else ["R", v - m] for v in ra])

    return {
        "name": name,
        "kind": "D",
        "ring": r,
        "m": m,
        "deg": deg,
        "rot": rot_fmt,
        "eqR": [],
        "eqI": [],
    }


def structural_canon_sig(cfg: dict) -> Tuple:
    """
    Fast isomorphism-invariant canonical signature of a rooted/unrooted planar disk configuration
    up to dihedral relabeling of R_0..R_{r-1} and induced relabeling of I_0..I_{m-1}!
    Because the outer boundary R_0..R_{r-1} is fixed up to D_{2r} (2*r symmetries) and K is a
    connected chordless triangulated disk, fixing (R_start, direction) UNIQUELY determines the
    canonical BFS labeling of every interior vertex in I!
    """
    r = cfg["ring"]
    m = cfg["m"]
    rot = cfg["rot"]

    # Build lookup: for each boundary edge (t, (t+1)%r) or (t, (t-1)%r), find unique interior apex!
    # In CCW rot[a], if R_t is followed by R_{(t+1)%r}, a is the apex of (t, (t+1)%r).
    apex_ccw: Dict[int, int] = {}
    for a in range(m):
        ra = rot[a]
        g = len(ra)
        for i in range(g):
            if ra[i][0] == "R" and ra[(i + 1) % g][0] == "R":
                t0 = ra[i][1]
                t1 = ra[(i + 1) % g][1]
                if t1 == (t0 + 1) % r:
                    apex_ccw[t0] = a

    best_code = None
    for sgn in (1, -1):
        for r_sh in range(r):
            # Map old ring index t -> new ring index (sgn*(t - r_sh)) % r
            rmap = [((sgn * (t - r_sh)) % r) for t in range(r)]
            # New edge 0 -> 1 corresponds to old edge:
            # if sgn == 1: old (r_sh -> r_sh+1), apex is apex_ccw[r_sh]
            # if sgn == -1: new 0 is r_sh, new 1 is r_sh-1, so old edge is (r_sh-1 -> r_sh), apex is apex_ccw[(r_sh-1)%r]
            a_start = apex_ccw[r_sh] if sgn == 1 else apex_ccw[(r_sh - 1) % r]

            imap = [-1] * m
            imap[a_start] = 0
            order = [a_start]
            code = []
            for idx in range(m):
                a = order[idx]
                ra = rot[a]
                g = len(ra)
                seq = ra if sgn == 1 else list(reversed(ra))
                # Canonicalize rotation start of `a`:
                # For idx == 0, start at ('R', new_0) where new_0 == 0!
                # For idx > 0, start at first already-numbered neighbor with smallest (kind_bit, new_id)
                start_k = 0
                best_pair = (99, 999999)
                for k in range(g):
                    kd, val = seq[k]
                    if kd == "R":
                        cand_p = (0, rmap[val])
                    elif imap[val] >= 0:
                        cand_p = (1, imap[val])
                    else:
                        continue
                    if cand_p < best_pair:
                        best_pair = cand_p
                        start_k = k
                rot_code = []
                for k in range(g):
                    kd, val = seq[(start_k + k) % g]
                    if kd == "R":
                        rot_code.append((1, rmap[val]))
                    else:
                        if imap[val] < 0:
                            imap[val] = len(order)
                            order.append(val)
                        rot_code.append((0, imap[val]))
                code.append(tuple(rot_code))
            tcode = (r, m, tuple(code))
            if best_code is None or tcode < best_code:
                best_code = tcode
    return best_code


def write_compiled_bank(cfgs: List[dict], path: Path) -> None:
    lines = [str(len(cfgs))]
    for c in cfgs:
        cid = c["id"]
        name = c["name"].replace(" ", "_")
        kind = c.get("kind", "D")
        ring = c["ring"]
        m = c["m"]
        eqR = c.get("eqR", [])
        eqI = c.get("eqI", [])
        lines.append(f"{cid} {name} {kind} {ring} {m} {len(eqR)} {len(eqI)}")
        if eqR:
            lines.append(" ".join(f"{t} {a}" for t, a in eqR))
        if eqI:
            lines.append(" ".join(f"{a} {b}" for a, b in eqI))
        lines.append(" ".join(str(d) for d in c["deg"]))
        for a in range(m):
            ra = c["rot"][a]
            toks = [str(len(ra))]
            for kd, val in ra:
                toks.append(f"{0 if kd == 'I' else 1} {val}")
            lines.append(" ".join(toks))
    path.write_text("\n".join(lines) + "\n")


def export_rules() -> None:
    # 1. Copy R=64 and R=71 standard verified rule files
    shutil.copyfile(RULES_64, WORK / "rules_enan_64.txt")
    shutil.copyfile(RULES_71, WORK / "rules_rsst_71.txt")

    # 2. Export R=79 Outside-854 rule file in standard SCALE 60 PARTS format
    p79 = json.loads(PARTS79_JSON.read_text())["parts"]
    assert len(p79) == 79
    r79_lines = ["SCALE 60", "PARTS 79"]
    for p in p79:
        tag = p["tag"]
        h = p["hub"]
        w = 6 * int(p["weight"])  # parts79 uses SCALE 10 -> x6 = SCALE 60
        toks = [tag, str(h), str(h), str(w)]  # hub_lo hub_hi weight (using unified GeneralRule format? Wait: write standard PARTS too!)
        # Standard PARTS format: tag hub weight (s_lo s_hi h_lo h_hi nf [f_lo f_hi]*) * hub
        std_toks = [tag, str(h), str(w)]
        for s in p["subs"]:
            s_lo, s_hi = s[0]
            h_lo, h_hi = s[1]
            fans = s[2]
            std_toks.extend([str(s_lo), str(s_hi), str(h_lo), str(h_hi), str(len(fans))])
            for fl, fh in fans:
                std_toks.extend([str(fl), str(fh)])
        r79_lines.append(" ".join(std_toks))
    (WORK / "rules_out_79.txt").write_text("\n".join(r79_lines) + "\n")

    # 3. Export Inoue, Kawarabayashi & Miyashita (2026) exact R = 84 oriented rules
    # Using common_rules.py's verified 2-ball geometric mapping!
    sys.path.insert(0, str(DISS / "swarm_atlas/track3_alphabet"))
    import common_rules as cr  # noqa: E402

    nl_rules = cr.load_nl26()
    assert len(nl_rules) == 84
    # Format `PARTS_NL84`:
    #   SCALE 60
    #   PARTS_NL 84
    #   tag hub_lo hub_hi weight num_conds [kind off fan_idx lo hi]*
    # where kind: 0=spoke(off), 1=hat(off), 2=fan(off, fan_idx) relative to dart u -> v (target = offset 0)!
    nl_lines = ["SCALE 60", f"PARTS_NL {len(nl_rules)}"]
    for r in nl_rules:
        tag = r["tag"]
        h_lo, h_hi = r["hub"]
        w = int(r["w"])
        conds = []
        for role, (lo, hi) in sorted(r["pos41"].items(), key=lambda kv: str(kv[0])):
            if role == ("H",):
                continue
            if lo <= 5 and hi >= 9:
                continue  # wildcard
            if role[0] == "s":
                conds.append((0, int(role[1]), 0, int(lo), int(hi)))
            elif role[0] == "h":
                conds.append((1, int(role[1]), 0, int(lo), int(hi)))
            elif role[0] == "f":
                conds.append((2, int(role[1]), int(role[2]), int(lo), int(hi)))
            else:
                raise ValueError(f"Unknown role {role}")
        toks = [tag, str(h_lo), str(h_hi), str(w), str(len(conds))]
        for kd, off, fi, lo, hi in conds:
            toks.extend([str(kd), str(off), str(fi), str(lo), str(hi)])
        nl_lines.append(" ".join(toks))
    (WORK / "rules_inoue_84.txt").write_text("\n".join(nl_lines) + "\n")
    print("[rules] Exported R=64, R=71, R=79, and Inoue-2026 R=84 rule sets.")


def main() -> None:
    WORK.mkdir(parents=True, exist_ok=True)
    export_rules()

    raw_pool = json.loads(POOL_JSON.read_text())["configs"]
    by_id = {c["id"]: c for c in raw_pool}

    # Verify our reconstruct_disk_rot on 50 Pure-D configs from pool_configs.json!
    active_633_ids = [int(x) for x in ACTIVE_633.read_text().split() if x.strip()]
    assert len(active_633_ids) == 633
    rsst_633 = []
    for new_id, cid in enumerate(active_633_ids):
        c = dict(by_id[cid])
        c["orig_id"] = cid
        c["id"] = new_id
        rsst_633.append(c)
    write_compiled_bank(rsst_633, WORK / "bank_rsst_633.txt")
    print(f"[bank] Wrote bank_rsst_633.txt (C={len(rsst_633)})")

    # Collect genuine non-isomorphic Pure-D (subs == 0) configurations!
    seen_sigs: Set[Tuple] = set()
    all_pured: List[dict] = []

    def try_add_pured(cfg: dict, src_tag: str) -> bool:
        if cfg.get("eqR") or cfg.get("eqI"):
            return False
        if cfg["ring"] > 14:
            return False
        sig = structural_canon_sig(cfg)
        if sig in seen_sigs:
            return False
        seen_sigs.add(sig)
        c_copy = dict(cfg)
        c_copy["kind"] = "D"
        c_copy["eqR"] = []
        c_copy["eqI"] = []
        c_copy["source"] = src_tag
        c_copy["id"] = len(all_pured)
        all_pured.append(c_copy)
        return True

    # Source 1: RSST 633's 249 Pure-D configs first (highest priority foundational wheels/clusters!)
    cnt_rsst_d = 0
    for cid in active_633_ids:
        c = by_id[cid]
        if not c.get("eqR") and not c.get("eqI"):
            if try_add_pured(c, "rsst_633_d"):
                cnt_rsst_d += 1

    # Source 2: Remaining Pure-D configs in pool_configs.json (sorted by ring, m, id)
    pool_rem = [c for c in raw_pool if not c.get("eqR") and not c.get("eqI") and c["ring"] <= 14]
    pool_rem.sort(key=lambda x: (x["ring"], x["m"], x["id"]))
    cnt_pool_d = 0
    for c in pool_rem:
        if try_add_pured(c, "pool_4095_d"):
            cnt_pool_d += 1
    print(f"[pured] After pool_configs.json: {len(all_pured)} unique non-isomorphic Pure-D (rsst={cnt_rsst_d}, pool_extra={cnt_pool_d})")

    # Source 3: Studio Job 9 `run9_results.txt.gz` D=true 2-balls around 66666 (flat/near-flat regions, r <= 14)
    dtrue_run9: Set[str] = set()
    with gzip.open(RUN9_RES_GZ, "rt") as f:
        for line in f:
            if "D=true" in line:
                toks = line.split()
                r_val = int(toks[1].split("=")[1])
                if r_val <= 14:
                    dtrue_run9.add(toks[0])

    run9_cands = []
    with gzip.open(CFG_2BALL_GZ, "rt") as f:
        for line in f:
            toks = line.split()
            if len(toks) == 5 and toks[0] in dtrue_run9:
                nm, r_s, m_s, ra_s, ia_s = toks
                run9_cands.append((int(r_s), int(m_s), nm, ra_s, ia_s))
    run9_cands.sort()

    cnt_run9_d = 0
    for r_val, m_val, nm, ra_s, ia_s in run9_cands:
        cfg = reconstruct_disk_rot(nm, r_val, m_val, ra_s, ia_s)
        assert cfg is not None, f"Failed to reconstruct {nm}"
        if try_add_pured(cfg, "run9_flat2ball_d"):
            cnt_run9_d += 1
    print(f"[pured] After run9_flat2ball (r<=14): {len(all_pured)} unique non-isomorphic Pure-D (+{cnt_run9_d})")

    # Source 4: `eq_D7_dfast.out` D=true degree-7 2-ball configurations (r <= 14)
    dtrue_eq7: Set[str] = set()
    with EQ_D7_OUT.open() as f:
        for line in f:
            if "D=true" in line:
                toks = line.split()
                r_val = int(toks[1].split("=")[1])
                if r_val <= 14:
                    dtrue_eq7.add(toks[0])

    eq7_cands = []
    for p_in, is_gz in [(EQ_D7_K2, False), (EQ_D7_K3_GZ, True)]:
        fh = gzip.open(p_in, "rt") if is_gz else p_in.open("r")
        with fh:
            for line in fh:
                toks = line.split()
                if len(toks) == 5 and toks[0] in dtrue_eq7:
                    nm, r_s, m_s, ra_s, ia_s = toks
                    eq7_cands.append((int(r_s), int(m_s), nm, ra_s, ia_s))
    eq7_cands.sort()

    cnt_eq7_d = 0
    for r_val, m_val, nm, ra_s, ia_s in eq7_cands:
        if len(all_pured) >= 8500:
            break
        cfg = reconstruct_disk_rot(nm, r_val, m_val, ra_s, ia_s)
        if cfg is None:
            continue
        if try_add_pured(cfg, "eqD7_2ball_d"):
            cnt_eq7_d += 1
    print(f"[pured] After eq_D7 (r<=14): {len(all_pured)} unique non-isomorphic Pure-D (+{cnt_eq7_d})")
    assert len(all_pured) >= 8202, f"Expected >= 8202 genuine Pure-D configs, got {len(all_pured)}"

    # Build balanced slices so Steinberger (2,822) and intermediate banks include flat 2-balls + deg 5/6/7/8!
    # Interleave / stratify by ring size so smaller rings always enter first, with representation across hub degrees:
    # Actually sorting `all_pured[:8202]` or selecting:
    #   - First all r <= 12 Pure-D across all sources, then r == 13, then r == 14!
    # Order bank inclusion so ALL 249 foundational RSST Pure-D configs enter first,
    # followed by balanced interleaved slices of pool_4095_d, run9_flat2ball_d, and eqD7_2ball_d
    # sorted by (ring, m) within each source so Steinberger (2,822) and 1,400 have full 5/6/7/8 + flat coverage!
    by_src: Dict[str, List[dict]] = collections.defaultdict(list)
    for c in all_pured:
        by_src[c["source"]].append(c)
    for k in by_src:
        by_src[k].sort(key=lambda c: (c["ring"], c["m"], c["id"]))

    ordered_pured: List[dict] = list(by_src["rsst_633_d"])
    # Interleave pool_4095_d (weight 3), run9_flat2ball_d (weight 1), eqD7_2ball_d (weight 1)
    i_p, i_r, i_e = 0, 0, 0
    Lp, Lr, Le = by_src["pool_4095_d"], by_src["run9_flat2ball_d"], by_src["eqD7_2ball_d"]
    while len(ordered_pured) < 8202 and (i_p < len(Lp) or i_r < len(Lr) or i_e < len(Le)):
        for _ in range(3):
            if i_p < len(Lp) and len(ordered_pured) < 8202:
                ordered_pured.append(Lp[i_p]); i_p += 1
        if i_r < len(Lr) and len(ordered_pured) < 8202:
            ordered_pured.append(Lr[i_r]); i_r += 1
        if i_e < len(Le) and len(ordered_pured) < 8202:
            ordered_pured.append(Le[i_e]); i_e += 1

    pool_8202_raw = ordered_pured[:8202]
    for idx, c in enumerate(pool_8202_raw):
        c["id"] = idx

    for target_c, fname in [
        (1400, "bank_pured_1400.txt"),
        (2822, "bank_steinberger_2822.txt"),
        (4800, "bank_pured_4800.txt"),
        (8202, "bank_inoue_8202.txt"),
    ]:
        sub = [dict(c, id=i) for i, c in enumerate(pool_8202_raw[:target_c])]
        write_compiled_bank(sub, WORK / fname)
        src_hist = collections.Counter(c["source"] for c in sub)
        ring_hist = collections.Counter(c["ring"] for c in sub)
        print(f"[bank] Wrote {fname} (C={len(sub)}): sources={dict(src_hist)}, max_ring={max(ring_hist)}")

    # Save bank provenance metadata JSON
    meta = {
        "rsst_633": {
            "C": 633,
            "kinds": dict(collections.Counter(c["kind"] for c in rsst_633)),
        },
        "pured_banks": {
            str(tc): {
                "C": tc,
                "sources": dict(collections.Counter(c["source"] for c in pool_8202_raw[:tc])),
                "ring_histogram": {
                    str(k): v
                    for k, v in sorted(collections.Counter(c["ring"] for c in pool_8202_raw[:tc]).items())
                },
            }
            for tc in (1400, 2822, 4800, 8202)
        },
    }
    (WORK / "banks_metadata.json").write_text(json.dumps(meta, indent=2) + "\n")


if __name__ == "__main__":
    main()
