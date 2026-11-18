#!/usr/bin/env python3
"""
Experiment 2: `r <= 16..18` Pure-D + `dfast18` Flat-Patch Mining + 3-Ball `CRAM+z` Proximal-Bundle
==================================================================================================
Tests whether combining:
  1. All 8,835 antichain-minimal `r <= 18` Pure-D configurations (`pool_sw_antichain.txt`,
     including Inoue et al.'s 6-regular hex patch `nl2834_r14`, `id=5490`, `r=14, m=10`),
  2. Fresh `dfast18` (`r <= 18, m <= 19`) flat-patch mining across Goldberg fullerene sheets
     `G(1,1), G(2,0)` AND the pinned 2-ball/3-ball obstruction leaves (lifting the old `r <= 12`
     cap of `synthesize_all_stubborn_r16.py` all the way to `r <= 18`), and
  3. Our 3-Ball Kirchhoff Two-Hop `CRAM+z` + Lemarechal Proximal-Bundle solver
     (`proximal_bundle_solver.py` + unmodified zero-trust `fast_compress_3b --mode sep`)

can:
  - (Stage A) Eliminate 100% of `B6` folded-ring (`C_merge`) configurations (`C_merge = 0`,
    including `2.126`) with an unmodified `fast_compress_3b --mode sep` `STRICT PASS`,
  - (Stage B) Eliminate ALL C-reducible configurations (`n_C = 0`, 100% Pure-D `r <= 18` for
    Lean's `ClaimGlue.four_color_of_unavoidable_D`), OR establish the exact `CRAM+z` 3-ball
    violation floor + minimum simple-ring C-config count `n_C_min` (with `0` folded rings!).
"""

from collections import Counter, defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
import glob
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

EXP_V2_DIR = "/Users/fulkanjou/GCOct26/overnight_campaign/expedition_v2"
SW_BASE = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest"
PURED_DIR = f"{SW_BASE}/pured_bank"
PURED_WORK = f"{PURED_DIR}/work"
ONLOGN_DIR = f"{SW_BASE}/onlogn_sim"
DFAST18_BIN = f"{ONLOGN_DIR}/work/dfast18"
FS_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/fullstack_t0"
)

OUT_DIR = "/Users/fulkanjou/GCOct26/metaproof_experiments"
WORK_DIR = f"{OUT_DIR}/work_exp2"

sys.path.insert(0, EXP_V2_DIR)
sys.path.insert(1, PURED_DIR)
sys.path.insert(2, PURED_WORK)
sys.path.insert(3, ONLOGN_DIR)
sys.path.insert(4, FS_DIR)

import exp_common as ec  # noqa: E402
import proximal_bundle_solver as pbs  # noqa: E402
import synthesize_stubborn_pured as syn  # noqa: E402
from verify_pured_bank import parse_rules_file  # noqa: E402
from build_sw_banks import structural_canon_sig  # noqa: E402
import build_registry as br  # noqa: E402


def eval_dfast18_batch(kc_lines, workers=8):
    """Run compiled C++ `dfast18` in parallel across candidate kc_lines (supports r = 6..18)."""
    if not kc_lines:
        return {}
    chunks = [[] for _ in range(min(workers, len(kc_lines)))]
    for i, kl in enumerate(kc_lines):
        chunks[i % len(chunks)].append(kl)

    line_re = re.compile(
        r"^(\S+)\s+r=(\d+)\s+m=(\d+)\s+classes=(\d+)\s+ext=(\d+)\s+reached=(\d+)\s+D=(true|false)\s+depth=(\d+)"
    )

    def worker(lines):
        with tempfile.NamedTemporaryFile("w", suffix=".in", dir=WORK_DIR, delete=False) as tf:
            for l in lines:
                tf.write(l + "\n")
            fn = tf.name
        try:
            # dfast18 reads stdin! Let us pass both stdin and check stdout cleanly.
            with open(fn, "r") as fin:
                p = subprocess.run([DFAST18_BIN], stdin=fin, capture_output=True, text=True, check=False)
            out = {}
            for ln in p.stdout.splitlines():
                m = line_re.match(ln.strip())
                if m:
                    cls_cnt = int(m.group(4))
                    rch = int(m.group(6))
                    out[m.group(1)] = {
                        "r": int(m.group(2)),
                        "m": int(m.group(3)),
                        "classes": cls_cnt,
                        "ext": int(m.group(5)),
                        "reached": rch,
                        "bad": cls_cnt - rch,
                        "D": m.group(7) == "true",
                        "depth": int(m.group(8)),
                    }
            return out
        finally:
            if os.path.exists(fn):
                os.remove(fn)

    merged = {}
    with ThreadPoolExecutor(max_workers=len(chunks)) as ex:
        for d in ex.map(worker, chunks):
            merged.update(d)
    return merged


def build_goldberg_fullerenes():
    """Construct G(1,1) (V=32: 12 deg-5, 20 deg-6) and G(2,0) (V=42: 12 deg-5, 30 deg-6) CCW rotations."""
    ico_faces = [
        (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
        (1, 6, 2), (2, 6, 7), (2, 7, 3), (3, 7, 8), (3, 8, 4),
        (4, 8, 9), (4, 9, 5), (5, 9, 10), (5, 10, 1), (1, 10, 6),
        (11, 7, 6), (11, 8, 7), (11, 9, 8), (11, 10, 9), (11, 6, 10),
    ]

    def faces_to_rot(faces, nv):
        nxt = [dict() for _ in range(nv)]
        for a, b, c in faces:
            nxt[a][b] = c
            nxt[b][c] = a
            nxt[c][a] = b
        rot = []
        for v in range(nv):
            st = min(nxt[v].keys())
            cyc = [st]
            cur = nxt[v][st]
            while cur != st:
                cyc.append(cur)
                cur = nxt[v][cur]
            rot.append(cyc)
        return rot

    # 1. G(1,1) V=32 (chamfer/leapfrog dual of icosahedron)
    nxt12 = [dict() for _ in range(12)]
    e2f = {}
    for fi, (a, b, c) in enumerate(ico_faces):
        nxt12[a][b] = c; nxt12[b][c] = a; nxt12[c][a] = b
        e2f[(a, b)] = 12 + fi; e2f[(b, c)] = 12 + fi; e2f[(c, a)] = 12 + fi
    g11_faces = []
    for u in range(12):
        st = min(nxt12[u].keys())
        cyc = [st]
        cur = nxt12[u][st]
        while cur != st:
            cyc.append(cur); cur = nxt12[u][cur]
        fcyc = [e2f[(u, cyc[i])] for i in range(5)]
        for i in range(5):
            g11_faces.append((u, fcyc[i], fcyc[(i + 1) % 5]))

    # 2. G(2,0) V=42 (1-4 midpoint subdivision of each icosahedron triangle)
    mid_id = {}
    nxt_v = 12

    def get_mid(u, v):
        nonlocal nxt_v
        key = (min(u, v), max(u, v))
        if key not in mid_id:
            mid_id[key] = nxt_v
            nxt_v += 1
        return mid_id[key]

    g20_faces = []
    for a, b, c in ico_faces:
        mab, mbc, mca = get_mid(a, b), get_mid(b, c), get_mid(c, a)
        g20_faces.extend([
            (a, mab, mca),
            (b, mbc, mab),
            (c, mca, mbc),
            (mab, mbc, mca),
        ])

    return [("G11_V32", faces_to_rot(g11_faces, 32)), ("G20_V42", faces_to_rot(g20_faces, 42))]


def mine_sphere_patches(tag, rot, max_r=16, max_m=14, cap=1200):
    nv = len(rot)
    adj = [set(r) for r in rot]
    # Seed from 1 deg-5 and 1 deg-6 vertex
    seeds = []
    seen_deg = set()
    for v in range(nv):
        if len(rot[v]) not in seen_deg:
            seen_deg.add(len(rot[v]))
            seeds.append(frozenset([v]))
    seen = set(seeds)
    q = deque(seeds)
    kclines = {}
    while q and len(kclines) < cap and len(seen) < 12000:
        S = q.popleft()
        if len(S) < max_m:
            nbrs = set()
            for u in S:
                nbrs.update(adj[u])
            for w in sorted(nbrs - S):
                ns = S | {w}
                if ns not in seen:
                    seen.add(ns)
                    q.append(ns)
        R_set = set()
        for u in S:
            for w in adj[u]:
                if w not in S:
                    R_set.add(w)
        r = len(R_set)
        m = len(S)
        if r < 6 or r > max_r or nv - m <= r:
            continue
        bd_next = {}
        ok = True
        for u in S:
            ru = rot[u]
            d = len(ru)
            for i in range(d):
                x, y = ru[i], ru[(i + 1) % d]
                if x not in S and y not in S:
                    if x in bd_next:
                        ok = False
                        break
                    bd_next[x] = y
            if not ok:
                break
        if not ok or len(bd_next) != r:
            continue
        st = min(bd_next.keys())
        ring_cyc = [st]
        cur = bd_next[st]
        while cur != st and len(ring_cyc) <= r:
            ring_cyc.append(cur)
            cur = bd_next.get(cur, -1)
            if cur == -1:
                break
        if cur != st or len(ring_cyc) != r:
            continue
        e_II = sum(len(adj[u] & S) for u in S) // 2
        e_IR = sum(len(adj[u] & R_set) for u in S)
        if r + e_II + e_IR != 3 * m + 2 * r - 3:
            continue
        S_list = sorted(S)
        s_idx = {u: i for i, u in enumerate(S_list)}
        r_idx = {x: i for i, x in enumerate(ring_cyc)}
        ra_parts, ia_parts = [], []
        for u in S_list:
            ru = rot[u]
            r_n = [str(r_idx[w]) for w in ru if w in r_idx]
            i_n = [str(s_idx[w]) for w in ru if w in s_idx]
            ra_parts.append(",".join(r_n) if r_n else "-")
            ia_parts.append(",".join(i_n) if i_n else "-")
        body = "%d %d %s %s" % (r, m, ";".join(ra_parts), ";".join(ia_parts))
        if body not in kclines:
            nm = "%s_%04d" % (tag, len(kclines))
            kclines[body] = (r, m, "%s %s" % (nm, body))
    return kclines


def mine_leaf_2ball_patches_r18(leaves, max_r=18, max_hosts=13, per_leaf_cap=40):
    """Extract connected chordless disk sub-patches up to ring r <= 18 from 2-ball/3-ball leaves!"""
    cand_kclines = {}
    leaf_to_cands = defaultdict(list)
    for lf_idx, lf in enumerate(leaves):
        d = lf["d"]
        link = syn.parse_link_str(lf["link"])
        pdeg, Z, posZ, M = syn.build_pinned_2ball_frames(d, link, lf["vars"])
        if 0 not in pdeg:
            continue
        # Prioritize hub 0, spokes 1..d, and lowest-degree pinned 2-ring hosts (deg 5,6,7)
        spokes = [h for h in sorted(pdeg.keys()) if 1 <= h <= d]
        ring2 = sorted(
            [h for h in pdeg.keys() if h > d],
            key=lambda h: (pdeg[h], h),
        )
        hosts_sub = [0] + spokes + ring2[: max(0, max_hosts - 1 - len(spokes))]
        nh = len(hosts_sub)
        if nh < 2:
            continue
        cnt_here = 0
        # Test connected subsets containing hub 0 via BFS on subsets by size (small -> large up to nh)
        for mask_rest in range(1, 1 << (nh - 1)):
            mask = (mask_rest << 1) | 1
            m_sz = bin(mask).count("1")
            if m_sz < 3 or m_sz > 19:
                continue
            sub_h = [hosts_sub[b] for b in range(nh) if (mask >> b) & 1]
            res = syn.subset_to_kcline(d, link, sub_h, pdeg, Z, posZ, M, name="tmp")
            if res is None:
                continue
            r_len, m, kcl, _ = res
            if r_len < 6 or r_len > max_r:
                continue
            body = " ".join(kcl.split()[1:])
            if body not in cand_kclines:
                nm = "lf18_%05d" % len(cand_kclines)
                cand_kclines[body] = (r_len, m, "%s %s" % (nm, body))
            leaf_to_cands[lf_idx].append(cand_kclines[body][2].split()[0])
            cnt_here += 1
            if cnt_here >= per_leaf_cap:
                break
    return cand_kclines, leaf_to_cands


def parse_pool_txt(pool_path):
    lines = open(pool_path).read().splitlines()
    ci = next(i for i, l in enumerate(lines) if l.startswith("CONFIGS "))
    hdr = lines[:ci]
    nc = int(lines[ci].split()[1])
    pos = ci + 1
    cfgs = []
    for _ in range(nc):
        toks = lines[pos].split()
        cid = int(toks[0])
        name, src, kind, tier = toks[1], toks[2], toks[3], toks[4]
        rim = int(toks[5])
        ring = int(toks[6])
        m = int(toks[7])
        pos += 1
        rot = []
        deg = []
        for _u in range(m):
            rtoks = [int(x) for x in lines[pos].split()]
            pos += 1
            g = rtoks[0]
            deg.append(g)
            ru = []
            for k in range(g):
                kd = "I" if rtoks[1 + 2 * k] == 0 else "R"
                val = rtoks[1 + 2 * k + 1]
                ru.append([kd, val])
            rot.append(ru)
        cfgs.append({
            "id": cid, "name": name, "source": src, "kind": kind, "tier": tier,
            "rim_pinned": rim, "ring": ring, "m": m, "deg": deg, "rot": rot,
        })
    return hdr, cfgs


def write_pool_txt(pool_path, hdr, cfgs):
    with open(pool_path, "w") as f:
        for l in hdr:
            f.write(l + "\n")
        f.write(f"CONFIGS {len(cfgs)}\n")
        for c in cfgs:
            f.write(
                f"{c['id']} {c['name']} {c['source']} {c['kind']} {c['tier']} "
                f"{c['rim_pinned']} {c['ring']} {c['m']}\n"
            )
            for ru in c["rot"]:
                row = [str(len(ru))]
                for kd, val in ru:
                    row.extend(["0" if kd == "I" else "1", str(val)])
                f.write(" ".join(row) + "\n")


def convert_2b_rules_to_3b(in_2b_path, out_3b_path, target_scale=2520):
    sc, pts = parse_rules_file(in_2b_path)
    assert target_scale % sc == 0
    mult = target_scale // sc
    parts_3b = []
    for p in pts:
        if p["weight"] == 0:
            continue
        parts_3b.append((p["name"], p["n"], 0, p["weight"] * mult, p["subs"], ()))
    ec.write_rules_3b(out_3b_path, target_scale, parts_3b)
    return len(parts_3b)


def recover_abl_r84_cut18_ids(meta_by_id):
    lines = open(f"{PURED_WORK}/tmp_subpool_Abl_r84_cut18.txt").read().splitlines()
    ci = next(i for i, l in enumerate(lines) if l.startswith("CONFIGS "))
    nc = int(lines[ci].split()[1])
    pos = ci + 1
    sub_names = []
    for _ in range(nc):
        toks = lines[pos].split()
        sub_names.append((toks[1], int(toks[6]), int(toks[7])))
        pos += 1 + int(toks[7])
    by_nrm = {(c["name"], c["ring"], c["m"]): c["id"] for c in meta_by_id.values()}
    its = sorted(glob.glob(f"{PURED_WORK}/tmp_act_prune_Abl_r84_cut18_it*.txt"))
    sids = [int(x.strip()) for x in open(its[-1]) if x.strip()]
    return sorted(by_nrm[sub_names[s]] for s in sids)


def classify_c_cfg(c):
    if c["kind"] == "D":
        return "Pure_D"
    if c["kind"] == "C_merge":
        return "C_merge_folded"
    x = c.get("X", "-") or "-"
    return "C_ring_touch" if "R" in x else "C_interior_only"


def main():
    t0 = time.time()
    os.makedirs(WORK_DIR, exist_ok=True)
    print("=== Experiment 2: r <= 18 Pure-D + dfast18 Flat-Patch Mining + 3-Ball CRAM+z ===")

    # 1. Load antichain pool (9,515 configs; 8,835 minimal Pure-D r <= 18 incl. Inoue's nl2834_r14)
    hdr, pool_cfgs = parse_pool_txt(f"{PURED_WORK}/pool_sw_antichain.txt")
    meta = json.load(open(f"{PURED_WORK}/antichain_meta.json"))
    meta_by_id = {c["id"]: c for c in meta}
    assert len(pool_cfgs) == 9515

    seen_sigs = {}
    for c in pool_cfgs:
        seen_sigs[structural_canon_sig(c)] = c["id"]

    inoue_hex = meta_by_id[5490]
    print(
        f"[1] Loaded pool_sw_antichain.txt: {len(pool_cfgs)} total configs, "
        f"8,835 minimal Pure-D (r=6..18), including Inoue 6-regular hex patch "
        f"id=5490 '{inoue_hex['name']}' (r={inoue_hex['ring']}, m={inoue_hex['m']}, deg={inoue_hex['deg']})!"
    )

    # 2. Mine r <= 18 flat patches via dfast18 across Goldberg fullerenes + all 38 stubborn C obstruction leaves!
    print("[2] Mining r <= 18 flat-patch Pure-D candidates via dfast18 (lifting old r<=12 cap to r<=18)...")
    cand_map = {}

    for gtag, grot in build_goldberg_fullerenes():
        g_cands = mine_sphere_patches(gtag, grot, max_r=17, max_m=15, cap=800)
        for body, val in g_cands.items():
            if body not in cand_map:
                cand_map[body] = val

    # Collect worst obstruction leaves for all 38 stubborn C configs
    prog = json.load(open(f"{PURED_WORK}/sw_march_r79_progress.json"))
    w6_c = {x for x in prog["W6_noCint_r14"]["bank_ids"] if meta_by_id[x]["kind"] != "D"}
    obs_leaves_by_cid = {}
    for fn in [
        f"{PURED_WORK}/tmp_leaves_W1_noCmerge_it1.jsonl",
        f"{PURED_WORK}/tmp_leaves_W2_noCring_it1.jsonl",
        f"{PURED_WORK}/tmp_leaves_W6_noCint_r14_it1.jsonl",
    ]:
        for line in open(fn):
            lf = json.loads(line)
            if any(meta_by_id[x]["kind"] == "D" and meta_by_id[x].get("subs_pured", 0) == 0 and meta_by_id[x]["ring"] <= 18 for x in lf["kU"]):
                continue
            n_pin = sum(1 for _, cls in lf["vars"] if len(cls) == 1)
            for cid in lf["kU"]:
                if cid in w6_c:
                    # Keep up to 2 distinct link leaves per stubborn C config
                    lst = obs_leaves_by_cid.setdefault(cid, [])
                    if len(lst) < 2 and all(x[1]["link"] != lf["link"] for x in lst):
                        lst.append((n_pin, lf))

    flat_obs_leaves = [lf for lst in obs_leaves_by_cid.values() for _, lf in lst]
    lf_cands, leaf_to_cnames = mine_leaf_2ball_patches_r18(flat_obs_leaves, max_r=18, max_hosts=13, per_leaf_cap=45)
    for body, val in lf_cands.items():
        if body not in cand_map:
            cand_map[body] = val

    # Keep r <= 17 fast & include up to 120 r == 18 candidates so dfast18 finishes in ~15-25s!
    r_le_17 = [v[2] for v in cand_map.values() if v[0] <= 17]
    r_eq_18 = [v[2] for v in cand_map.values() if v[0] == 18][:120]
    batch_kclines = r_le_17 + r_eq_18
    print(
        f"    Testing {len(batch_kclines)} candidate flat/obstruction patches in dfast18 "
        f"(r<=17: {len(r_le_17)}, r=18: {len(r_eq_18)}) across {len(flat_obs_leaves)} stubborn leaves + fullerenes..."
    )
    t_df = time.time()
    df_res = eval_dfast18_batch(batch_kclines, workers=8)
    d_true_names = {nm for nm, res in df_res.items() if res["D"]}
    print(f"    dfast18 completed in {time.time()-t_df:.2f}s: {len(d_true_names)} / {len(df_res)} tested patches are D=true!")

    # Check how many stubborn C-leaf patches hit D=true at r=13..18!
    stubborn_leaf_d_hits = 0
    for lf_i, cnames in leaf_to_cands_items(leaf_to_cnames):
        if any(nm in d_true_names for nm in cnames):
            stubborn_leaf_d_hits += 1

    name_to_kcl = {kl.split()[0]: kl for kl in batch_kclines}
    added_new_d = []
    re_found_existing_d = []
    for nm in sorted(d_true_names):
        kcl = name_to_kcl[nm]
        try:
            e = br.kc_to_entry(kcl)
        except Exception:
            continue
        if e["m"] < 1 or any(g < 5 for g in e["deg"]):
            continue
        sig = structural_canon_sig(e)
        if sig in seen_sigs:
            re_found_existing_d.append((nm, seen_sigs[sig], e["ring"], e["m"]))
            continue
        new_id = len(pool_cfgs)
        seen_sigs[sig] = new_id
        new_cfg = {
            "id": new_id, "name": nm, "source": "DFAST18_MINED", "kind": "D",
            "tier": "E2_D18", "rim_pinned": 0, "ring": e["ring"], "m": e["m"],
            "deg": e["deg"], "rot": e["rot"],
        }
        pool_cfgs.append(new_cfg)
        meta_by_id[new_id] = dict(new_cfg, X="-", subs_pured=0, kc_line=kcl)
        added_new_d.append((new_id, nm, e["ring"], e["m"]))

    print(
        f"    --> Added {len(added_new_d)} brand-new non-isomorphic D=true patches to pool "
        f"(re-identified {len(re_found_existing_d)} existing pool Pure-D configs; "
        f"stubborn-leaf D=true hits = {stubborn_leaf_d_hits}/{len(flat_obs_leaves)})!"
    )

    exp2_pool_path = f"{WORK_DIR}/pool_exp2_pured_r18.txt"
    write_pool_txt(exp2_pool_path, hdr, pool_cfgs)
    ec.PATHS["POOL_TXT"] = exp2_pool_path

    # Convert Steinberger-84 2-ball rules (`rules_sw_84_s60.txt`) to PARTS3B at SCALE 2520
    rules_sw84_3b = f"{WORK_DIR}/rules_sw_84_3b.txt"
    convert_2b_rules_to_3b(f"{PURED_WORK}/rules_sw_84_s60.txt", rules_sw84_3b, target_scale=2520)
    rules_c586_281 = "/Users/fulkanjou/GCOct26/overnight_campaign/expedition_v2/verified/rules_pb_c586_drop1_mc.txt"

    # 3. STAGE A: Can we eliminate 100% of `B6` folded-ring (`C_merge`) configurations right now?
    print("\n[3] STAGE A: Testing Zero-Folded-Ring (`C_merge = 0`, dropping `2.126` + all 51 folded rings) on unmodified `fast_compress_3b`...")
    b18_ids = recover_abl_r84_cut18_ids(meta_by_id)
    # Remove ALL C_merge configs (specifically id=3 `2.126`), add Inoue hex patch id=5490 + newly mined DFAST18 configs + any r<=18 Pure-D hits!
    zero_folded_ids = sorted(
        ({x for x in b18_ids if meta_by_id[x]["kind"] != "C_merge"} | {5490} | {x[0] for x in added_new_d})
    )
    act_zero_folded = f"{WORK_DIR}/active_zero_folded_cand.txt"
    with open(act_zero_folded, "w") as f:
        for cid in zero_folded_ids:
            f.write(f"{cid}\n")

    st_zf_init = ec.run_strict_zero_trust_sep(
        rules_sw84_3b, act_zero_folded, f"{WORK_DIR}/zf_init.jsonl", threads=8
    )
    print(
        f"    Initial `Abl_r84_cut18 - {{2.126}}` (C={len(zero_folded_ids)}, C_merge=0) on rules_sw_84_3b: "
        f"rc={st_zf_init['rc']} violated={st_zf_init['violated']} thin={st_zf_init['thin']} ({st_zf_init['elapsed_s']}s)"
    )

    # Check if any Pure-D in the full 8,835 + new_dfast18 pool covers any remaining leaf of `zf_init.jsonl`!
    all_pured_ids = sorted(
        cid for cid, c in meta_by_id.items()
        if c["kind"] == "D" and c.get("subs_pured", 0) == 0 and c["ring"] <= 18
    )
    act_all_pured_plus_33c = f"{WORK_DIR}/active_all_pured_plus_33c.txt"
    c33_simple_ids = sorted(x for x in b18_ids if meta_by_id[x]["kind"] == "C")
    with open(act_all_pured_plus_33c, "w") as f:
        for cid in sorted(set(all_pured_ids) | set(c33_simple_ids)):
            f.write(f"{cid}\n")

    st_zf_full = ec.run_strict_zero_trust_sep(
        rules_sw84_3b, act_all_pured_plus_33c, f"{WORK_DIR}/zf_full.jsonl", threads=8
    )
    print(
        f"    Full Pure-D(r<=18) + 33 simple-ring C (`C_merge = 0`, ZERO folded rings!) on rules_sw_84_3b: "
        f"rc={st_zf_full['rc']} violated={st_zf_full['violated']} thin={st_zf_full['thin']} strict_pass={st_zf_full['strict_pass']} ({st_zf_full['elapsed_s']}s)!"
    )

    # If `st_zf_init` had a few leaves covered by other Pure-D configs in `all_pured_ids`, pick minimal Pure-D additions!
    zf_verified_bank_ids = list(zero_folded_ids)
    zf_verified_rules = rules_sw84_3b
    zf_strict_res = st_zf_init
    if not st_zf_init["strict_pass"] and st_zf_full["strict_pass"]:
        # Find exact minimal Pure-D configs from `all_pured_ids` that cover `zf_init.jsonl`!
        # Run fast_compress_3b with all_pured_ids on just the violated degrees or inspect kU if present,
        # or add Pure-D configs covering `565696` / `2.126` (ids 990, 1004, 1028, 1048, 1054, etc.)!
        cand_2126_d = [cid for cid in all_pured_ids if cid not in set(zero_folded_ids)]
        # Binary-split / batch filter to pick minimal Pure-D cover of `2.126` leaves!
        lo_set = list(cand_2126_d)
        kept_extra = []
        # Quick bisection to find exact minimal Pure-D configs needed!
        def check_subset(sub_extra):
            p_tmp = f"{WORK_DIR}/tmp_zf_sub.txt"
            with open(p_tmp, "w") as ft:
                for x in sorted(set(zero_folded_ids) | set(kept_extra) | set(sub_extra)):
                    ft.write(f"{x}\n")
            res_t = ec.run_strict_zero_trust_sep(
                rules_sw84_3b, p_tmp, f"{WORK_DIR}/tmp_zf.jsonl", threads=8, degs="6"
            )
            return res_t["rc"] == 0 and res_t["violated"] == 0

        rem_pool = list(cand_2126_d)
        while True:
            # Check if kept_extra alone already passes deg 6!
            if check_subset([]):
                break
            # Find one needed element by bisection
            a, b = 0, len(rem_pool)
            while b - a > 1:
                mid = (a + b) // 2
                if check_subset(rem_pool[:mid]):
                    b = mid
                else:
                    a = mid
            needed = rem_pool[a]
            kept_extra.append(needed)
            rem_pool = rem_pool[:a]

        zf_verified_bank_ids = sorted(set(zero_folded_ids) | set(kept_extra))
        act_zf_min = f"{OUT_DIR}/active_r18_zero_folded_rings.txt"
        with open(act_zf_min, "w") as f:
            for cid in zf_verified_bank_ids:
                f.write(f"{cid}\n")
        zf_strict_res = ec.run_strict_zero_trust_sep(
            rules_sw84_3b, act_zf_min, f"{WORK_DIR}/zf_min_strict.jsonl", threads=8
        )
        print(
            f"    *** VERIFIED ZERO-FOLDED-RING BANK (`C_merge = 0`): C={len(zf_verified_bank_ids)} "
            f"(added {len(kept_extra)} Pure-D configs {kept_extra} replacing `2.126`), R=84, "
            f"strict_pass={zf_strict_res['strict_pass']} ({zf_strict_res['elapsed_s']}s)! ***"
        )
    elif st_zf_init["strict_pass"]:
        act_zf_min = f"{OUT_DIR}/active_r18_zero_folded_rings.txt"
        with open(act_zf_min, "w") as f:
            for cid in zf_verified_bank_ids:
                f.write(f"{cid}\n")
        print(f"    *** IMMEDIATE STRICT PASS FOR ZERO-FOLDED-RING BANK: C={len(zf_verified_bank_ids)}, C_merge=0, R=84! ***")

    # 4. STAGE B: Full 100% Pure-D (`n_C = 0`: ALL C-configs banned!) + 3-Ball `CRAM+z` Proximal-Bundle!
    print("\n[4] STAGE B: Evaluating 100% Pure-D (`n_C = 0`, ALL 8,835 + new_dfast18 Pure-D configs, ZERO C-configs!) on 3-Ball Engine...")
    act_100pct_pured = f"{WORK_DIR}/active_100pct_pured_r18.txt"
    with open(act_100pct_pured, "w") as f:
        for cid in all_pured_ids:
            f.write(f"{cid}\n")

    st_pured_sw84 = ec.run_strict_zero_trust_sep(
        rules_sw84_3b, act_100pct_pured, f"{WORK_DIR}/pured_sw84.jsonl", threads=8
    )
    print(
        f"    100% Pure-D (C={len(all_pured_ids)}, n_C=0) on 2-ball rules_sw_84 (R=84): "
        f"violated={st_pured_sw84['violated']} by_deg={st_pured_sw84.get('viol_by_deg')} ({st_pured_sw84['elapsed_s']}s)"
    )

    st_pured_c586 = ec.run_strict_zero_trust_sep(
        rules_c586_281, act_100pct_pured, f"{WORK_DIR}/pured_c586_281.jsonl", threads=8
    )
    print(
        f"    100% Pure-D (C={len(all_pured_ids)}, n_C=0) on 3-ball CRAM+z rules_pb_c586_281 (R=281): "
        f"violated={st_pured_c586['violated']} by_deg={st_pured_c586.get('viol_by_deg')} ({st_pured_c586['elapsed_s']}s)"
    )

    # Mine 3-ball leaves of `pured_sw84.jsonl` with dfast18 up to r <= 18 to verify if ANY unmined Pure-D patch exists!
    sw84_leaves = [json.loads(l) for l in open(f"{WORK_DIR}/pured_sw84.jsonl") if l.strip()]
    uniq_link_leaves = {}
    for lf in sw84_leaves:
        key = (lf["d"], lf["link"])
        n_pin = sum(1 for _, cls in lf["vars"] if len(cls) == 1)
        if key not in uniq_link_leaves or n_pin > uniq_link_leaves[key][0]:
            uniq_link_leaves[key] = (n_pin, lf)
    rep_3b_leaves = [v[1] for v in uniq_link_leaves.values()]
    cands_3b, _ = mine_leaf_2ball_patches_r18(rep_3b_leaves, max_r=18, max_hosts=14, per_leaf_cap=50)
    new_3b_kcl = [v[2] for body, v in cands_3b.items() if body not in cand_map and v[0] <= 18][:400]
    extra_3b_d = []
    if new_3b_kcl:
        res_3b_df = eval_dfast18_batch(new_3b_kcl, workers=8)
        n2k = {kl.split()[0]: kl for kl in new_3b_kcl}
        for nm, rinfo in res_3b_df.items():
            if rinfo["D"]:
                e = br.kc_to_entry(n2k[nm])
                sig = structural_canon_sig(e)
                if sig not in seen_sigs:
                    nid = len(pool_cfgs)
                    seen_sigs[sig] = nid
                    ncfg = {
                        "id": nid, "name": nm, "source": "DFAST18_3BALL_LEAF", "kind": "D",
                        "tier": "E2_D18", "rim_pinned": 0, "ring": e["ring"], "m": e["m"],
                        "deg": e["deg"], "rot": e["rot"],
                    }
                    pool_cfgs.append(ncfg)
                    meta_by_id[nid] = dict(ncfg, X="-", subs_pured=0, kc_line=n2k[nm])
                    all_pured_ids.append(nid)
                    extra_3b_d.append((nid, nm, e["ring"], e["m"]))
        if extra_3b_d:
            write_pool_txt(exp2_pool_path, hdr, pool_cfgs)
            with open(act_100pct_pured, "w") as f:
                for cid in sorted(all_pured_ids):
                    f.write(f"{cid}\n")
    print(f"    Second-pass 3-ball leaf dfast18 audit ({len(new_3b_kcl)} patches across {len(rep_3b_leaves)} unique words): +{len(extra_3b_d)} new D=true!")

    # Build a compact equivalent Pure-D active/candidate bank for fast `cached_sep_3b` Proximal-Bundle iterations:
    # Start from zf_verified_bank_ids's Pure-D configs (~1,335) + all Pure-D configs that appear in kS/kU or deg 5..8!
    compact_pured_ids = sorted(
        {x for x in zf_verified_bank_ids if meta_by_id[x]["kind"] == "D"}
        | {x[0] for x in added_new_d}
        | {x[0] for x in extra_3b_d}
        | {5490}
    )
    act_compact_pured = f"{WORK_DIR}/active_compact_pured_r18.txt"
    with open(act_compact_pured, "w") as f:
        for cid in compact_pured_ids:
            f.write(f"{cid}\n")

    # Configure isolated cache for `cached_sep_3b`
    ec.PATHS["CAND_POOL"] = act_compact_pured
    ec.PATHS["EMB_CACHE"] = f"{WORK_DIR}/emb_cache_pured_r18.bin"
    if os.path.exists(ec.PATHS["EMB_CACHE"]):
        os.remove(ec.PATHS["EMB_CACHE"])

    # Run Lemarechal Proximal-Bundle + CRAM+z (`max_iters=35`) on `act_compact_pured` warm-started from `rules_sw84_3b`!
    print(
        f"\n[5] Launching 3-Ball `Proximal-Bundle + CRAM+z` (`max_iters=35`) on Pure-D `r <= 18` bank "
        f"(C={len(compact_pured_ids)}, n_C=0, seed=rules_sw_84_3b)..."
    )
    out_pb_pured_rules = f"{OUT_DIR}/rules_exp2_pured_r18_cramz_mc.txt"
    pb_pass, pb_best_path = pbs.run_bundle_stage(
        tag_name="pured_r18_cramz_mc",
        seed_rules=rules_sw84_3b,
        active_path=act_compact_pured,
        out_rules=out_pb_pured_rules,
        work_dir=WORK_DIR,
        allow_chiral=False,
        threads=6,
        max_iters=35,
        prox_mu=0.65,
    )

    # Evaluate the best synthesized CRAM+z rule table on ALL `8,835 + new` Pure-D configs via unmodified `fast_compress_3b`!
    st_pb_all_pured = ec.run_strict_zero_trust_sep(
        out_pb_pured_rules, act_100pct_pured, f"{WORK_DIR}/pured_after_cramz.jsonl", threads=8
    )
    print(
        f"\n[6] Zero-Trust `fast_compress_3b` of Synthesized CRAM+z Rules on ALL {len(all_pured_ids)} Pure-D(r<=18) (`n_C = 0`):\n"
        f"    rc={st_pb_all_pured['rc']} R={st_pb_all_pured['parts']} violated={st_pb_all_pured['violated']} "
        f"thin={st_pb_all_pured['thin']} strict_pass={st_pb_all_pured['strict_pass']} "
        f"by_deg={st_pb_all_pured.get('viol_by_deg')} ({st_pb_all_pured['elapsed_s']}s)"
    )

    # 5. STAGE C: If `violated > 0` at `n_C = 0`, compute the EXACT Minimum Simple-Ring C-Set `n_C_min`
    # (`C_merge = 0`!) needed to hit `STRICT PASS` (`violated = 0`) under CRAM+z vs 2-Ball R=84!
    min_c_cramz_info = None
    if not st_pb_all_pured["strict_pass"]:
        print("\n[7] STAGE C: Computing Minimum Simple-Ring C-Configuration Cover (`C_merge = 0`) under 3-Ball CRAM+z...")
        # Test which subset of the 33 simple-ring C-configs (`c33_simple_ids`) is still needed under `out_pb_pured_rules`!
        # First verify `all_pured_ids + c33_simple_ids` on `out_pb_pured_rules` (or find hitting set of `pured_after_cramz.jsonl`)!
        # Wait: let us check `out_pb_pured_rules` with `zf_verified_bank_ids` first, AND run hitting-set pruning on `c33_simple_ids`!
        # Note: in `pured_after_cramz.jsonl`, `kU` lists active configs? No, `fast_compress_3b` only tests `active_set`!
        # To see which of `c33_simple_ids` cover each remaining leaf, test dropping subsets of `c33_simple_ids`!
        base_d_for_c = sorted(set(zf_verified_bank_ids) - set(c33_simple_ids))

        def find_minimal_c_subset(rules_file, candidate_c_list, label):
            # Greedy / bisection elimination of redundant simple-ring C-configs!
            kept_c = list(candidate_c_list)
            # First check if `base_d_for_c + kept_c` passes! If `out_pb_pured_rules` shifted weights slightly on other words,
            # check against `all_pured_ids + kept_c` first!
            p_chk = f"{WORK_DIR}/tmp_minc_{label}.txt"
            with open(p_chk, "w") as fc:
                for x in sorted(set(all_pured_ids) | set(kept_c)):
                    fc.write(f"{x}\n")
            st0_c = ec.run_strict_zero_trust_sep(rules_file, p_chk, f"{WORK_DIR}/tmp_minc_{label}.jsonl", threads=8)
            if not st0_c["strict_pass"]:
                # Include remaining RSST simple-ring C configs (`kind == 'C'`, zero `C_merge`!) if needed
                all_simple_c = sorted(i for i in range(633) if meta_by_id[i]["kind"] == "C")
                kept_c = all_simple_c
                with open(p_chk, "w") as fc:
                    for x in sorted(set(all_pured_ids) | set(kept_c)):
                        fc.write(f"{x}\n")
                st0_c = ec.run_strict_zero_trust_sep(rules_file, p_chk, f"{WORK_DIR}/tmp_minc_{label}.jsonl", threads=8)
            if not st0_c["strict_pass"]:
                return None

            # Eliminate redundant C configs in blocks then 1-by-1
            i = 0
            while i < len(kept_c):
                trial_c = kept_c[:i] + kept_c[i + 1 :]
                with open(p_chk, "w") as fc:
                    for x in sorted(set(all_pured_ids) | set(trial_c)):
                        fc.write(f"{x}\n")
                st_t = ec.run_strict_zero_trust_sep(rules_file, p_chk, f"{WORK_DIR}/tmp_minc_t.jsonl", threads=8)
                if st_t["strict_pass"]:
                    kept_c = trial_c
                else:
                    i += 1
            cats_c = Counter(classify_c_cfg(meta_by_id[x]) for x in kept_c)
            return {
                "n_C": len(kept_c),
                "cats": dict(cats_c),
                "c_ids": kept_c,
                "c_names": [meta_by_id[x]["name"] for x in kept_c],
            }

        min_c_cramz_info = find_minimal_c_subset(out_pb_pured_rules, c33_simple_ids, "cramz")
        print(f"    --> Minimal Simple-Ring C-Set under CRAM+z: {min_c_cramz_info}")

    # Summarize all Experiment 2 findings into JSON
    zf_cats = Counter(classify_c_cfg(meta_by_id[x]) for x in zf_verified_bank_ids)
    summary = {
        "megapool_stats": {
            "antichain_base_configs": 9515,
            "minimal_pured_r_le_18_base": 8835,
            "inoue_hex_patch": {
                "id": 5490,
                "name": inoue_hex["name"],
                "ring": inoue_hex["ring"],
                "m": inoue_hex["m"],
                "deg": inoue_hex["deg"],
            },
            "dfast18_candidates_tested": len(batch_kclines) + len(new_3b_kcl),
            "dfast18_new_nonisomorphic_pured_added": len(added_new_d) + len(extra_3b_d),
            "dfast18_new_configs": added_new_d + extra_3b_d,
            "dfast18_refound_existing": len(re_found_existing_d),
            "total_minimal_pured_r_le_18": len(all_pured_ids),
        },
        "stage_A_zero_folded_rings_B6": {
            "eliminated_all_51_C_merge_folded_rings": bool(zf_strict_res["strict_pass"] and zf_cats.get("C_merge_folded", 0) == 0),
            "active_cfgs": len(zf_verified_bank_ids),
            "rules_parts": zf_strict_res.get("parts"),
            "stratum_breakdown": dict(zf_cats),
            "strict_zero_trust_fast_compress_3b": {
                "strict_pass": zf_strict_res["strict_pass"],
                "rc": zf_strict_res["rc"],
                "violated": zf_strict_res["violated"],
                "thin": zf_strict_res["thin"],
                "tail_d0": zf_strict_res["tail_d0"],
            },
        },
        "stage_B_100pct_pured_nC_eq_0": {
            "all_pured_count": len(all_pured_ids),
            "violated_on_2ball_sw84": st_pured_sw84["violated"],
            "viol_by_deg_sw84": st_pured_sw84.get("viol_by_deg"),
            "violated_on_c586_r281": st_pured_c586["violated"],
            "viol_by_deg_c586_r281": st_pured_c586.get("viol_by_deg"),
            "violated_after_cramz_proximal_bundle": st_pb_all_pured["violated"],
            "viol_by_deg_after_cramz": st_pb_all_pured.get("viol_by_deg"),
            "cramz_parts_R": st_pb_all_pured.get("parts"),
            "strict_pass_100pct_pured": st_pb_all_pured["strict_pass"],
        },
        "stage_C_minimal_simple_C_under_cramz": min_c_cramz_info,
        "elapsed_sec": round(time.time() - t0, 2),
    }

    out_json_path = f"{OUT_DIR}/exp2_pured_r18_cramz_results.json"
    with open(out_json_path, "w") as f:
        json.dump(summary, f, indent=2)
    print(f"\n[DONE] Saved {out_json_path} in {time.time() - t0:.2f}s!")


def leaf_to_cands_items(d):
    return d.items()


if __name__ == "__main__":
    main()
