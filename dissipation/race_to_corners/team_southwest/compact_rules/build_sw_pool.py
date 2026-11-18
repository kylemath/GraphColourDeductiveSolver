#!/usr/bin/env python3
"""
Step 1: Audit pool_4095, nl51_kc (r <= 14), and tangle_induction D-ladders
for strictly minimal (subs == 0) Pure-D configurations using fast anchored P -> G matching.
"""
from collections import Counter
import json
import os
import sys
import time

FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
FULLSTACK_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/fullstack_t0"
)
BEAT_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
)
TANGLE_JSON = "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/tangle_induction/tangle_induction_results.json"
NL51_KC = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/loop/studio/opus_check/s39o/nl51_kc.txt"
)
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/compact_rules"

sys.path.insert(0, FAM_CODE)
sys.path.insert(1, FULLSTACK_DIR)

from canon import cfg_from_pool, full_code  # noqa: E402
import build_registry as br  # noqa: E402


def unoriented_fc(c_dict):
    fc0 = full_code(c_dict, False)
    fc1 = full_code(c_dict, True)
    if fc0 is None:
        return None
    return min(fc0, fc1)


def prepare_template(rc, fc, cid):
    m = rc["m"]
    deg = rc["deg"]
    adj_sets = [set(x) for x in rc["irot"]]
    # Connected search order starting at rarest/highest degree
    vis = [False] * m
    best0 = max(range(m), key=lambda u: (deg[u], len(adj_sets[u])))
    order = [best0]
    vis[best0] = True
    anchors = [-1]
    prev_adj_flags = [[]]
    while len(order) < m:
        best_u = -1
        best_sc = (-1, -1)
        for u in range(m):
            if vis[u]:
                continue
            conn = sum(1 for nb in adj_sets[u] if vis[nb])
            sc = (conn, deg[u])
            if sc > best_sc:
                best_sc = sc
                best_u = u
        anc = -1
        flags = []
        for idx, prev_u in enumerate(order):
            is_e = prev_u in adj_sets[best_u]
            flags.append((idx, is_e))
            if is_e and anc == -1:
                anc = idx
        order.append(best_u)
        anchors.append(anc)
        prev_adj_flags.append(flags)
        vis[best_u] = True

    dcnt = [0] * 16
    for d in deg:
        if d < 16:
            dcnt[d] += 1
    return {
        "cid": cid,
        "m": m,
        "deg": deg,
        "dcnt": dcnt,
        "order": order,
        "anchors": anchors,
        "prev_adj_flags": prev_adj_flags,
        "fc": fc,
    }


def has_proper_pool_subconfig(rc, templates_by_m):
    mG = rc["m"]
    degG = rc["deg"]
    irotG = rc["irot"]
    adjG = [set(x) for x in irotG]
    adjG_list = [ sorted(s) for s in adjG ]
    dcntG = [0] * 16
    verts_by_deg = {}
    for u, d in enumerate(degG):
        if d < 16:
            dcntG[d] += 1
        verts_by_deg.setdefault(d, []).append(u)

    for mP in sorted(templates_by_m.keys()):
        if mP >= mG:
            break
        for T in templates_by_m[mP]:
            # Fast degree multiset dominance check
            dcP = T["dcnt"]
            ok_d = True
            for d in (5, 6, 7, 8, 9, 10, 11, 12):
                if dcP[d] > dcntG[d]:
                    ok_d = False
                    break
            if not ok_d:
                continue

            order = T["order"]
            anchors = T["anchors"]
            pflags = T["prev_adj_flags"]
            degP = T["deg"]
            phi = [-1] * mP
            used = [False] * mG

            def dfs(k):
                if k == mP:
                    # Verify planar induced cyclic rotation matches T["fc"]!
                    verts = sorted(phi)
                    vmap = {u: idx for idx, u in enumerate(verts)}
                    irot_sub = [[vmap[w] for w in irotG[u] if w in vmap] for u in verts]
                    deg_sub = [degG[u] for u in verts]
                    return unoriented_fc({"m": mP, "deg": deg_sub, "irot": irot_sub}) == T["fc"]

                uP = order[k]
                req_d = degP[uP]
                anc_k = anchors[k]
                cands = verts_by_deg.get(req_d, ()) if anc_k == -1 else adjG_list[phi[anc_k]]
                fl_k = pflags[k]
                for vG in cands:
                    if used[vG] or degG[vG] != req_d:
                        continue
                    ag = adjG[vG]
                    ind_ok = True
                    for prev_k, must_e in fl_k:
                        if (phi[prev_k] in ag) != must_e:
                            ind_ok = False
                            break
                    if not ind_ok:
                        continue
                    phi[k] = vG
                    used[vG] = True
                    if dfs(k + 1):
                        return True
                    used[vG] = False
                return False

            if dfs(0):
                return True
    return False


def entry_to_pool_txt_block(cid, name, source, kind, tier, rim_pinned, ent):
    lines = [f"{cid} {name} {source} {kind} {tier} {rim_pinned} {ent['ring']} {ent['m']}"]
    for u in range(ent["m"]):
        g = ent["deg"][u]
        parts = [str(g)]
        for k_str, val in ent["rot"][u]:
            k_int = 0 if k_str == "I" else 1
            parts.append(f"{k_int} {val}")
        lines.append(" ".join(parts))
    return "\n".join(lines)


def main():
    t0 = time.time()
    with open(f"{BEAT_DIR}/data/pool_configs.json") as f:
        pdata = json.load(f)
    cfgs = pdata["configs"]
    assert len(cfgs) == 4095

    with open(f"{BEAT_DIR}/data/pool_input.txt") as f:
        raw_lines = [ln.rstrip("\n") for ln in f]

    idx_configs = next(i for i, ln in enumerate(raw_lines) if ln.startswith("CONFIGS "))
    header_lines = raw_lines[:idx_configs]
    pos = idx_configs + 1
    meta_4095 = []
    for cid in range(4095):
        toks = raw_lines[pos].split()
        assert int(toks[0]) == cid
        m_v = int(toks[7])
        meta_4095.append({
            "id": cid,
            "name": toks[1],
            "source": toks[2],
            "kind": toks[3],
            "tier": toks[4],
            "rim_pinned": int(toks[5]),
            "ring": int(toks[6]),
            "m": m_v,
        })
        pos += 1 + m_v

    rcfgs = []
    pool_fc_map = {}
    templates_by_m = {}
    for cid, c in enumerate(cfgs):
        c_copy = dict(c)
        c_copy["kind"] = meta_4095[cid]["kind"]
        rc = cfg_from_pool(c_copy)
        rcfgs.append(rc)
        fc = unoriented_fc(rc)
        assert fc is not None
        if fc not in pool_fc_map:
            pool_fc_map[fc] = cid
            tmpl = prepare_template(rc, fc, cid)
            templates_by_m.setdefault(rc["m"], []).append(tmpl)

    print(f"[Step 1a] Built {len(pool_fc_map)} unique pool templates in {time.time()-t0:.2f}s")

    t1 = time.time()
    rsst_kinds = Counter(meta_4095[i]["kind"] for i in range(633))
    ext_kinds = Counter(meta_4095[i]["kind"] for i in range(633, 4095))

    rsst_subs0_d = [
        cid for cid in range(633)
        if meta_4095[cid]["kind"] == "D" and not has_proper_pool_subconfig(rcfgs[cid], templates_by_m)
    ]
    ext_pured_all = [cid for cid in range(633, 4095) if meta_4095[cid]["kind"] == "D"]
    ext_pured_subs0 = [cid for cid in ext_pured_all if not has_proper_pool_subconfig(rcfgs[cid], templates_by_m)]
    ext_pured_subs_gt0 = [cid for cid in ext_pured_all if cid not in set(ext_pured_subs0)]

    print(f"[Step 1b] Audited subs==0 across 4,095 pool configs in {time.time()-t1:.2f}s!")
    print(f"  RSST 0..632 D with subs==0: {len(rsst_subs0_d)} / {rsst_kinds['D']}")
    print(f"  Ext 633..4094 Pure-D total: {len(ext_pured_all)}")
    print(f"  Ext 633..4094 Pure-D STRICT subs==0: {len(ext_pured_subs0)} (subs>0: {len(ext_pured_subs_gt0)})")
    ring_hist_4095 = Counter(meta_4095[cid]["ring"] for cid in ext_pured_subs0)
    print(f"  Ext Pure-D subs==0 ring histogram: {dict(sorted(ring_hist_4095.items()))}")

    # Harvest r <= 14 strictly minimal (subs == 0) Pure-D configs from tangle_induction D-ladders and nl51_kc.txt
    extra_entries = []
    seen_fc = set(pool_fc_map.keys())

    if os.path.exists(TANGLE_JSON):
        with open(TANGLE_JSON) as f:
            tdata = json.load(f)
        fams = tdata.get("extrapolated_families", tdata.get("families", []))
        if isinstance(fams, dict):
            fams = list(fams.values())
        added_tangle = 0
        for fam in fams:
            steps = fam.get("steps", fam.get("members", []))
            for st in steps:
                if st.get("D") is True and st.get("ring", 99) <= 15 and "kc_line" in st:
                    ent = br.kc_to_entry(st["kc_line"])
                    if max(ent["deg"]) > 8 or min(ent["deg"]) < 5:
                        continue
                    ent["kind"] = "D"
                    rc = cfg_from_pool(ent)
                    fc = unoriented_fc(rc)
                    if fc is not None and fc not in seen_fc:
                        if not has_proper_pool_subconfig(rc, templates_by_m):
                            seen_fc.add(fc)
                            extra_entries.append((st.get("name", f"tangle_{added_tangle}"), "TANGLE_SUBS0_D", st["kc_line"], ent))
                            added_tangle += 1
        print(f"  Added {added_tangle} new subs==0 Pure-D ladder configs from tangle_induction_results.json")

    added_nl14 = 0
    with open(NL51_KC) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            toks = line.split()
            r_val = int(toks[1])
            if r_val != 14:
                continue
            ent = br.kc_to_entry(line)
            if max(ent["deg"]) > 8 or min(ent["deg"]) < 5:
                continue
            ent["kind"] = "D"
            rc = cfg_from_pool(ent)
            fc = unoriented_fc(rc)
            if fc is None or fc in seen_fc:
                continue
            if not has_proper_pool_subconfig(rc, templates_by_m):
                seen_fc.add(fc)
                extra_entries.append((toks[0], "NL51_R14_SUBS0_D", line, ent))
                added_nl14 += 1

    print(f"  Added {added_nl14} new r=14 subs==0 Pure-D configs from nl51_kc.txt (total elapsed {time.time()-t0:.2f}s)")

    with open(f"{OUT_DIR}/pured_subs0_ids_4095.txt", "w") as f:
        for cid in ext_pured_subs0:
            f.write(f"{cid}\n")

    with open(f"{OUT_DIR}/pured_all_ids_4095.txt", "w") as f:
        for cid in ext_pured_all:
            f.write(f"{cid}\n")

    # Also write expanded subs0 IDs list (ext_pured_subs0 + 4095..4095+len(extra)-1)
    with open(f"{OUT_DIR}/pured_subs0_ids_expanded.txt", "w") as f:
        for cid in ext_pured_subs0:
            f.write(f"{cid}\n")
        for idx in range(len(extra_entries)):
            f.write(f"{4095 + idx}\n")

    total_exp = 4095 + len(extra_entries)
    with open(f"{OUT_DIR}/sw_pool_expanded.txt", "w") as f:
        for ln in header_lines:
            f.write(ln + "\n")
        f.write(f"CONFIGS {total_exp}\n")
        for ln in raw_lines[idx_configs + 1:]:
            f.write(ln + "\n")
        for idx, (nm, src, kc_ln, ent) in enumerate(extra_entries):
            cid = 4095 + idx
            f.write(entry_to_pool_txt_block(cid, nm, src, "D", "SUBS0", 0, ent) + "\n")

    with open(f"{OUT_DIR}/extra_r14_kc_map.json", "w") as f:
        json.dump(
            [
                {"id": 4095 + idx, "name": nm, "source": src, "ring": ent["ring"], "m": ent["m"], "kc_line": kc_ln}
                for idx, (nm, src, kc_ln, ent) in enumerate(extra_entries)
            ],
            f,
            indent=2,
        )

    audit = {
        "elapsed_s": round(time.time() - t0, 2),
        "rsst_633_kinds": dict(rsst_kinds),
        "rsst_633_subs0_d_count": len(rsst_subs0_d),
        "ext_4095_kinds": dict(ext_kinds),
        "ext_4095_pured_total": len(ext_pured_all),
        "ext_4095_pured_subs0": len(ext_pured_subs0),
        "ext_4095_pured_subs_gt0": len(ext_pured_subs_gt0),
        "ext_4095_pured_subs0_ring_hist": {str(k): v for k, v in sorted(ring_hist_4095.items())},
        "extra_r14_subs0_count": len(extra_entries),
        "expanded_pool_total": total_exp,
    }
    with open(f"{OUT_DIR}/sw_pool_audit.json", "w") as f:
        json.dump(audit, f, indent=2)
    print("[DONE] Saved sw_pool_audit.json, pured_subs0_ids_4095.txt, pured_subs0_ids_expanded.txt, sw_pool_expanded.txt")


if __name__ == "__main__":
    main()
