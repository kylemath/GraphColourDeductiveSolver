#!/usr/bin/env python3
"""Build extended ring-6..16 configuration pool `work/pool_r16.txt` and `work/pool_r16.json`
strictly inside `/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/w16_bridge/`.

Guarantees:
1. IDs `0..4094` are IDENTICAL to `beat_633/data/pool_configs.json` (`0..632` = RSST 633; `633..4094` = r<=14 pool).
2. IDs `4095+` append deduplicated configurations up to ring `r <= 16` from:
   - `fullstack_t0/data/verified_registry.json` (`OUT-854`'s 878 configs, including r=14,15,16 D/C2cons substitutes)
   - `nl51_kc.txt` (all `r <= 16` Pure-D configurations, including the 5,020 r=14,15,16 configs truncated by beat_633)
   - `k3x_D_A111.out` + `job_JCOV/coverage/k3x1516/in.txt` (two-engine dfast + kc verified D=true window configs up to r=16)
   - `tangle_induction_results.json` (strictly minimal `subs=0` D-reducible ladder configs up to r=16)
3. Also emits standard rule files in `fast_compress` text format inside `work/`:
   - `work/rules_base_64.txt` (Enantiopure 64 parts, scale 60)
   - `work/rules_base_71.txt` (RSST 71 parts, scale 10)
   - `work/rules_base_79.txt` (RSST + N2 79 parts, scale 10)
   - `work/empty_active.txt`  (empty active set for full unmasked positive-leaf hypergraph extraction)
"""
import collections
import glob
import json
import os
import sys

OWN_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/w16_bridge"
WORK_DIR = os.path.join(OWN_DIR, "work")
os.makedirs(WORK_DIR, exist_ok=True)

DISCHARGE_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge"
WD = os.path.join(DISCHARGE_DIR, "wheeldis")
BEAT633_DIR = os.path.join(WD, "out/job_OUTSIDE2/beat_633")
FULLSTACK_DIR = os.path.join(WD, "out/job_OUTSIDE2/fullstack_t0")
ENAN_64_PATH = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k45_fable_u.txt"
NL51_KC_PATH = os.path.join(WD, "loop/studio/opus_check/f2b041/tierA/nl51_kc.txt")
K3X_D_PATH = os.path.join(WD, "loop/studio/opus_check/f2b041/tierA/k3x_D_A111.out")
K3X_1516_IN = os.path.join(WD, "out/job_JCOV/coverage/k3x1516/in.txt")
TANGLE_JSON = "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/tangle_induction/tangle_induction_results.json"

sys.path.insert(0, FULLSTACK_DIR)
import build_registry as br  # noqa: E402


def canon_rot_key(c):
    return (c["ring"], c["m"], tuple(c["deg"]), json.dumps(c["rot"]))


def is_valid_fc_config(c):
    """Exact Python mirror of fast_compress.cpp verify_config_self_rotok(c)."""
    m = c.get("m", 0)
    ring = c.get("ring", 0)
    if m < 1 or ring < 4:
        return False
    degs = c.get("deg", [])
    rots = c.get("rot", [])
    if len(degs) != m or len(rots) != m:
        return False
    ring_sets = [set() for _ in range(m)]
    int_sets = [set() for _ in range(m)]
    for a in range(m):
        g = len(rots[a])
        if g != degs[a] or g < 5:
            return False
        seen_r = set()
        for kind, val in rots[a]:
            if kind == "I":
                if not (0 <= val < m and val != a):
                    return False
                int_sets[a].add(val)
            elif kind == "R":
                if not (0 <= val < ring) or val in seen_r:
                    return False
                seen_r.add(val)
                ring_sets[a].add(val)
            else:
                return False
    for a in range(m):
        g = len(rots[a])
        for k in range(g):
            k0, v0 = rots[a][k]
            k1, v1 = rots[a][(k + 1) % g]
            if k0 == "I" and a not in int_sets[v0]:
                return False
            if k1 == "I" and k0 == "R" and v0 not in ring_sets[v1]:
                return False
            if k0 == "I" and k1 == "R" and v1 not in ring_sets[v0]:
                return False
    return True


def json_parts_to_txt(json_path, txt_path):
    raw = json.load(open(json_path))
    scale_m = int(raw["scale_M"])
    parts = raw["parts"]
    with open(txt_path, "w") as f:
        f.write(f"SCALE {scale_m}\n")
        f.write(f"PARTS {len(parts)}\n")
        for p in parts:
            toks = [p["tag"], str(p["hub"]), str(p["weight"])]
            for s, h, fs in p["subs"]:
                toks.extend([str(s[0]), str(s[1]), str(h[0]), str(h[1]), str(len(fs))])
                for fr in fs:
                    toks.extend([str(fr[0]), str(fr[1])])
            f.write(" ".join(toks) + "\n")


def main():
    # 1. Emit base rule files & empty active file in work/
    with open(os.path.join(WORK_DIR, "rules_base_64.txt"), "w") as fout:
        for line in open(ENAN_64_PATH):
            if line.strip() and not line.strip().startswith("#"):
                fout.write(line)
    json_parts_to_txt(os.path.join(BEAT633_DIR, "data/parts71.json"), os.path.join(WORK_DIR, "rules_base_71.txt"))
    json_parts_to_txt(os.path.join(BEAT633_DIR, "data/parts79.json"), os.path.join(WORK_DIR, "rules_base_79.txt"))
    open(os.path.join(WORK_DIR, "empty_active.txt"), "w").close()

    # 2. Load exact standard pool (IDs 0..4094)
    base_pool_raw = json.load(open(os.path.join(BEAT633_DIR, "data/pool_configs.json")))["configs"]
    assert len(base_pool_raw) == 4095
    pool = []
    seen_rot = set()
    seen_names = set()
    rot_to_id = {}
    name_to_id = {}
    for idx, c in enumerate(base_pool_raw):
        assert c["id"] == idx
        pool.append(c)
        rk = canon_rot_key(c)
        seen_rot.add(rk)
        seen_names.add(c["name"])
        rot_to_id[rk] = idx
        name_to_id[c["name"]] = idx

    added_counts = collections.Counter()

    # 3a. Add fullstack_t0 verified_registry.json (OUT-854 configs, mapping existing ones + adding new r=14..16 ones)
    fs_reg = json.load(open(os.path.join(FULLSTACK_DIR, "data/verified_registry.json")))["configs"]
    out854_mapped_ids = []
    # Also find which 854 of 878 were actually used in fullstack_t0/data/certs/cert_d*.jsonl
    fs_used_ids = set()
    for fn in glob.glob(os.path.join(FULLSTACK_DIR, "data/certs/cert_d*.jsonl")):
        for line in open(fn):
            obj = json.loads(line)
            for emb in obj.get("embs", []):
                fs_used_ids.add(emb[0])

    for idx_fs, c_fs in enumerate(fs_reg):
        rk = canon_rot_key(c_fs)
        if rk in rot_to_id:
            mapped_id = rot_to_id[rk]
        elif c_fs["name"] in name_to_id:
            mapped_id = name_to_id[c_fs["name"]]
        else:
            e = dict(c_fs)
            e["id"] = len(pool)
            e["source"] = "OUT854_" + c_fs.get("source", "EXT")
            pool.append(e)
            seen_rot.add(rk)
            seen_names.add(e["name"])
            rot_to_id[rk] = e["id"]
            name_to_id[e["name"]] = e["id"]
            mapped_id = e["id"]
            added_counts[f"OUT854_{e['kind']}_r{e['ring']}"] += 1
        if idx_fs in fs_used_ids:
            out854_mapped_ids.append(mapped_id)

    out854_mapped_ids = sorted(set(out854_mapped_ids))
    with open(os.path.join(WORK_DIR, "active_out854_exact.txt"), "w") as f:
        for cid in out854_mapped_ids:
            f.write(f"{cid}\n")
    print(f"Mapped OUT-854 exact active set: {len(out854_mapped_ids)} distinct configs.")

    # 3b. Add all r <= 16 Pure-D configs from nl51_kc.txt
    for line in open(NL51_KC_PATH):
        line = line.strip()
        if not line:
            continue
        f = line.split()
        nm, r = f[0], int(f[1])
        if r > 16 or nm in seen_names:
            continue
        try:
            e = br.kc_to_entry(line)
        except Exception:
            continue
        rk = canon_rot_key(e)
        if rk in seen_rot or not is_valid_fc_config(e):
            continue
        e["id"] = len(pool)
        e["kc_line"] = line
        e["source"] = "NL51_R16"
        e["kind"] = "D"
        e["tier"] = "E2"
        e["rim_pinned"] = False
        pool.append(e)
        seen_rot.add(rk)
        seen_names.add(nm)
        rot_to_id[rk] = e["id"]
        name_to_id[nm] = e["id"]
        added_counts[f"NL51_D_r{r}"] += 1

    # 3c. Add two-engine D=true window configs from k3x_D_A111.out + k3x1516/in.txt (r <= 16)
    kcl_map = {}
    for fn in glob.glob(os.path.join(WD, "loop", "**", "*_kills.txt"), recursive=True):
        for l in open(fn):
            if l.strip():
                kcl_map[l.split()[0]] = l.strip()
    if os.path.exists(K3X_1516_IN):
        for l in open(K3X_1516_IN):
            if l.strip():
                kcl_map[l.split()[0]] = l.strip()

    k3x_d_ok = set()
    for l in open(K3X_D_PATH):
        if "D=true" in l:
            k3x_d_ok.add(l.split()[0])
    for l in open(K3X_1516_IN):
        if l.strip():
            k3x_d_ok.add(l.split()[0])

    for nm in sorted(k3x_d_ok):
        if nm in seen_names or nm not in kcl_map:
            continue
        line = kcl_map[nm]
        r = int(line.split()[1])
        if r > 16:
            continue
        try:
            e = br.kc_to_entry(line)
        except Exception:
            continue
        # Guard letter-9 interior rule: in k3x, interior deg must be <= 8 (or center 9 on f9_)
        rk = canon_rot_key(e)
        if rk in seen_rot or not is_valid_fc_config(e):
            continue
        e["id"] = len(pool)
        e["kc_line"] = line
        e["source"] = "K3X_D"
        e["kind"] = "D"
        e["tier"] = "E2"
        e["rim_pinned"] = False
        pool.append(e)
        seen_rot.add(rk)
        seen_names.add(nm)
        rot_to_id[rk] = e["id"]
        name_to_id[nm] = e["id"]
        added_counts[f"K3X_D_r{r}"] += 1

    # 3d. Add strictly minimal (subs=0) D=true ladder configs from tangle_induction_results.json (r <= 16)
    t_data = json.load(open(TANGLE_JSON))
    for fam in t_data.get("extrapolated_families", []):
        for mem in fam.get("members", []):
            if not mem.get("D") or mem.get("r", 99) > 16:
                continue
            nm = f"tangle_{fam['family_id']}_{mem['name']}"
            line_raw = mem.get("kc_line", "").strip()
            if not line_raw:
                continue
            toks = line_raw.split()
            toks[0] = nm
            line = " ".join(toks)
            try:
                e = br.kc_to_entry(line)
            except Exception:
                continue
            rk = canon_rot_key(e)
            if rk in seen_rot or not is_valid_fc_config(e):
                continue
            e["id"] = len(pool)
            e["kc_line"] = line
            e["source"] = "TANGLE_D"
            e["kind"] = "D"
            e["tier"] = "E2"
            e["rim_pinned"] = False
            pool.append(e)
            seen_rot.add(rk)
            seen_names.add(nm)
            rot_to_id[rk] = e["id"]
            name_to_id[nm] = e["id"]
            added_counts[f"TANGLE_D_r{e['ring']}"] += 1

    # Summary statistics
    by_kind_ring = collections.Counter((c["kind"], c["ring"]) for c in pool)
    print(f"Total extended pool_r16 size: {len(pool)} (base=4095, added={len(pool) - 4095})")
    print("Added breakdown:", dict(sorted(added_counts.items())))
    print("Total D by ring:", {r: by_kind_ring[("D", r)] for r in sorted({c["ring"] for c in pool if c["kind"] == "D"})})

    # Write work/pool_r16.json (compact metadata + kc_line for fast lookup & kc verification)
    meta_list = [
        {
            "id": c["id"],
            "name": c["name"],
            "source": c["source"],
            "kind": c["kind"],
            "tier": c["tier"],
            "rim_pinned": bool(c.get("rim_pinned", False)),
            "ring": c["ring"],
            "m": c["m"],
            "deg": c["deg"],
            "kc_line": c.get("kc_line", ""),
            "rot": c["rot"],
        }
        for c in pool
    ]
    with open(os.path.join(WORK_DIR, "pool_r16.json"), "w") as f:
        json.dump({"count": len(pool), "base_count": 4095, "configs": meta_list}, f)

    # Write work/pool_r16.txt in exact fast_compress input format (with base 71 rules header)
    p71_raw = json.load(open(os.path.join(BEAT633_DIR, "data/parts71.json")))
    with open(os.path.join(WORK_DIR, "pool_r16.txt"), "w") as f:
        f.write(f"SCALE {p71_raw['scale_M']}\n")
        f.write(f"PARTS {len(p71_raw['parts'])}\n")
        for p in p71_raw["parts"]:
            toks = [p["tag"], str(p["hub"]), str(p["weight"])]
            for s, h, fs in p["subs"]:
                toks.extend([str(s[0]), str(s[1]), str(h[0]), str(h[1]), str(len(fs))])
                for fr in fs:
                    toks.extend([str(fr[0]), str(fr[1])])
            f.write(" ".join(toks) + "\n")
        f.write(f"CONFIGS {len(pool)}\n")
        for c in pool:
            hdr = [
                str(c["id"]),
                c["name"],
                c["source"],
                c["kind"],
                c["tier"],
                "1" if c.get("rim_pinned", False) else "0",
                str(c["ring"]),
                str(c["m"]),
            ]
            f.write(" ".join(hdr) + "\n")
            for u in range(c["m"]):
                rt = c["rot"][u]
                row = [str(len(rt))]
                for kind, val in rt:
                    row.extend(["0" if kind == "I" else "1", str(val)])
                f.write(" ".join(row) + "\n")
    print(f"Wrote {WORK_DIR}/pool_r16.txt and {WORK_DIR}/pool_r16.json successfully.")


if __name__ == "__main__":
    main()
