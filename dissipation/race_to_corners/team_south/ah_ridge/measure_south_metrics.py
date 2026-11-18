#!/usr/bin/env python3
"""Measure South Hill LP slack, rule firing density, config hit rate, and logOps across verified cert runs."""
import collections
import json
import math
import os
import sys

FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
sys.path.insert(0, FAM_CODE)
sys.path.insert(1, BEAT_DIR)
from parts import parse as parse_parts  # noqa: E402
from mir import mirror  # noqa: E402
import verify_compact_4ct as v4  # noqa: E402

OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/ah_ridge"


def check_mirror_closed(parts_list):
    by_key = collections.Counter()
    for p in parts_list:
        by_key[(p["hub"], p["w"], p["slots"])] += 1
    for (hub, w, slots), cnt in by_key.items():
        ms = mirror({"hub": hub, "w": w, "slots": slots}, t=2, hs=1, fan="with_spoke")
        if by_key[(hub, w, ms)] != cnt:
            return False
    return True


def measure_word_metrics(rules_path, cert_dir, max_d=11):
    """Measure rule firing density, ub0 slack, and min_margin on d=5..max_d words."""
    scale, parts = parse_parts(rules_path)
    mirror_ok = check_mirror_closed(parts)
    v4_parts = [(p["tag"], p["hub"], p["w"], [((a, b), (c, d), tuple(f)) for (a, b, c, d, f) in p["slots"]]) for p in parts]

    total_words = 0
    total_firings = 0
    ub0_le0_margins = []
    ub0_all = []

    for d in range(5, max_d + 1):
        cpath = os.path.join(cert_dir, "certs", f"cert_d{d}.jsonl")
        if not os.path.exists(cpath):
            continue
        # Sample up to 400 words per degree for fast exact firing density, or all if <= 400
        with open(cpath) as f:
            lines = [line for line in f if line.strip()]
        step = max(1, len(lines) // 400)
        for line in lines[::step]:
            rec = json.loads(line)
            link = [int(c) for c in rec["link"]]
            W = v4.Window2Ball(d, link)
            firings = 0
            init_p = 0
            init_m = 0
            for _, hub, w, subs in v4_parts:
                if W.d == hub:
                    for a in range(W.d):
                        inst = v4.fit_part(W, 0, subs, a)
                        if inst is not None:
                            firings += 1
                            if w > 0:
                                init_p += w
                            elif not inst[0]:
                                init_m += (-w)
                for i, L in enumerate(W.link):
                    if L == hub:
                        inst = v4.fit_part(W, 1 + i, subs, L - 2)
                        if inst is not None:
                            firings += 1
                            if w > 0 and not inst[0]:
                                init_p += w
                            elif w < 0:
                                init_m += (-w)
            ub0 = scale * (6 - d) + init_p - init_m
            total_words += 1
            total_firings += firings
            ub0_all.append(ub0)
            if ub0 <= 0:
                ub0_le0_margins.append(-ub0)

    return {
        "scale": scale,
        "parts": len(parts),
        "mirror_closed": mirror_ok,
        "sampled_words": total_words,
        "avg_firings_per_word": round(total_firings / max(1, total_words), 2),
        "firing_density": round(total_firings / max(1, total_words * len(parts)), 5),
        "ub0_min": min(ub0_all) if ub0_all else None,
        "ub0_median": sorted(ub0_all)[len(ub0_all) // 2] if ub0_all else None,
        "min_margin_ub0_le0": min(ub0_le0_margins) if ub0_le0_margins else None,
        "mean_margin_ub0_le0": round(sum(ub0_le0_margins) / len(ub0_le0_margins), 2) if ub0_le0_margins else None,
    }


def main():
    with open(os.path.join(OUT_DIR, "kc_pool_ring14.json")) as f:
        kc_data = json.load(f)
    kc_by_id = {r["id"]: r for r in kc_data["results"]}

    targets = [
        ("c1100_604", 1100, 604, "rules_c1100_604.txt", "active_c1100.txt", "cert_c1100_604"),
        ("c1476_487", 1476, 487, "rules_c1476_487.txt", "active_c1476.txt", "cert_c1476_487"),
        ("c1936_487", 1936, 487, "rules_c1936_487.txt", "active_c1936.txt", "cert_c1936_487"),
        ("c1936_850", 1936, 850, "rules_c1936_850.txt", "active_c1936.txt", "cert_c1936_850"),
        ("c2200_1000", 2200, 1000, "rules_c2200_1000.txt", "active_c2200.txt", "cert_c2200_1000"),
        ("c2400_1150", 2400, 1150, "rules_c2400_1150.txt", "active_c2400.txt", "cert_c2400_1150"),
    ]

    measured_points = []
    full_metrics = []
    for name, c_val, r_val, rfile, afile, cdir in targets:
        summ_path = os.path.join(OUT_DIR, cdir, "certs", "summary.json")
        if not os.path.exists(summ_path):
            print(f"Skipping {name} (no summary.json yet)")
            continue
        with open(summ_path) as f:
            summ = json.load(f)
        with open(os.path.join(OUT_DIR, afile)) as f:
            act_ids = [int(x.strip()) for x in f if x.strip()]

        tot_nodes = sum(d["dfs_nodes"] for d in summ["degrees"])
        tot_ub_leaves = sum(d["ub_leaves"] for d in summ["degrees"])
        tot_kill_leaves = sum(d["kill_leaves"] for d in summ["degrees"])
        tot_embs = sum(d["embs"] for d in summ["degrees"])
        tot_leaves = tot_ub_leaves + tot_kill_leaves
        hit_rate = tot_kill_leaves / max(1, tot_leaves)
        cfg_util = summ["distinct_configs_used"] / len(act_ids)

        # Reducibility ops from kc_pool_ring14.json
        kc_classes = sum(kc_by_id[cid]["classes"] for cid in act_ids if cid in kc_by_id)
        kc_ext = sum(kc_by_id[cid]["ext"] for cid in act_ids if cid in kc_by_id)
        kc_passes = sum(kc_by_id[cid]["classes"] * max(1, kc_by_id[cid]["passes"]) for cid in act_ids if cid in kc_by_id)

        wm = measure_word_metrics(os.path.join(OUT_DIR, rfile), os.path.join(OUT_DIR, cdir))

        # Total ops: discharging nodes * avg_firings_per_word + reducibility (classes + ext) * 1000 (or raw)
        # Note: dfs_nodes ~ 2.7e9, rule checks ~ dfs_nodes * 10 ~ 2.7e10 => log10 ~ 10.43!
        discharge_ops = tot_nodes * max(1.0, wm["avg_firings_per_word"])
        total_ops = discharge_ops + kc_classes + kc_ext
        log_ops = round(math.log10(max(1.0, total_ops)), 3)

        pt = {
            "cfgs": len(act_ids),
            "parts": summ["num_parts"],
            "logOps": log_ops,
            "label": name,
        }
        measured_points.append(pt)
        rec = {
            **pt,
            "mirror_closed": wm["mirror_closed"],
            "cert_secs": summ["total_secs"],
            "dfs_nodes": tot_nodes,
            "ub_leaves": tot_ub_leaves,
            "kill_leaves": tot_kill_leaves,
            "hit_rate": round(hit_rate, 5),
            "distinct_configs_used": summ["distinct_configs_used"],
            "cfg_utilization": round(cfg_util, 4),
            "embs": tot_embs,
            "kc_classes_sum": kc_classes,
            "kc_ext_sum": kc_ext,
            "kc_class_passes_sum": kc_passes,
            **wm,
        }
        full_metrics.append(rec)
        print(f"{name}: C={len(act_ids)}, R={summ['num_parts']}, Z={log_ops}, nodes={tot_nodes:,}, hit_rate={hit_rate:.4%}, cfg_util={cfg_util:.2%}, firings/word={wm['avg_firings_per_word']}")

    with open(os.path.join(OUT_DIR, "measured_points.json"), "w") as f:
        json.dump({"measured_points": measured_points}, f, indent=2)
    with open(os.path.join(OUT_DIR, "south_ridge_metrics.json"), "w") as f:
        json.dump({"metrics": full_metrics}, f, indent=2)
    print("Saved measured_points.json and south_ridge_metrics.json")


if __name__ == "__main__":
    main()
