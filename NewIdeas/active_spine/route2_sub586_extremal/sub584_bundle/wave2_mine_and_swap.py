#!/usr/bin/env python3
"""
Wave-2 `r = 13, 14` Universal & Near-Universal `(D u C_{|X|<=4})` Super-Configuration Miner
+ Surgical Cascade (`wave2_mine_and_swap.py`) inside `sub584_bundle/`.

Mines the untested `r = 13, 14` Tier-1 universal multi-hit candidates (`beyond the first 120 of r=13`)
and top low-residual `r = 13, 14` Tier-2 near-universal candidates (`<= 2` missed sample boxes across
pairs in `C = 583`), certifies exact 2-cone `check_pure_d_cert` / `check_pure_c_cert` + `check_c_rot`
on `4` workers, writes `wave2_pool_r14_dc.txt` + `wave2_custom_c_specs.json`, and cascades any closing
`2-for-1` / `3-for-1` / `1-for-0` drops onto `cascade_records.json` & `champion_active.txt`!
"""

from __future__ import annotations
import collections
from concurrent.futures import ProcessPoolExecutor
import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
sys.path.insert(0, str(PARENT))

from pure_tangle_kempe_exact import load_pool_confs  # noqa: E402
from verify_sub586 import FastCfgPy, check_rot_ok_py  # noqa: E402
import mine_dc_supers_r281 as md  # noqa: E402
import sub585_surgical_hunt as sh  # noqa: E402
import bundle_cascade_hunter as bch  # noqa: E402
import sniper_finisher as sf  # noqa: E402


def run_sep_with_pool(
    pool_path: Path,
    rules_path: Path,
    active_path: Path,
    cuts_out: Path,
    sum_out: Path,
    words_file: Optional[Path] = None,
    degs: Optional[str] = None,
    max_emit: int = 80,
) -> dict:
    cmd = [
        "nice", "-n", "5", str(bch.BIN_SEP),
        "--pool", str(pool_path),
        "--rules", str(rules_path),
        "--active", str(active_path),
        "--mode", "sep",
        "--no-ext",
        "--max-emit", str(max_emit),
        "--threads", "4",
        "--out", str(cuts_out),
        "--summary", str(sum_out),
    ]
    if words_file is not None:
        cmd.extend(["--words-file", str(words_file)])
    elif degs is not None:
        cmd.extend(["--degs", degs])
    p = subprocess.run(cmd, capture_output=True, text=True)
    if not sum_out.exists():
        return {"rc": p.returncode, "violated_boxes": -1}
    s = json.loads(sum_out.read_text())
    s["rc"] = p.returncode
    return s


def main() -> None:
    t_all = time.time()
    # Monkey-patch bch.POOL_PATH dynamically once wave2_pool_r14_dc.txt is created!
    base_pool = PARENT / "unified_pool_r14_dc.txt"
    confs_5704 = load_pool_confs(base_pool)
    existing_5704: Dict[md.DiskSig, int] = {}
    for cid, (meta, _) in enumerate(confs_5704):
        sg = md.canonical_rot_sig(meta["ring"], meta["m"], meta["rot"])
        if sg is not None and sg not in existing_5704:
            existing_5704[sg] = cid

    rec_file = HERE / "cascade_records.json"
    records = json.loads(rec_file.read_text())
    last_rec = records[-1]
    lp_act = Path(last_rec["active_path"]) if Path(last_rec["active_path"]).is_absolute() else (HERE / last_rec["active_path"])
    lp_rul = Path(last_rec["rules_path"]) if Path(last_rec["rules_path"]).is_absolute() else (HERE / last_rec["rules_path"])
    cur_active: Set[int] = {int(x) for x in lp_act.read_text().split()}
    cur_rules: Path = lp_rul

    prof_sum = json.loads((PARENT / "profile_586_summary.json").read_text())
    f1_words = {int(k): int(v) for k, v in prof_sum["forced1_words"].items()}
    f1_boxes = {int(k): int(v) for k, v in prof_sum["forced1_boxes"].items()}

    # Step 1: Stream forced boxes & thin-word index for `cur_active & [0..632]`
    t0 = time.time()
    cfg_thin_words: Dict[int, Set[Tuple[int, str]]] = collections.defaultdict(set)
    min_box_of: Dict[int, Tuple[int, int, str, List[List[int]]]] = {}
    div_boxes_of: Dict[int, Dict[Tuple[int, str], Tuple[int, int, str, List[List[int]]]]] = collections.defaultdict(dict)

    with (PARENT / "profile_586_k2.jsonl").open("r") as f:
        for ln in f:
            if not ln.strip():
                continue
            r = json.loads(ln)
            d, lstr, pt = int(r["d"]), str(r["link"]), r["pt"]
            wk = (d, lstr)
            for c in r["kS"]:
                cfg_thin_words[int(c)].add(wk)
            ks = [int(x) for x in r["kS"] if int(x) in cur_active]
            if len(ks) == 1:
                c = ks[0]
                ksz = 1 + sum(1 for ch in lstr if int(ch) <= 8) + sum(1 for _, v in pt if int(v) <= 8)
                cb = (ksz, d, lstr, pt)
                if c not in min_box_of or ksz < min_box_of[c][0]:
                    min_box_of[c] = cb
                if wk not in div_boxes_of[c] and len(div_boxes_of[c]) < 8:
                    div_boxes_of[c][wk] = cb
                elif wk in div_boxes_of[c] and ksz < div_boxes_of[c][wk][0]:
                    div_boxes_of[c][wk] = cb
    print(f"[Step 1] Streamed forced boxes for {len(min_box_of)} active RSST configs in {time.time()-t0:.2f}s!", flush=True)

    # Step 2: Enumerate `r <= 14` subpatches across `cur_active` (4 workers, ~9s)
    t1 = time.time()
    tasks = []
    boxes_by_c: Dict[int, list] = {}
    for c in sorted(min_box_of):
        bl = list(div_boxes_of[c].values())
        if min_box_of[c] not in bl:
            bl.append(min_box_of[c])
        bl.sort(key=lambda x: (x[0], x[1], x[2]))
        boxes_by_c[c] = bl[:6]
        tasks.append((c, f1_words.get(c, 999), boxes_by_c[c]))

    chain_hits: Dict[md.DiskSig, Set[int]] = collections.defaultdict(set)
    with ProcessPoolExecutor(max_workers=4) as ex:
        for cid, sigs_u in ex.map(md._worker_enum_config_boxes, tasks, chunksize=8):
            for sg in sigs_u:
                chain_hits[sg].add(cid)

    # Score ONLY novel signatures (`sg not in existing_5704`) OR external `[633..5429]` not yet C-tested!
    novel_cands: List[Tuple[int, int, int, md.DiskSig, List[int]]] = []
    for sg, cs in chain_hits.items():
        if len(cs) < 2:
            continue
        in_5704 = sg in existing_5704
        if in_5704 and existing_5704[sg] >= 5430:
            continue  # Already certified in Wave 1!
        if in_5704 and existing_5704[sg] < 633:
            continue
        r_s, m_s, rot_s = sg
        # If already in [633..5429], check if already D-reducible; if NOT D-reducible, test it for C_{|X|<=4}!
        fcfg = FastCfgPy(-1, {"ring": r_s, "m": m_s, "rot": [list(row) for row in rot_s]})
        miss_per_c = {}
        for c in cs:
            miss = sum(0 if md.sig_embeds_in_box(fcfg, db, lb, ptb, check_rot_ok_py) else 1 for _, db, lb, ptb in boxes_by_c[c])
            miss_per_c[c] = miss
        cs_sorted = sorted(cs, key=lambda c: (miss_per_c[c], f1_boxes.get(c, 9999)))
        best_pair_miss = miss_per_c[cs_sorted[0]] + miss_per_c[cs_sorted[1]]
        if best_pair_miss <= 2:
            # Prefer 0-miss (Tier-1 universal!), compact `(r - m)`, and low `f1_boxes`!
            box_est = f1_boxes.get(cs_sorted[0], 9999) + f1_boxes.get(cs_sorted[1], 9999)
            novel_cands.append((best_pair_miss, r_s - m_s, box_est, sg, cs_sorted[:4]))

    novel_cands.sort(key=lambda x: (x[0], x[1], x[2]))
    cert_slice = novel_cands[:160]
    print(
        f"[Step 2] Found {len(novel_cands)} untested <=2-miss multi-hit r<=14 candidates ({time.time()-t1:.2f}s); "
        f"certifying top {len(cert_slice)} via exact 2-cone (D u C_{{|X|<=4}}) + checkCRot on 4 workers...",
        flush=True,
    )

    t2 = time.time()
    batches = [[(j, cert_slice[j][3])] for j in range(len(cert_slice))]
    wave2_certified = []
    with ProcessPoolExecutor(max_workers=4) as ex:
        for bres in ex.map(md._worker_certify_batch, batches, chunksize=2):
            for cidx, sg, kind_dc, cspec in bres:
                if kind_dc is not None:
                    pmiss, _, best_b, _, hit_cs = cert_slice[cidx]
                    r_s, m_s, _ = sg
                    nm = f"w2_dc_{len(wave2_certified)}_r{r_s}_m{m_s}"
                    wave2_certified.append((nm, kind_dc, sg, cspec, hit_cs, pmiss))
                    print(f"  [WAVE2 CERTIFIED #{len(wave2_certified)}] {nm} ({kind_dc}, r={r_s}, m={m_s}) hits={hit_cs} miss={pmiss}", flush=True)
    print(f"[Step 2 Done] Certified {len(wave2_certified)} new Wave-2 `(D u C)` super-configs in {time.time()-t2:.2f}s!", flush=True)

    # Write `wave2_pool_r14_dc.txt` + `wave2_custom_c_specs.json` inside `sub584_bundle/`
    w2_pool_path = HERE / "wave2_pool_r14_dc.txt"
    w2_cspecs_path = HERE / "wave2_custom_c_specs.json"
    pool_adds = [(nm, ("C_merge" if knd == "C" else "D"), sg) for nm, knd, sg, _, _, _ in wave2_certified]
    base_n = md.write_augmented_pool(base_pool, w2_pool_path, pool_adds)
    w2_cspecs: Dict[str, list] = {}
    for off, (_, knd, _, cspec, _, _) in enumerate(wave2_certified):
        if knd == "C" and cspec is not None:
            w2_cspecs[str(base_n + off)] = [[[t, a] for t, a in cspec[0]], [[a, b] for a, b in cspec[1]]]
    w2_cspecs_path.write_text(json.dumps(w2_cspecs, indent=2))

    # Point `bch.POOL_PATH` to `w2_pool_path` if any new configs were added!
    if wave2_certified:
        bch.POOL_PATH = w2_pool_path
    confs_all = load_pool_confs(bch.POOL_PATH)
    fast_cfg_cache: Dict[int, FastCfgPy] = {}

    def get_fast_cfg(uid: int) -> FastCfgPy:
        if uid not in fast_cfg_cache:
            fast_cfg_cache[uid] = FastCfgPy(uid, confs_all[uid][0])
        return fast_cfg_cache[uid]

    # Step 3: Cascade newly certified Wave-2 super-swaps + `drop1_512` (22 iters!) + remaining clean candidates!
    cands_run: List[Tuple[str, List[int], List[int], int]] = []
    for off, (nm, _knd, _sg, _cspec, hit_cs, _pm) in enumerate(wave2_certified):
        uid = base_n + off
        for i in range(len(hit_cs)):
            for j in range(i + 1, len(hit_cs)):
                cands_run.append((f"w2_{uid}", [uid], [hit_cs[i], hit_cs[j]], 16))
        if len(hit_cs) >= 3:
            cands_run.append((f"w2tri_{uid}", [uid], hit_cs[:3], 16))

    # Also test `drop1_512` (which hit 8 boxes on D5-8 at S1 08!), `drop1_500`, `drop1_388`, `drop1_502`, `drop1_311`, `u5431`, `u5465`
    cands_run.extend([
        ("drop1_512", [], [512], 22),
        ("drop1_500", [], [500], 12),
        ("drop1_388", [], [388], 12),
        ("drop1_502", [], [502], 12),
        ("drop1_311", [], [311], 12),
        ("u5431", [5431], [99, 218], 16),
        ("u5465", [5465], [506, 554], 16),
        ("u5502", [5502], [397, 486], 14),
    ])

    global_hot_words: Set[Tuple[int, str]] = set(cfg_thin_words.get(299, set()))
    for r_prev in records:
        for c_dr in r_prev["dropped"]:
            global_hot_words.update(cfg_thin_words.get(int(c_dr), set()))

    succeeded = len(records) - 1
    used_wave2_pool = False

    for tag, raw_adds, raw_drops, miters in cands_run:
        if time.time() - t_all > 340:
            print("[TimeCap] Reached Wave-2 5.7m budget; stopping cleanly!", flush=True)
            break
        adds = [u for u in raw_adds if u not in cur_active]
        drops = [c for c in raw_drops if c in cur_active]
        if len(drops) <= len(adds):
            continue
        step_tag = f"s{succeeded+1:02d}_{tag}"
        s_degs = sh.seed_degs_for_drops(confs_all, drops)
        cand_active = (cur_active - set(drops)) | set(adds)
        fwords: Set[Tuple[int, str]] = set()
        for c in drops:
            fwords.update(cfg_thin_words.get(c, set()))

        ok, new_act_p, new_rul_p, new_set, st_info = sf.run_sniper_step(
            step_tag,
            cur_rules,
            len(cur_active),
            cand_active,
            added_fast_cfgs=[get_fast_cfg(u) for u in adds],
            seed_degs=s_degs,
            fast_screen_words=fwords,
            global_hot_words=global_hot_words,
            max_iters=miters,
            is_finalist=(miters >= 16),
        )
        if ok and new_act_p is not None and new_rul_p is not None:
            succeeded += 1
            act_dropped = sorted(cur_active - new_set)
            act_added = sorted(new_set - cur_active)
            if any(u >= 5704 for u in act_added):
                used_wave2_pool = True
            for c in act_dropped:
                global_hot_words.update(cfg_thin_words.get(c, set()))
            cur_active = new_set
            cur_rules = new_rul_p
            records.append({
                "step_idx": succeeded,
                "step": step_tag,
                "C": len(cur_active),
                "dropped": act_dropped,
                "added_uids": act_added,
                "added_names": [confs_all[u][0]["name"] for u in act_added],
                "active_path": new_act_p.name,
                "rules_path": new_rul_p.name,
                "pool_path": w2_pool_path.name if used_wave2_pool else "unified_pool_r14_dc.txt",
                "R": st_info["parts"],
                "scale_M": st_info["scale_M"],
                "max_cp": st_info["max_cp"],
                "tail_d0": st_info["tail_d0"],
            })
            rec_file.write_text(json.dumps(records, indent=2))
            (HERE / "champion_active.txt").write_text(new_act_p.read_text())
            (HERE / "champion_rules.txt").write_text(new_rul_p.read_text())

    (HERE / "wave2_mining_summary.json").write_text(json.dumps({
        "novel_le2_miss_candidates": len(novel_cands),
        "tested_candidates": len(cert_slice),
        "wave2_certified_count": len(wave2_certified),
        "wave2_certified": [
            {"uid": base_n + i, "name": nm, "kind": knd, "r": sg[0], "m": sg[1], "hits": hcs, "miss": pm}
            for i, (nm, knd, sg, _, hcs, pm) in enumerate(wave2_certified)
        ],
        "final_champion_C": len(cur_active),
        "used_wave2_pool": used_wave2_pool,
        "elapsed_s": round(time.time() - t_all, 2),
    }, indent=2))
    print(f"\n=== WAVE-2 COMPLETE: certified_new={len(wave2_certified)}, final C={len(cur_active)} ({time.time()-t_all:.1f}s) ===", flush=True)


if __name__ == "__main__":
    main()
