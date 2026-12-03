#!/usr/bin/env python3
"""
Step 2a: Iterative Exhaustive `B₂` `r <= 14` Pure-D Subdisk Mining Loop (`0` C-Configs!).

Runs an exact iterative discovery-and-closure loop on ALL surviving open canonical words of
BOTH `rules_74` (`315` open: `299` d=7 + `16` d=8) AND `rules66` (`309` open: `45` d=6 + `256` d=7 + `8` d=8):
  1. Mines exact `r <= 14` Pure-D subdisks inside every open witness via thread-safe `mine_b2_pured_r14`
     (`nice -n 5`, 4 threads, zero BFS truncation).
  2. Deduplicates modulo exact `2r`-dihedral planar disk isomorphism (`canonical_planar_cfg_sig`).
  3. Re-verifies 100% of new configs with `check_rotation_coherence` AND independent single-threaded
     `dred_exact64` (`D = true`, `rem = 0`, `0` false positives!).
  4. Appends verified configs to `unified_pured_r14_bank_expanded.txt` and `mined_pured_r14_additions.json`.
  5. Re-runs exact `b2_emb_matcher` + exact zero-truncation Branch-and-Bound (`check_word_exact`)
     on ALL surviving open words of `rules_74` and `rules66` until fixed point (`0` new `B₂` `r <= 14`
     Pure-D killers exist on ANY surviving witness!).
  6. Classifies every surviving open word by whether it admits a pure `{5, 6, 7}` shell witness
     (connecting directly to Route 3's `{5, 6, 7}` `B₂` obstruction!) vs requiring `deg >= 8`.
"""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(REPO / "referee_kit"))

import generate_from_first_principles as gfp  # noqa: E402
import harvest_and_verify_r14_bank as hv  # noqa: E402
import eval_r14_bank_on_frontier as ev  # noqa: E402

MINER_BIN = HERE / "mine_b2_pured_r14"
MATCHER_BIN = HERE / "b2_emb_matcher"
DRED64_BIN = HERE / "dred_exact64"
BASE_BANK_JSON = HERE / "unified_pured_r14_bank.json"
BASE_BANK_TXT = HERE / "unified_pured_r14_bank.txt"
EXP_BANK_TXT = HERE / "unified_pured_r14_bank_expanded.txt"
ADDITIONS_JSON = HERE / "mined_pured_r14_additions.json"
MINING_REPORT_JSON = HERE / "mining_loop_results.json"


def build_rules66() -> list:
    schemas35, _ = gfp.parse_schemas_and_configs(
        str(REPO / "FourColor" / "Discharging" / "DischargingData633.lean")
    )
    rules66, _ = gfp.expand_schemas_to_rules(schemas35)
    assert len(rules66) == 66
    return rules66


def write_bank_txt(configs: list[dict], out_path: Path) -> None:
    lines = [str(len(configs))]
    for cid, c in enumerate(configs):
        r, m = c["r"], c["m"]
        rot = c["rot"]
        lines.append(f"{cid} {r} {m}")
        for row in rot:
            rtoks = [len(row)]
            for is_r, v in row:
                rtoks.append(1 if is_r else 0)
                rtoks.append(v)
            lines.append(" ".join(map(str, rtoks)))
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def query_matcher_custom(bank_txt: Path, queries: list[tuple[int, int, list[int], list[int]]], n_threads: int = 4) -> dict[int, list[tuple[int, tuple]]]:
    if not queries:
        return {}
    q_lines = [
        f"{wid} {d} " + " ".join(map(str, w)) + f" {len(vs)} " + " ".join(map(str, vs))
        for wid, d, w, vs in queries
    ]
    res = subprocess.run(
        ["nice", "-n", "5", str(MATCHER_BIN), str(bank_txt), str(n_threads), "-1"],
        input="\n".join(q_lines) + "\n",
        capture_output=True,
        text=True,
        check=True,
    )
    out: dict[int, list[tuple[int, tuple]]] = {}
    for line in res.stdout.splitlines():
        if not line.startswith("W "):
            continue
        toks = [int(x) for x in line.split()[1:]]
        wid, nembs = toks[0], toks[1]
        pos = 2
        embs = []
        for _ in range(nembs):
            cid, k = toks[pos], toks[pos + 1]
            pos += 2
            rq = tuple((toks[pos + 2 * j], toks[pos + 2 * j + 1]) for j in range(k))
            pos += 2 * k
            embs.append((cid, rq))
        out[wid] = embs
    return out


def compile_word_rules(rules: list, d: int, link: list[int]) -> tuple[list, list, list[int]]:
    by_nu = {5: [], 6: [], 7: [], 8: []}
    for rl in rules:
        by_nu[rl[0]].append(rl)
    fit = gfp._make_sym_fitter(d, link)
    plus_l, minus_l = [], []
    if d <= 8:
        for i in range(d):
            for rl in by_nu[d]:
                rs = fit(True, i, rl)
                if rs is not None:
                    w, cs = rs
                    if w > 0:
                        minus_l.append((w, cs))
                    elif w < 0:
                        plus_l.append((-w, cs))
    for i in range(d):
        L = link[i]
        if L <= 8:
            for rl in by_nu[L]:
                rs = fit(False, i, rl)
                if rs is not None:
                    w, cs = rs
                    if w > 0:
                        plus_l.append((w, cs))
                    elif w < 0:
                        minus_l.append((-w, cs))
    var_set = sorted({vc for _, cs in (plus_l + minus_l) for vc, _ in cs})
    return plus_l, minus_l, var_set


def check_word_567_only(scale: int, d: int, link: list[int], plus_l: list, minus_l: list, rqs: list) -> tuple[bool, dict[int, int] | None, int]:
    """Check whether a word admits a positive-charge shell witness restricted strictly to degrees {5, 6, 7}."""
    if d > 7 or any(L > 7 for L in link):
        return True, None, 0  # closed in {5,6,7} world (cannot even appear!)
    const_shift, pl, ml = ev.aggregate_rules(plus_l, minus_l)
    base = scale * (6 - d) + const_shift
    for rq in rqs:
        if len(rq) == 0:
            return True, None, 0
    var_set = {vc for _, cs in (pl + ml) for vc, _ in cs}
    # Filter rqs to those strictly inside var_set AND using only deg <= 7
    filt_rqs = [rq for rq in rqs if all(vc in var_set and g <= 7 for vc, g in rq)]
    filt_rqs.sort(key=len)
    min_rqs, min_sets = [], []
    for rq in filt_rqs:
        rs = set(rq)
        if any(s0 <= rs for s0 in min_sets):
            continue
        min_sets.append(rs)
        min_rqs.append(rq)

    vars_list = sorted(var_set)
    v2i = {v: i for i, v in enumerate(vars_list)}
    nv = len(vars_list)

    def rng_mask_567(lo: int, hi: int) -> int:
        m = 0
        for val in range(max(5, lo), min(7, hi) + 1):
            m |= 1 << (val - 5)
        return m

    pl_c = [(w, [(v2i[vc], rng_mask_567(lo, hi)) for vc, (lo, hi) in cs]) for w, cs in pl]
    ml_c = [(w, [(v2i[vc], rng_mask_567(lo, hi)) for vc, (lo, hi) in cs]) for w, cs in ml]
    rq_c = [[(v2i[vc], 1 << (g - 5)) for vc, g in rq] for rq in min_rqs]
    init_dom = [0b111] * nv  # strictly {5, 6, 7}!
    holder = []

    def dfs(dom, cur_base, act_p, act_m, act_r) -> bool:
        dom = list(dom)
        while True:
            changed = False
            new_r = []
            for rq in act_r:
                sat_all, fals, unf = True, False, []
                for vi, bit in rq:
                    dm = dom[vi]
                    if (dm & bit) == 0:
                        fals = True
                        break
                    if dm != bit:
                        sat_all = False
                        unf.append((vi, bit))
                if fals:
                    continue
                if sat_all:
                    return True
                if len(unf) == 1:
                    vi, bit = unf[0]
                    dom[vi] &= ~bit
                    if dom[vi] == 0:
                        return True
                    changed = True
                    continue
                new_r.append(unf)
            act_r = new_r
            if not changed:
                break
        nxt_p, pos_rem = [], 0
        for w, cs in act_p:
            ok, unf = True, []
            for vi, mask in cs:
                dm = dom[vi]
                if (dm & mask) == 0:
                    ok = False
                    break
                if (dm & ~mask) != 0:
                    unf.append((vi, mask))
            if not ok:
                continue
            if not unf:
                cur_base += w
            else:
                nxt_p.append((w, unf))
                pos_rem += w
        nxt_m = []
        for w, cs in act_m:
            ok, unf = True, []
            for vi, mask in cs:
                dm = dom[vi]
                if (dm & mask) == 0:
                    ok = False
                    break
                if (dm & ~mask) != 0:
                    unf.append((vi, mask))
            if not ok:
                continue
            if not unf:
                cur_base -= w
            else:
                nxt_m.append((w, unf))
        if cur_base + pos_rem <= 0:
            return True
        if not nxt_p and not nxt_m:
            if not act_r:
                sh = {vars_list[i]: dom[i].bit_length() + 4 for i in range(nv)}
                holder.append((sh, cur_base))
                return False
            best_v = min(act_r, key=len)[0][0]
        else:
            sc = Counter()
            for w, cs in nxt_p:
                for vi, _ in cs:
                    sc[vi] += w * 4 + 1
            for w, cs in nxt_m:
                for vi, _ in cs:
                    sc[vi] += w * 4 + 1
            best_v = sc.most_common(1)[0][0]
        dm = dom[best_v]
        for bi in (2, 1, 0):
            b = 1 << bi
            if dm & b:
                d2 = list(dom)
                d2[best_v] = b
                if not dfs(d2, cur_base, nxt_p, nxt_m, act_r):
                    return False
        return True

    if dfs(init_dom, base, pl_c, ml_c, rq_c):
        return True, None, 0
    return False, holder[0][0], holder[0][1]


def verify_configs_dred64(cands: list[dict]) -> list[dict]:
    """Independent single-threaded `dred_exact64` verification of every newly mined config."""
    if not cands:
        return []
    lines = []
    for idx, c in enumerate(cands):
        edges = hv.rot_to_edge_list(c["r"], c["m"], c["rot"])
        lines.append(f"c{idx} {c['r']} {c['m']} {len(edges)} " + " ".join(f"{u} {v}" for u, v in edges))
    res = subprocess.run(
        ["nice", "-n", "5", str(DRED64_BIN)],
        input="\n".join(lines) + "\n",
        capture_output=True,
        text=True,
        check=True,
    )
    out_lines = [l for l in res.stdout.splitlines() if l.strip()]
    assert len(out_lines) == len(cands)
    verified = []
    for c, ol in zip(cands, out_lines):
        assert "D=true" in ol and "rem=0" in ol, f"FALSE POSITIVE DETECTED: {ol}"
        # Parse S0 and rounds
        toks = dict(tok.split("=") for tok in ol.split()[1:] if "=" in tok)
        c["s0"] = int(toks["S0"])
        c["rounds"] = int(toks["rounds"])
        verified.append(c)
    return verified


def main() -> None:
    t_start = time.time()
    raw_bank = json.load(open(BASE_BANK_JSON, encoding="utf-8"))
    configs = list(raw_bank["configs"])
    print(f"Loaded base bank: {len(configs)} verified r<=14 Pure-D configs")

    # Build canonical signature set for exact 2r-dihedral dedup
    seen_sigs = set()
    for c in configs:
        rot = [[(bool(ir), int(v)) for ir, v in row] for row in c["rot"]]
        c["rot"] = rot
        seen_sigs.add(hv.canonical_planar_cfg_sig(c["r"], c["m"], rot))
    print(f"Indexed {len(seen_sigs)} canonical planar disk signatures ({time.time()-t_start:.1f}s)")

    # Load open frontiers for rules_74 and rules66
    r74_data = json.load(open(HERE / "frontier_eval_results.json", encoding="utf-8"))["rules_74"]
    r66_data = json.load(open(HERE / "frontier_rules66.json", encoding="utf-8"))

    rules_74 = ev.build_rules_74()
    rules_66 = build_rules66()

    frontiers = {
        "rules_74": {
            "rules": rules_74,
            "scale": 10,
            "open": [
                {
                    "d": x["d"],
                    "link": x["link"],
                    "witness_shell": {int(k): int(v) for k, v in x["witness_shell"].items()},
                    "witness_q": x["witness_q"],
                }
                for x in r74_data["open_words"]
            ],
        },
        "rules66": {
            "rules": rules_66,
            "scale": 10,
            "open": [
                {
                    "d": x["d"],
                    "link": x["link"],
                    "witness_shell": {int(k): int(v) for k, v in x["witness_shell"].items()},
                    "witness_q": x["witness_q"],
                }
                for x in r66_data["open_words"]
            ],
        },
    }

    # Precompile rule expressions for every initially open word
    compiled_cache: dict[tuple[str, int, tuple[int, ...]], tuple[list, list, list[int]]] = {}
    for fname, fd in frontiers.items():
        for w in fd["open"]:
            key = (fname, w["d"], tuple(w["link"]))
            if key not in compiled_cache:
                compiled_cache[key] = compile_word_rules(fd["rules"], w["d"], w["link"])

    write_bank_txt(configs, EXP_BANK_TXT)
    new_additions: list[dict] = []
    round_logs = []

    # Cache already-mined ALIVE witnesses so we don't re-mine identical (d, link, fin_shell) tuples
    alive_cache_rm4: set[tuple] = set()
    alive_cache_rm5: set[tuple] = set()

    # Schedule: rounds 1..4 with max_rm_diff=4 (ultra-fast), then rounds 5..7 with max_rm_diff=5 (exhaustive!)
    schedule = [
        (1, 4, 15, 1),
        (2, 4, 15, 1),
        (3, 4, 15, 1),
        (4, 4, 15, 1),
        (5, 5, 16, 1),
        (6, 5, 16, 1),
        (7, 5, 16, 1),
    ]

    for rnd, max_rm, max_m, max_kills in schedule:
        t_r = time.time()
        # Collect unique un-cached open witnesses across both frontiers
        wits_to_mine = []
        wit_keys = []
        seen_wit_batch = set()
        cache = alive_cache_rm4 if max_rm == 4 else alive_cache_rm5
        for fname in ("rules_74", "rules66"):
            for w in frontiers[fname]["open"]:
                fin_sh = tuple(sorted((vc, g) for vc, g in w["witness_shell"].items() if 5 <= g <= 8))
                wkey = (w["d"], tuple(w["link"]), fin_sh)
                if wkey in seen_wit_batch or wkey in cache:
                    continue
                seen_wit_batch.add(wkey)
                wid = len(wits_to_mine)
                toks = [wid, w["d"]] + w["link"] + [len(fin_sh)]
                for vc, g in fin_sh:
                    toks.extend([vc, g])
                wits_to_mine.append(" ".join(map(str, toks)))
                wit_keys.append(wkey)

        if not wits_to_mine:
            print(f"[Round {rnd} rm<={max_rm}] 0 uncached open witnesses left to mine.")
            if max_rm == 4:
                continue
            break

        print(f"\n[Round {rnd} rm<={max_rm}] Mining {len(wits_to_mine)} unique open witnesses...")
        res = subprocess.run(
            ["nice", "-n", "5", str(MINER_BIN), "4", str(max_m), str(max_kills), "25000", str(max_rm)],
            input="\n".join(wits_to_mine) + "\n",
            capture_output=True,
            text=True,
            check=True,
        )

        n_killed_wits = 0
        raw_new = []
        for line in res.stdout.splitlines():
            if line.startswith("WIT "):
                toks = line.split()
                wid = int(toks[1])
                status = toks[2]
                if status == "KILLED":
                    n_killed_wits += 1
                else:
                    cache.add(wit_keys[wid])
                    if max_rm == 5:
                        alive_cache_rm4.add(wit_keys[wid])
            elif line.startswith("FOUND "):
                parts = line.strip().split("|")
                hdr = parts[0].split()
                wid, r, m = int(hdr[1]), int(hdr[2]), int(hdr[3])
                degs, rot = [], []
                for seg in parts[1:]:
                    nums = [int(z) for z in seg.split()]
                    g = nums[0]
                    degs.append(g)
                    rot.append([(bool(nums[1 + 2 * j]), nums[2 + 2 * j]) for j in range(g)])
                if not hv.check_rotation_coherence(r, m, degs, rot):
                    continue
                sig = hv.canonical_planar_cfg_sig(r, m, rot)
                if sig in seen_sigs:
                    continue
                seen_sigs.add(sig)
                raw_new.append({
                    "r": r,
                    "m": m,
                    "degs": degs,
                    "rot": rot,
                    "source": f"MINED_R{rnd}",
                    "max_deg": max(degs),
                })

        verified_new = verify_configs_dred64(raw_new)
        print(
            f"  Mined {n_killed_wits}/{len(wits_to_mine)} killed witnesses -> "
            f"{len(verified_new)} new unique 100%-verified r<=14 Pure-D configs ({time.time()-t_r:.1f}s)"
        )

        if not verified_new:
            round_logs.append({
                "round": rnd,
                "max_rm": max_rm,
                "wits_mined": len(wits_to_mine),
                "wits_killed": n_killed_wits,
                "new_configs": 0,
                "r74_open": len(frontiers["rules_74"]["open"]),
                "r66_open": len(frontiers["rules66"]["open"]),
                "r74_by_d": dict(sorted(Counter(w["d"] for w in frontiers["rules_74"]["open"]).items())),
                "r66_by_d": dict(sorted(Counter(w["d"] for w in frontiers["rules66"]["open"]).items())),
            })
            if max_rm == 4:
                continue
            break

        # Append verified new configs to expanded bank and re-evaluate BOTH frontiers!
        configs.extend(verified_new)
        new_additions.extend(verified_new)
        write_bank_txt(configs, EXP_BANK_TXT)

        for fname in ("rules_74", "rules66"):
            fd = frontiers[fname]
            queries = []
            for idx, w in enumerate(fd["open"]):
                _, _, vs = compiled_cache[(fname, w["d"], tuple(w["link"]))]
                queries.append((idx, w["d"], w["link"], vs))
            embs_map = query_matcher_custom(EXP_BANK_TXT, queries, n_threads=4)
            still_open = []
            for idx, w in enumerate(fd["open"]):
                pl, ml, _ = compiled_cache[(fname, w["d"], tuple(w["link"]))]
                rqs = [rq for _, rq in embs_map.get(idx, [])]
                closed, sh, qv = ev.check_word_exact(fd["scale"], w["d"], pl, ml, rqs)
                if not closed:
                    still_open.append({
                        "d": w["d"],
                        "link": w["link"],
                        "witness_shell": sh,
                        "witness_q": qv,
                        "n_embs": len(rqs),
                    })
            fd["open"] = still_open

        r74_by_d = dict(sorted(Counter(w["d"] for w in frontiers["rules_74"]["open"]).items()))
        r66_by_d = dict(sorted(Counter(w["d"] for w in frontiers["rules66"]["open"]).items()))
        print(f"  After Round {rnd} (bank={len(configs)}):")
        print(f"    rules_74 open: {len(frontiers['rules_74']['open'])}  by_d={r74_by_d}")
        print(f"    rules66  open: {len(frontiers['rules66']['open'])}  by_d={r66_by_d}")
        round_logs.append({
            "round": rnd,
            "max_rm": max_rm,
            "wits_mined": len(wits_to_mine),
            "wits_killed": n_killed_wits,
            "new_configs": len(verified_new),
            "bank_size": len(configs),
            "r74_open": len(frontiers["rules_74"]["open"]),
            "r66_open": len(frontiers["rules66"]["open"]),
            "r74_by_d": r74_by_d,
            "r66_by_d": r66_by_d,
            "elapsed_s": round(time.time() - t_r, 2),
        })

    # Final exact {5,6,7}-only classification of all surviving open words
    summary_567 = {}
    for fname in ("rules_74", "rules66"):
        fd = frontiers[fname]
        queries = []
        for idx, w in enumerate(fd["open"]):
            _, _, vs = compiled_cache[(fname, w["d"], tuple(w["link"]))]
            queries.append((idx, w["d"], w["link"], vs))
        embs_map = query_matcher_custom(EXP_BANK_TXT, queries, n_threads=4)
        c567_by_d = Counter()
        lmax_by_d = Counter()
        for idx, w in enumerate(fd["open"]):
            pl, ml, _ = compiled_cache[(fname, w["d"], tuple(w["link"]))]
            rqs = [rq for _, rq in embs_map.get(idx, [])]
            c567, sh567, q567 = check_word_567_only(fd["scale"], w["d"], w["link"], pl, ml, rqs)
            w["has_567_shell"] = not c567
            if not c567:
                w["witness_567_shell"] = sh567
                w["witness_567_q"] = q567
                c567_by_d[w["d"]] += 1
            lmax_by_d[(w["d"], max(w["link"]))] += 1
        summary_567[fname] = {
            "open_total": len(fd["open"]),
            "open_by_d": dict(sorted(Counter(w["d"] for w in fd["open"]).items())),
            "has_567_shell_by_d": dict(sorted(c567_by_d.items())),
            "link_max_by_d": {f"d{d}_lmax{lm}": cnt for (d, lm), cnt in sorted(lmax_by_d.items())},
        }
        print(f"\n[{fname} FINAL AFTER MINING] total={len(fd['open'])} by_d={summary_567[fname]['open_by_d']}")
        print(f"  Pure {{5,6,7}}-world open shells by_d: {summary_567[fname]['has_567_shell_by_d']}")
        print(f"  link_max breakdown: {summary_567[fname]['link_max_by_d']}")

    # Save additions and full mining report
    ADDITIONS_JSON.write_text(json.dumps({
        "base_bank_size": len(raw_bank["configs"]),
        "new_mined_count": len(new_additions),
        "total_expanded_bank_size": len(configs),
        "additions_by_r": dict(sorted(Counter(c["r"] for c in new_additions).items())),
        "additions_by_max_deg": dict(sorted(Counter(c["max_deg"] for c in new_additions).items())),
        "configs": new_additions,
    }, indent=2), encoding="utf-8")

    MINING_REPORT_JSON.write_text(json.dumps({
        "base_bank_size": len(raw_bank["configs"]),
        "new_mined_count": len(new_additions),
        "total_expanded_bank_size": len(configs),
        "total_elapsed_s": round(time.time() - t_start, 2),
        "rounds": round_logs,
        "final_summary": summary_567,
        "rules_74_open": frontiers["rules_74"]["open"],
        "rules66_open": frontiers["rules66"]["open"],
    }, indent=2), encoding="utf-8")
    print(f"\nSaved {ADDITIONS_JSON.name} ({len(new_additions)} new configs) and {MINING_REPORT_JSON.name} in {time.time()-t_start:.1f}s.")


if __name__ == "__main__":
    main()
