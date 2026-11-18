#!/usr/bin/env python3
"""Exact 1-pass pre-filter of initial d=9..15 hot words for all nested candidate banks
using `emb_cache_702.bin` + `init_529_d9_15.jsonl`.

Valid for any active bank S whose killing set at d>=9 dominates `active_529_pure_rsst`
(verified explicitly on `cand_583.txt` against C++ `cuts_583.jsonl.hot_words.txt` == 30 words!).
"""
import json
import os
import struct

PURE_DIR = "/Users/kylemathewson/4ct_studio/pure529"
CAND_DIR = f"{PURE_DIR}/candidates"
WORK_DIR = f"{PURE_DIR}/work"
CACHE_BIN = f"{PURE_DIR}/emb_cache_702.bin"
INIT_JSONL = f"{PURE_DIR}/init_529_d9_15.jsonl"


def load_emb_cache_py(path):
    cmap = {}
    data = open(path, "rb").read()
    off = 0
    n = len(data)
    while off < n:
        try:
            if off + 4 > n:
                break
            d, lsz = struct.unpack_from("<HH", data, off)
            if d < 5 or d > 30 or lsz == 0 or lsz > 200 or off + 4 + lsz + 4 > n:
                break
            off += 4
            lstr = data[off : off + lsz].decode("ascii")
            off += lsz
            (ne,) = struct.unpack_from("<I", data, off)
            if ne > 500000:
                break
            off += 4
            embs = []
            ok = True
            for _ in range(ne):
                if off + 10 > n:
                    ok = False
                    break
                cid, prio, nr = struct.unpack_from("<iiH", data, off)
                off += 10
                if off + 4 * nr > n:
                    ok = False
                    break
                req = []
                for _ in range(nr):
                    vc, dr = struct.unpack_from("<hh", data, off)
                    off += 4
                    req.append((vc, dr))
                embs.append((cid, tuple(req)))
            if not ok:
                break
            cmap[(d, lstr)] = embs
        except Exception:
            break
    return cmap


def load_ids(path):
    return {int(x) for x in open(path).read().split() if x.strip()}


def main():
    os.makedirs(WORK_DIR, exist_ok=True)
    cmap = load_emb_cache_py(CACHE_BIN)
    print(f"Loaded {len(cmap)} cached words from emb_cache_702.bin", flush=True)

    bank_names = [
        "cand_583.txt",
        "cand_578.txt",
        "cand_573.txt",
        "cand_570.txt",
        "cand_568.txt",
        "cand_565.txt",
        "cand_555.txt",
        "cand_542.txt",
        "cand_529_rsst.txt",
        "cand_529_sk.txt",
    ]
    banks = {bn: load_ids(f"{CAND_DIR}/{bn}") for bn in bank_names}
    viol_words = {bn: set() for bn in bank_names}
    viol_leaves = {bn: 0 for bn in bank_names}

    cur_wkey = None
    cur_embs_by_bank = None

    with open(INIT_JSONL) as f:
        for line in f:
            if not line.strip():
                continue
            rec = json.loads(line)
            wkey = (rec["d"], rec["link"])
            if wkey != cur_wkey:
                cur_wkey = wkey
                raw_e = cmap.get(wkey, ())
                cur_embs_by_bank = {
                    bn: [req for cid, req in raw_e if cid in bset]
                    for bn, bset in banks.items()
                }
            singletons = {vc: cls[0] for vc, cls in rec["vars"] if len(cls) == 1}
            for bn in bank_names:
                killed = False
                for req in cur_embs_by_bank[bn]:
                    if all(singletons.get(vc) == dr for vc, dr in req):
                        killed = True
                        break
                if not killed:
                    viol_words[bn].add(wkey)
                    viol_leaves[bn] += 1

    # Sanity check against C++ exact cuts_583.jsonl.hot_words.txt!
    cpp_583 = set()
    hw_583_p = f"{WORK_DIR}/cuts_583.jsonl.hot_words.txt"
    if os.path.exists(hw_583_p):
        for l in open(hw_583_p):
            sp = l.split()
            if len(sp) == 2:
                cpp_583.add((int(sp[0]), sp[1]))
        assert viol_words["cand_583.txt"] == cpp_583, (
            f"Mismatch vs C++ 583 hot words: py={len(viol_words['cand_583.txt'])} vs cpp={len(cpp_583)}"
        )
        print("EXACT MATCH verified: cand_583.txt == 30 C++ hot words!", flush=True)

    summary = {}
    for bn in bank_names:
        stem = bn.replace(".txt", "")
        out_hw = f"{WORK_DIR}/hot_{stem}.txt"
        with open(out_hw, "w") as fw:
            for wd, wl in sorted(viol_words[bn]):
                fw.write(f"{wd} {wl}\n")
        summary[bn] = {
            "C": len(banks[bn]),
            "base_violated_words_d9_15": len(viol_words[bn]),
            "base_violated_leaves_d9_15": viol_leaves[bn],
            "hot_words_file": out_hw,
        }
        print(
            f"  {bn:18s} (C={len(banks[bn]):3d}): {len(viol_words[bn]):4d} violated d>=9 words, "
            f"{viol_leaves[bn]:7d} violated leaves -> {out_hw}",
            flush=True,
        )

    with open(f"{WORK_DIR}/base_604_bank_profile.json", "w") as f:
        json.dump(summary, f, indent=2)


if __name__ == "__main__":
    main()
