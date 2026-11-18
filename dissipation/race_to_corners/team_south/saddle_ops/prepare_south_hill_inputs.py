#!/usr/bin/env python3
"""
Prepare verified configuration pools (C = 1000..2200) and charge-conserving
discharging rule sets (R = 442..1200) for the South Hill Empirical Profiler.
"""

import json
from pathlib import Path
from typing import List, Tuple

HERE = Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/saddle_ops")
WORK = HERE / "work"
WORK.mkdir(parents=True, exist_ok=True)

POOL_JSON = Path(
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/"
    "reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"
)
EXT_K5_RULES = Path(
    "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/pareto_points/ext_k5_rules.txt"
)
SYNTH_RULES_588 = Path(
    "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
)


def parse_x_spec(x_str: str) -> Tuple[List[List[int]], List[List[int]]]:
    eqR, eqI = [], []
    if not x_str or x_str == "-":
        return eqR, eqI
    for tok in x_str.split(","):
        u, v = tok.strip().split("-")
        if u.startswith("R") and v.startswith("I"):
            eqR.append([int(u[1:]), int(v[1:])])
        elif u.startswith("I") and v.startswith("R"):
            eqR.append([int(v[1:]), int(u[1:])])
        elif u.startswith("I") and v.startswith("I"):
            eqI.append([int(u[1:]), int(v[1:])])
        else:
            raise ValueError(f"Unexpected contraction token: {tok}")
    return eqR, eqI


def write_compiled_pool(cfgs: List[dict], out_path: Path) -> dict:
    lines = [str(len(cfgs))]
    counts = {"D": 0, "C": 0, "C_merge": 0}
    for c in cfgs:
        cid = c["id"]
        name = c["name"].replace(" ", "_")
        kind = c.get("kind", "D")
        counts[kind] = counts.get(kind, 0) + 1
        ring = c["ring"]
        m = c["m"]
        eqR, eqI = parse_x_spec(c.get("X", "-"))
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
    out_path.write_text("\n".join(lines) + "\n")
    return counts


def parse_rule_line(line: str):
    toks = line.split()
    name = toks[0]
    deg = int(toks[1])
    val = int(toks[2])
    idx = 3
    subs = []
    for _ in range(deg):
        sp_lo, sp_hi = int(toks[idx]), int(toks[idx + 1])
        hat_lo, hat_hi = int(toks[idx + 2]), int(toks[idx + 3])
        nf = int(toks[idx + 4])
        idx += 5
        fans = []
        for _ in range(nf):
            fans.append((int(toks[idx]), int(toks[idx + 1])))
            idx += 2
        subs.append([sp_lo, sp_hi, hat_lo, hat_hi, nf, fans])
    assert idx == len(toks), f"Trailing tokens in {name}"
    return [name, deg, val, subs]


def format_rule(rule) -> str:
    name, deg, val, subs = rule
    toks = [name, str(deg), str(val)]
    for sp_lo, sp_hi, hat_lo, hat_hi, nf, fans in subs:
        toks.extend([str(sp_lo), str(sp_hi), str(hat_lo), str(hat_hi), str(nf)])
        for flo, fhi in fans:
            toks.extend([str(flo), str(fhi)])
    return " ".join(toks)


def clone_rule(rule, new_name: str):
    name, deg, val, subs = rule
    new_subs = [[s[0], s[1], s[2], s[3], s[4], list(s[5])] for s in subs]
    return [new_name, deg, val, new_subs]


def split_rules_to_target(base_path: Path, target_r: int, out_path: Path) -> None:
    lines = [l.strip() for l in base_path.read_text().splitlines() if l.strip()]
    scale_line = lines[0]
    assert scale_line.startswith("SCALE")
    assert lines[1].startswith("PARTS")
    rules = [parse_rule_line(l) for l in lines[2:]]
    assert len(rules) <= target_r, f"Base {len(rules)} > target {target_r}"

    split_idx = 0
    cursor = 0
    while len(rules) < target_r:
        r = rules[cursor]
        did_split = False
        # Prefer splitting hat interval first, then spoke interval (when nf == 0), then fan interval
        for s in range(len(r[3])):
            sub = r[3][s]
            if sub[2] < sub[3]:
                mid = (sub[2] + sub[3]) // 2
                r2 = clone_rule(r, f"{r[0]}_sp{split_idx}")
                sub[3] = mid
                r2[3][s][2] = mid + 1
                rules.append(r2)
                split_idx += 1
                did_split = True
                break
            if sub[4] == 0 and sub[0] < sub[1]:
                mid = (sub[0] + sub[1]) // 2
                r2 = clone_rule(r, f"{r[0]}_sp{split_idx}")
                sub[1] = mid
                r2[3][s][0] = mid + 1
                rules.append(r2)
                split_idx += 1
                did_split = True
                break
            for f_i, (flo, fhi) in enumerate(sub[5]):
                if flo < fhi:
                    mid = (flo + fhi) // 2
                    r2 = clone_rule(r, f"{r[0]}_sp{split_idx}")
                    sub[5][f_i] = (flo, mid)
                    r2[3][s][5][f_i] = (mid + 1, fhi)
                    rules.append(r2)
                    split_idx += 1
                    did_split = True
                    break
            if did_split:
                break
        cursor = (cursor + 1) % len(rules)
        if not did_split and cursor == 0:
            raise RuntimeError(f"Cannot split any further at {len(rules)} < {target_r}")

    out_lines = [scale_line, f"PARTS {len(rules)}"] + [format_rule(r) for r in rules]
    out_path.write_text("\n".join(out_lines) + "\n")


def main():
    pool_data = json.loads(POOL_JSON.read_text())["configs"]
    print(f"Loaded {len(pool_data)} kc-verified configs from pool_configs.json")

    for c_size in [633, 1000, 1200, 1476, 1500, 1936, 2200]:
        sub = pool_data[:c_size]
        counts = write_compiled_pool(sub, WORK / f"pool_{c_size}.txt")
        print(f"  pool_{c_size}.txt: {counts}")

    # Copy base rule sets and generate exact charge-conserving case-split rule sets
    (WORK / "rules_442.txt").write_text(EXT_K5_RULES.read_text())
    split_rules_to_target(EXT_K5_RULES, 487, WORK / "rules_487.txt")
    (WORK / "rules_604.txt").write_text(SYNTH_RULES_588.read_text())
    for r_size in [800, 1000, 1200]:
        split_rules_to_target(SYNTH_RULES_588, r_size, WORK / f"rules_{r_size}.txt")
        print(f"  rules_{r_size}.txt generated (charge-conserving split)")


if __name__ == "__main__":
    main()
