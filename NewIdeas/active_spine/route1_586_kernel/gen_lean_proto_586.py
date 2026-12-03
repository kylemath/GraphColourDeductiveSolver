#!/usr/bin/env python3
"""
Generates Rules281Data.lean:
- 144 human-readable RuleSchemas partitioned by (nU, sign) into closed top-level defs
  (rulesPos5..8, rulesNeg5..7) so Lean 4's pure kernel caches each bucket ONCE!
- Proves rules281_size_ok, mirrorPerm281_ok, rules281_valid_ok, rules281_neg_noR2_ok,
  cp5Nat281_le_12, tail_eliminates_deg_ge_15 with `by decide +kernel` (0 native_decide).
"""

from __future__ import annotations
import json
import re
import sys
from pathlib import Path
from typing import List

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_586_subset_and_rules as v

OUT_DIR = Path(__file__).resolve().parent


def part_to_schema_conds(p: v.Part3B) -> List[str]:
    conds = []
    for j, sb in enumerate(p.subsU):
        if not sb.sp.is_full():
            conds.append(f".sp {j} {sb.sp.lo} {sb.sp.hi}")
        if not sb.hat.is_full():
            conds.append(f".hat {j} {sb.hat.lo} {sb.hat.hi}")
        for fi, rf in enumerate(sb.fans):
            if not rf.is_full():
                conds.append(f".fan {j} {fi} {rf.lo} {rf.hi}")
    return conds


def build_part3b_py(nU: int, weight: int, p_orig: v.Part3B) -> v.Part3B:
    subs = []
    for k in range(nU):
        sb = p_orig.subsU[k]
        has_fan = any(not f.is_full() for f in sb.fans)
        if not has_fan:
            fans = ()
        else:
            nf = sb.sp.lo - 5 if sb.sp.lo >= 5 else 0
            assert nf == len(sb.fans)
            fans = sb.fans
        subs.append(v.Sub(sb.sp, sb.hat, fans))
    return v.Part3B(nU, 0, weight, tuple(subs), ())


def fmt_schema_list(name: str, items) -> List[str]:
    out = [f"def {name} : List RuleSchema := ["]
    for idx, (ach, nU, w, conds, comment) in enumerate(items):
        comma = "," if idx + 1 < len(items) else ""
        ach_s = "true " if ach else "false"
        w_s = f"({w})" if w < 0 else f"{w}"
        out.append(f"  ⟨{ach_s}, {nU}, {w_s}, [{', '.join(conds)}]⟩{comma} -- {comment}")
    out.append("]")
    out.append("")
    return out


def main():
    data586_src = v.git_show(f"{v.BASE_4CA}/DischargingData586.lean")
    rules281_raw = v.decode_rules_hex(v.extract_lean_string(data586_src, "rules281Hex"))
    rules281_s20 = [v.Part3B(p.nU, p.nV, p.weight // 126, p.subsU, p.subsV) for p in rules281_raw]
    summary = json.loads((OUT_DIR / "audit_586_summary.json").read_text())

    pure_src = v.git_show(f"{v.BASE_4CA}/DischargingPure.lean")
    m_perm = re.search(r"def\s+mirrorPerm281\s*:\s*Array\s+Nat\s*:=\s*#\[([^\]]+)\]", pure_src)
    perm = [int(x.strip()) for x in m_perm.group(1).split(",")]

    seen = set()
    by_bucket = {
        (5, True): [], (5, False): [],
        (6, True): [], (6, False): [],
        (7, True): [], (7, False): [],
        (8, True): [],
    }
    expanded_check = []
    r_num = 0
    for i in range(281):
        if i in seen:
            continue
        j = perm[i]
        p = rules281_s20[i]
        p_built = build_part3b_py(p.nU, p.weight, p)
        r_num += 1
        key = (p.nU, p.weight > 0)
        if i == j:
            assert v.mirror_part3b(p_built) == p_built
            by_bucket[key].append((True, p.nU, p.weight, part_to_schema_conds(p), f"R{r_num:03d} (achiral idx {i})"))
            expanded_check.append(p_built)
            seen.add(i)
        else:
            q = rules281_s20[j]
            q_built = build_part3b_py(q.nU, q.weight, q)
            assert v.mirror_part3b(p_built) == q_built
            by_bucket[key].append((False, p.nU, p.weight, part_to_schema_conds(p), f"R{r_num:03d} (pair {i}, {j})"))
            expanded_check.append(p_built)
            expanded_check.append(q_built)
            seen.add(i)
            seen.add(j)

    assert len(expanded_check) == 281
    assert sorted(expanded_check) == sorted(rules281_s20)

    lines = [
        "import DischargingPure",
        "",
        "/-!",
        "# Rules281Data: Human-Readable `144` Signed Schemas (`281` Oriented Rules at `scale = 20`)",
        "",
        "Partitioned by `(nU, sign)` into closed top-level definitions (`rulesPos5..8`, `rulesNeg5..7`)",
        "for O(1) WHNF kernel caching, with `rules281 := expandSchemas schemas144`.",
        "Zero `native_decide`, zero `sorry`, zero hex blobs.",
        "-/",
        "",
        "namespace Route1Proto586",
        "",
        "open DischargingExec DischargingPure",
        "",
        "def scaleM20 : Int := 20",
        "",
        f"def dropped47 : List Nat := {summary['dropped_ids']}",
        "",
        "def isActive586 (cid : Nat) : Bool :=",
        "  Nat.blt cid 633 && !(dropped47.any (fun x => Nat.beq x cid))",
        "",
    ]

    bucket_names = [
        ("schemasPos5", (5, True)),
        ("schemasNeg5", (5, False)),
        ("schemasPos6", (6, True)),
        ("schemasNeg6", (6, False)),
        ("schemasPos7", (7, True)),
        ("schemasNeg7", (7, False)),
        ("schemasPos8", (8, True)),
    ]
    for bname, key in bucket_names:
        lines.extend(fmt_schema_list(bname, by_bucket[key]))

    lines += [
        "def schemas144 : List RuleSchema :=",
        "  schemasPos5 ++ schemasNeg5 ++ schemasPos6 ++ schemasNeg6 ++ schemasPos7 ++ schemasNeg7 ++ schemasPos8",
        "",
        "def rulesPos5 : List Part3B := (expandSchemas schemasPos5).toList",
        "def rulesNeg5 : List Part3B := (expandSchemas schemasNeg5).toList",
        "def rulesPos6 : List Part3B := (expandSchemas schemasPos6).toList",
        "def rulesNeg6 : List Part3B := (expandSchemas schemasNeg6).toList",
        "def rulesPos7 : List Part3B := (expandSchemas schemasPos7).toList",
        "def rulesNeg7 : List Part3B := (expandSchemas schemasNeg7).toList",
        "def rulesPos8 : List Part3B := (expandSchemas schemasPos8).toList",
        "",
        "def rulesPosAt : Nat → List Part3B",
        "  | 5 => rulesPos5 | 6 => rulesPos6 | 7 => rulesPos7 | 8 => rulesPos8 | _ => []",
        "",
        "def rulesNegAt : Nat → List Part3B",
        "  | 5 => rulesNeg5 | 6 => rulesNeg6 | 7 => rulesNeg7 | _ => []",
        "",
        "def rules281 : Array Part3B := expandSchemas schemas144",
        "def mirrorPerm281 : Array Nat := mirrorPermOfSchemas schemas144",
        "",
        "theorem rules281_toList_eq_buckets :",
        "    rules281.toList = rulesPos5 ++ rulesNeg5 ++ rulesPos6 ++ rulesNeg6 ++ rulesPos7 ++ rulesNeg7 ++ rulesPos8 := by",
        "  simp only [rules281, schemas144, rulesPos5, rulesNeg5, rulesPos6, rulesNeg6, rulesPos7, rulesNeg7, rulesPos8,",
        "    expandSchemas, List.flatMap_append, List.append_assoc]",
        "",
        "def checkMirrorInv281 : Bool :=",
        "  (rules281.size == 281) &&",
        "  (mirrorPerm281.size == 281) &&",
        "  (List.range 281).all fun i =>",
        "    let j := mirrorPerm281.getD i 999",
        "    decide (j < 281) &&",
        "    (mirrorPerm281.getD j 999 == i) &&",
        "    (mirrorPart3B (rules281.getD i default) == rules281.getD j default)",
        "",
        "def checkRulesValid281 : Bool :=",
        "  (rules281.size == 281) &&",
        "  (List.range 281).all fun i => validRulePure (rules281.getD i default)",
        "",
        "def rangeIsFullFast (r : Range) : Bool := Nat.beq r.lo 5 && Nat.beq r.hi 9",
        "",
        "def ruleNoR2 (p : Part3B) : Bool :=",
        "  (List.range p.nU).all fun j =>",
        "    let sj := (p.nU - 2 + j) % p.nU",
        "    let sb := p.subsU.getD j default",
        "    (!Nat.ble 3 sj || !Nat.ble (sj + 2) p.nU || rangeIsFullFast sb.hat) &&",
        "    (!Nat.ble 2 sj || !Nat.ble (sj + 2) p.nU || sb.fans.toList.all rangeIsFullFast)",
        "",
        "def checkRulesNegNoR2 : Bool :=",
        "  rules281.toList.all fun p => decide (0 < p.weight) || ruleNoR2 p",
        "",
        "set_option maxRecDepth 2000000 in",
        "set_option maxHeartbeats 80000000 in",
        "theorem rules281_size_ok : rules281.size = 281 := by decide +kernel",
        "",
        "set_option maxRecDepth 2000000 in",
        "set_option maxHeartbeats 80000000 in",
        "theorem mirrorPerm281_ok : checkMirrorInv281 = true := by decide +kernel",
        "",
        "set_option maxRecDepth 2000000 in",
        "set_option maxHeartbeats 80000000 in",
        "theorem rules281_valid_ok : checkRulesValid281 = true := by decide +kernel",
        "",
        "set_option maxRecDepth 2000000 in",
        "set_option maxHeartbeats 80000000 in",
        "theorem rules281_neg_noR2_ok : checkRulesNegNoR2 = true := by decide +kernel",
        "",
        "/-! ## Closed-Form Exact 5-Gram Karp Ceiling (`cp5Nat281 ≤ 12` at `scale = 20`) -/",
        "",
        "def cp5Nat281 (a b c dd e : Nat) : Nat :=",
        "  let beta5 (x : Nat) : Nat := if Nat.beq x 0 then 4 else if Nat.beq x 1 then 2 else 0",
        "  let beta6 (x : Nat) : Nat := if Nat.beq x 0 then 6 else if Nat.beq x 1 then 4 else 0",
        "  if Nat.beq c 0 then 4 + beta5 b + beta5 dd",
        "  else if Nat.beq c 1 then beta6 b + beta6 dd",
        "  else if Nat.beq c 2 then",
        "    if Nat.ble b 1 && Nat.ble dd 1 then beta6 b + beta6 dd",
        "    else if (Nat.ble b 1 && Nat.beq dd 2) || (Nat.ble dd 1 && Nat.beq b 2) then 6",
        "    else if Nat.ble b 1 || Nat.ble dd 1 then 4",
        "    else 0",
        "  else if Nat.beq c 3 then",
        "    if Nat.beq b 0 && Nat.beq dd 0 then 8",
        "    else if (Nat.beq b 0 && Nat.beq dd 1) || (Nat.beq b 1 && Nat.beq dd 0) then 2",
        "    else if (Nat.beq b 0 && Nat.beq dd 2 && Nat.beq e 1) ||",
        "            (Nat.beq b 2 && Nat.beq dd 0 && Nat.beq a 1) then 2",
        "    else 0",
        "  else 0",
        "",
        "theorem cp5Nat281_le_12 (a b c dd e : Nat) : cp5Nat281 a b c dd e ≤ 12 := by",
        "  unfold cp5Nat281",
        "  dsimp only",
        "  split <;> try omega",
        "  all_goals repeat (first | split | omega)",
        "",
        "/-- Analytic tail elimination for ALL `d ≥ 15`: `20*(6-d) + 12*d = 120 - 8*d ≤ 0`. -/",
        "theorem tail_eliminates_deg_ge_15 (d : Nat) (hd : 15 ≤ d) (net : Int)",
        "    (hnet : net ≤ (12 : Int) * (d : Int)) :",
        "    20 * (6 - (d : Int)) + net ≤ 0 := by omega",
        "",
        "end Route1Proto586",
        "",
    ]

    out_path = OUT_DIR / "Rules281Data.lean"
    out_path.write_text("\n".join(lines))
    print(f"Wrote {out_path} ({len(lines)} lines)")


if __name__ == "__main__":
    main()
