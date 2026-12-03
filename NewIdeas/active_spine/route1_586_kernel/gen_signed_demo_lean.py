#!/usr/bin/env python3
"""
Generates standalone per-degree Lean 4 files SignedH9Deg{05,06,12,13,14}.lean with
PRE-NORMALIZED literal Nat-only rule tables (outPos, outNegClq, posTbl, negTbl) verified
ONCE against outPos281 / outNegClq281 / buildPosSubTable281 / buildNegSubTable281 via
`by decide +kernel` (eliminating ALL buildPart3B/mirrorPart3B WHNF thunks inside solvePredBB!).
"""

from __future__ import annotations
import json
import os
import subprocess
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent
REPO_ROOT = OUT_DIR.parent.parent.parent
LEAN = "/Users/kylemathewson/.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin/lean"
LEAN_PATH = (
    f"{REPO_ROOT}/FourColor/Discharging/.build:"
    f"{REPO_ROOT}/FourColor/Immersion/.build:"
    f"{OUT_DIR}/.build"
)


def fmt_conds(cs) -> str:
    return "[" + ", ".join(f"({k}, {lo}, {hi})" for k, lo, hi in cs) + "]"


def fmt_item(it) -> str:
    cid = it["cid"]
    phi = "[" + ", ".join(str(x) for x in it["phi"]) + "]"
    is_pos = "true" if it["isPos"] else "false"
    shifts = "[" + ", ".join(str(x) for x in it["shifts"]) + "]"
    sp = fmt_conds(it["sp"])
    b2 = fmt_conds(it["b2"])
    return f"  ({cid}, {phi}, {is_pos}, {shifts}, {sp}, {b2})"


def dump_lean_tables(d: int) -> tuple[str, str, str, str]:
    """Use Lean #eval to emit exact normal-form literal reprs of outPos281, outNegClq281, posTbl, negTbl."""
    code = f"""
import SignedH9DP586
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

def fmtV5 {{α : Type}} (f : α → String) (v : Vec5 α) : String :=
  "(" ++ f v.1 ++ ", " ++ f v.2.1 ++ ", " ++ f v.2.2.1 ++ ", " ++ f v.2.2.2.1 ++ ", " ++ f v.2.2.2.2 ++ ")"
def fmtG {{α : Type}} (f : α → String) (g : Vec5 (Vec5 α)) : String :=
  fmtV5 (fmtV5 f) g
def fmtT {{α : Type}} (f : α → String) (t : Vec5 (Vec5 α) × Vec5 (Vec5 α) × Vec5 (Vec5 α) × Vec5 (Vec5 α)) : String :=
  "(" ++ fmtG f t.1 ++ ",\\n  " ++ fmtG f t.2.1 ++ ",\\n  " ++ fmtG f t.2.2.1 ++ ",\\n  " ++ fmtG f t.2.2.2 ++ ")"

#eval IO.println "===OUTPOS==="
#eval IO.println (reprStr (outPos281 {d}))
#eval IO.println "===OUTNEG==="
#eval IO.println (reprStr (outNegClq281 {d}))
#eval IO.println "===POSTBL==="
#eval IO.println (fmtT reprStr (buildPosSubTable281 {d}))
#eval IO.println "===NEGTBL==="
#eval IO.println (fmtT reprStr (buildNegSubTable281 {d}))
#eval IO.println "===END==="
"""
    env = os.environ.copy()
    env["LEAN_PATH"] = LEAN_PATH
    r = subprocess.run([LEAN, "--stdin"], input=code, text=True, capture_output=True, env=env, check=True)
    out = r.stdout
    def between(a: str, b: str) -> str:
        s = out.split(a, 1)[1].split(b, 1)[0].strip()
        return s
    return (
        between("===OUTPOS===", "===OUTNEG==="),
        between("===OUTNEG===", "===POSTBL==="),
        between("===POSTBL===", "===NEGTBL==="),
        between("===NEGTBL===", "===END==="),
    )


def main():
    topo_data = json.loads((OUT_DIR / "signed_h9_586_topo_embs.json").read_text())

    cf0_for = lambda d: [
        {
            "cid": 0,
            "phi": [1 + d + 3, 1 + 3, 1 + 4, 1 + d + 4],
            "isPos": False,
            "shifts": [3, 2, 1, 2],
            "sp": [[3, 5, 5], [4, 5, 5]],
            "b2": [[d + 3, 5, 5], [d + 4, 5, 5]],
        }
    ]

    degs_spec = [
        (5, topo_data["5"]),
        (6, topo_data["6"]),
        (12, topo_data["12"]),  # 8 topoEmbs (13.5k nodes)
        (13, cf0_for(13)),      # 1 topoEmb (cf_0 only!)
        (14, cf0_for(14)),      # 1 topoEmb (cf_0 only!)
    ]

    for d, items in degs_spec:
        out_pos_s, out_neg_s, pos_tbl_s, neg_tbl_s = dump_lean_tables(d)
        lines = [
            "import SignedH9DP586",
            "",
            f"/-! Pure-kernel (`by decide +kernel`) signed Circular DP proof for degree `{d}` (`586` configs, `{len(items)}` topoEmbs).",
            "Rule tables are pre-normalized Nat literals verified ONCE against `rules281` via `decide +kernel`. -/",
            "",
            "set_option maxRecDepth 2000000",
            "set_option maxHeartbeats 0",
            "",
            f"namespace SignedH9D{d:02d}",
            "open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586",
            "",
            f"def outPos : List OutRule := {out_pos_s}",
            f"def outNegClq : List InClique := {out_neg_s}",
            f"def posTbl : PosSubTable := {pos_tbl_s}",
            f"def negTbl : NegSubTable := {neg_tbl_s}",
            "",
            f"theorem outPos_ok : (outPos281 {d} == outPos) = true := by decide +kernel",
            f"theorem outNegClq_ok : (outNegClq281 {d} == outNegClq) = true := by decide +kernel",
            f"theorem posTbl_ok : beqPosSubTable (buildPosSubTable281 {d}) posTbl = true := by decide +kernel",
            f"theorem negTbl_ok : beqNegSubTable (buildNegSubTable281 {d}) negTbl = true := by decide +kernel",
            "",
            "def topoEmbs : List EmbWildItem := [",
        ]
        for idx, it in enumerate(items):
            comma = "," if idx + 1 < len(items) else ""
            lines.append(fmt_item(it) + comma)
        lines += [
            "]",
            f"def embs : List EmbWildItem := expandTopoEmbs {d} topoEmbs",
            "",
            f"theorem ok_embs : checkEmbsActive586 {d} embs = true := by decide +kernel",
            f"theorem ok_dp : checkDegSignedDP {d} outPos outNegClq posTbl negTbl embs = true := by decide +kernel",
            "",
            "#print axioms outPos_ok",
            "#print axioms posTbl_ok",
            "#print axioms ok_embs",
            "#print axioms ok_dp",
            f"end SignedH9D{d:02d}",
            "",
        ]
        p = OUT_DIR / f"SignedH9Deg{d:02d}.lean"
        p.write_text("\n".join(lines))
        print(f"Wrote {p.name} ({len(items)} topoEmbs, {len(lines)} lines, {p.stat().st_size//1024} KB)")


if __name__ == "__main__":
    main()
