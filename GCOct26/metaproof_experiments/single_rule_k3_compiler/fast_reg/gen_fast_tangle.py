#!/usr/bin/env python3
"""
Parses TangleTables74.lean and TangleBatch00.lean .. TangleBatch11.lean (read-only!)
and emits inside fast_reg/:
  1. FastTangleData586.lean          (import FastTangleExec ONLY)
  2. FastTangleCertShard00..11.lean  (import FastTangleData586 ONLY; 12 balanced native_decide shards)
  3. FastTangleCerts586.lean         (imports all 12 shards + dict74Exec_valid via --load-dynlib)
  4. FastTangleRegistry586.lean      (imports TangleCore, TangleTables74, FastTangleCerts586, FastTangleBridge)
"""

import glob
import os
import re

TDIR = "/Users/fulkanjou/GCOct26/metaproof_experiments/lean_tangle_metatheorem"
OUT_DIR = os.path.dirname(os.path.abspath(__file__))
NUM_SHARDS = 12


def write_if_changed(path: str, content: str) -> bool:
    if os.path.exists(path):
        with open(path, "r") as f:
            if f.read() == content:
                return False
    with open(path, "w") as f:
        f.write(content)
    return True


def parse_tables():
    src = open(os.path.join(TDIR, "TangleTables74.lean")).read()
    defs = []
    pattern = re.compile(
        r"(def (?:capL|bimod|capR)_\d+ : (?:CapAtomSpec|BimodAtomSpec) :=\n  \{.*?\})",
        re.DOTALL,
    )
    for m in pattern.finditer(src):
        defs.append(m.group(1))
    assert len(defs) == 74, f"Expected 74 atom defs, got {len(defs)}"

    m_dict = re.search(r"def dict74 : PrimeDict :=\n  (\{.*?\})", src, re.DOTALL)
    assert m_dict is not None
    dict_body = m_dict.group(1)
    return defs, dict_body


def parse_batches():
    batch_files = sorted(glob.glob(os.path.join(TDIR, "TangleBatch*.lean")))
    assert len(batch_files) == 12
    records = []

    for bf in batch_files:
        txt = open(bf).read()
        parts = re.split(r"(?=^def cf_\d+ : DCheck18\.Conf :=)", txt, flags=re.MULTILINE)
        for part in parts[1:]:
            part = re.split(r"^def batch\d+_D_586", part, flags=re.MULTILINE)[0].strip()

            m_cf = re.search(
                r"def cf_(\d+) : DCheck18\.Conf :=\n  (\{.*?\})\n", part, re.DOTALL
            )
            assert m_cf, f"Failed cf parse in:\n{part[:200]}"
            cid = int(m_cf.group(1))
            cf_body = m_cf.group(2)

            m_r = re.search(r"\br\s*:=\s*(\d+)", cf_body)
            assert m_r, f"Failed r parse in cf_{cid}"
            ring_r = int(m_r.group(1))

            rec = {"cid": cid, "r": ring_r, "cf_body": cf_body}

            if f"def word_{cid} : GluingWordSpec :=" in part:
                m_w = re.search(
                    rf"def word_{cid} : GluingWordSpec :=\n  (\{{.*?\}}\s*\}})\n",
                    part,
                    re.DOTALL,
                )
                assert m_w, f"Failed word_{cid} parse"
                rec["word_body"] = m_w.group(1)

                if f"mkLinearDEntry {cid}" in part:
                    rec["mode"] = "linear_D"
                else:
                    m_ms = re.search(
                        rf"def ms_{cid} : MarkedSlotArgs :=\n  (\{{.*?\}})\n",
                        part,
                        re.DOTALL,
                    )
                    assert m_ms, f"Failed ms_{cid} parse"
                    rec["ms_body"] = m_ms.group(1)

                    m_args = re.search(
                        rf"mkLinearCEntryM?\s+{cid}\s+dict74\s+word_{cid}\s+ms_{cid}\s+cf_{cid}\s+(\[.*?\])\s+(\[.*?\])\s+(\[[0-9,\s]*\])",
                        part,
                    )
                    assert m_args, f"Failed C args parse for {cid}:\n{part}"
                    rec["eqR"] = m_args.group(1)
                    rec["eqI"] = m_args.group(2)
                    rec["lbl"] = m_args.group(3)

                    if f"def entry_{cid} : TangleCEntryF :=" in part:
                        rec["mode"] = "linear_CF"
                    elif f"def entry_{cid} : TangleCEntryM :=" in part:
                        rec["mode"] = "linear_CM"
                    elif f"def entry_{cid} : TangleCEntry :=" in part:
                        rec["mode"] = "linear_C"
                    else:
                        raise AssertionError(f"Unknown C entry type for {cid}")
            elif f"def bword_{cid} : BowtieWordSpec :=" in part:
                m_bw = re.search(
                    rf"def bword_{cid} : BowtieWordSpec :=\n  (\{{.*?\}})\n",
                    part,
                    re.DOTALL,
                )
                assert m_bw, f"Failed bword_{cid} parse"
                rec["bword_body"] = m_bw.group(1)
                rec["mode"] = "bowtie_D"
            elif f"mkWheelDEntry {cid}" in part:
                rec["mode"] = "wheel_D"
            else:
                raise AssertionError(f"Unknown entry mode for {cid}")

            records.append(rec)

    records.sort(key=lambda r: r["cid"])
    assert len(records) == 586, f"Expected 586 records, got {len(records)}"
    return records


def cert_expr_for(rec) -> str:
    cid = rec["cid"]
    mode = rec["mode"]
    if mode == "linear_D":
        return f"checkLinearDCert dict74Exec word_{cid} cf_{cid}"
    elif mode == "bowtie_D":
        return f"checkBowtieDCert dict74Exec bword_{cid} cf_{cid}"
    elif mode == "wheel_D":
        return f"checkWheelDCert cf_{cid}"
    elif mode == "linear_C":
        return f"checkLinearCCert dict74Exec word_{cid} ms_{cid} cf_{cid} eqR_{cid} eqI_{cid} lbl_{cid}"
    elif mode == "linear_CF":
        return f"checkLinearCFCert dict74Exec word_{cid} ms_{cid} cf_{cid} eqR_{cid} eqI_{cid} lbl_{cid}"
    elif mode == "linear_CM":
        return f"checkLinearCMCert dict74Exec word_{cid} ms_{cid} cf_{cid} eqR_{cid} eqI_{cid} lbl_{cid}"
    else:
        raise AssertionError(mode)


def main():
    atom_defs, dict_body = parse_tables()
    records = parse_batches()

    counts = {}
    for r in records:
        counts[r["mode"]] = counts.get(r["mode"], 0) + 1
    print("Parsed 586 records:", counts)

    # 1. Emit FastTangleData586.lean
    data_lines = [
        "import FastTangleExec",
        "",
        "/-!",
        "# FastTangleData586: Pure `Std`-Only Dictionary (`dict74Exec`) & 586 Configuration Specs",
        "-/",
        "",
        "namespace FastTangleData586",
        "open FastTangleExec",
        "",
    ]
    for d in atom_defs:
        data_lines.append(d)
        data_lines.append("")

    data_lines.append("def dict74Exec : PrimeDict :=")
    data_lines.append("  " + dict_body)
    data_lines.append("")

    for rec in records:
        cid = rec["cid"]
        data_lines.append(f"def cf_{cid} : Conf :=\n  {rec['cf_body']}")
        mode = rec["mode"]
        if mode.startswith("linear_"):
            data_lines.append(f"def word_{cid} : GluingWordSpec :=\n  {rec['word_body']}")
            if mode in ("linear_C", "linear_CF", "linear_CM"):
                data_lines.append(f"def ms_{cid} : MarkedSlotArgs :=\n  {rec['ms_body']}")
                data_lines.append(f"def eqR_{cid} : List (Nat × Nat) := {rec['eqR']}")
                data_lines.append(f"def eqI_{cid} : List (Nat × Nat) := {rec['eqI']}")
                data_lines.append(f"def lbl_{cid} : List Nat := {rec['lbl']}")
        elif mode == "bowtie_D":
            data_lines.append(f"def bword_{cid} : BowtieWordSpec :=\n  {rec['bword_body']}")
        data_lines.append("")

    data_lines.append("end FastTangleData586")
    data_lines.append("")

    changed = write_if_changed(os.path.join(OUT_DIR, "FastTangleData586.lean"), "\n".join(data_lines))
    print(f"FastTangleData586.lean ({len(data_lines)} lines, changed={changed})")

    # 2. Emit 12 balanced shards FastTangleCertShard00..11.lean
    # Sort descending by ring size `r` (putting heaviest outlier 627 first) and snake-distribute across shards
    heavy_sorted = sorted(records, key=lambda rec: (0 if rec["cid"] == 627 else 1, -rec["r"], rec["cid"]))
    shards = [[] for _ in range(NUM_SHARDS)]
    for idx, rec in enumerate(heavy_sorted):
        row = idx // NUM_SHARDS
        col = idx % NUM_SHARDS
        s_idx = col if row % 2 == 0 else (NUM_SHARDS - 1 - col)
        shards[s_idx].append(rec)

    shard_names = []
    for s_idx in range(NUM_SHARDS):
        sname = f"FastTangleCertShard{s_idx:02d}"
        shard_names.append(sname)
        s_recs = sorted(shards[s_idx], key=lambda rec: rec["cid"])
        slines = [
            "import FastTangleData586",
            "",
            f"/-! # {sname}: Native `--load-dynlib` Certificate Shard ({len(s_recs)} Configurations) -/",
            "",
            "namespace FastTangleCerts586",
            "open FastTangleExec FastTangleData586",
            "",
        ]
        for rec in s_recs:
            cid = rec["cid"]
            expr_str = cert_expr_for(rec)
            slines.append(f"theorem cert_{cid} : {expr_str} = true := by native_decide")
        slines.append("")
        slines.append("end FastTangleCerts586")
        slines.append("")
        write_if_changed(os.path.join(OUT_DIR, f"{sname}.lean"), "\n".join(slines))
    print(f"Wrote {NUM_SHARDS} balanced certificate shards ({[len(s) for s in shards]} configs/shard)")

    # 3. Emit FastTangleCerts586.lean importing all 12 shards + dict74Exec_valid
    cert_lines = [f"import {sname}" for sname in shard_names] + [
        "",
        "/-!",
        "# FastTangleCerts586: Native `-O2` `--load-dynlib` Verification of `dict74Exec` + All 586 Configs",
        "-/",
        "",
        "namespace FastTangleCerts586",
        "open FastTangleExec FastTangleData586",
        "",
        "theorem dict74Exec_num_tables :",
        "    dict74Exec.capsL.size + dict74Exec.bimods.size + dict74Exec.capsR.size = 74 := by native_decide",
        "",
        "theorem dict72Exec_canon_entries_eq :",
        "    (dict74Exec.capsL.foldl (fun s c => s + c.canonTable.size) 0) +",
        "    ((dict74Exec.bimods.extract 0 37).foldl (fun s m => s + m.canonTable.size) 0) +",
        "    (dict74Exec.capsR.foldl (fun s c => s + c.canonTable.size) 0) = 15557 := by native_decide",
        "",
        "theorem dict74Exec_canon_entries_eq :",
        "    (dict74Exec.capsL.foldl (fun s c => s + c.canonTable.size) 0) +",
        "    (dict74Exec.bimods.foldl (fun s m => s + m.canonTable.size) 0) +",
        "    (dict74Exec.capsR.foldl (fun s c => s + c.canonTable.size) 0) = 15567 := by native_decide",
        "",
        "theorem dict74Exec_valid : checkPrimeDictValid dict74Exec = true := by native_decide",
        "",
        "end FastTangleCerts586",
        "",
    ]
    write_if_changed(os.path.join(OUT_DIR, "FastTangleCerts586.lean"), "\n".join(cert_lines))
    print(f"Wrote FastTangleCerts586.lean ({len(cert_lines)} lines)")

    # 4. Emit FastTangleRegistry586.lean
    reg_lines = [
        "import TangleCore",
        "import TangleTables74",
        "import FastTangleCerts586",
        "import FastTangleBridge",
        "",
        "/-!",
        "# FastTangleRegistry586: Concrete Unconditional 586- and 585-Configuration `TangleRegistry`",
        "  & End-to-End `SphericalMap` / `PlaneMap` Four-Colorability Theorems",
        "-/",
        "",
        "namespace FastTangleRegistry586",
        "open SimpleGraph SimpleGraph.SphericalMap TangleEngine",
        "open FastTangleData586 FastTangleCerts586 FastTangleBridge",
        "",
        "theorem dict74Exec_toTE_valid : TangleEngine.checkPrimeDictValid dict74Exec.toTE = true := by",
        "  rw [checkPrimeDictValid_eq]; exact dict74Exec_valid",
        "",
    ]

    d_586, c_586, cf_586, cm_586 = [], [], [], []
    d_585, c_585, cf_585, cm_585 = [], [], [], []

    for rec in records:
        cid = rec["cid"]
        mode = rec["mode"]
        ename = f"fastEntry_{cid}"
        if mode == "linear_D":
            reg_lines.append(
                f"def {ename} : TangleDEntry :=\n"
                f"  mkFastLinearDEntry {cid} dict74Exec word_{cid} cf_{cid} dict74Exec_valid cert_{cid}"
            )
            d_586.append(ename)
            if cid != 627:
                d_585.append(ename)
        elif mode == "bowtie_D":
            reg_lines.append(
                f"def {ename} : TangleDEntry :=\n"
                f"  mkFastBowtieDEntry {cid} dict74Exec bword_{cid} cf_{cid} dict74Exec_valid cert_{cid}"
            )
            d_586.append(ename)
            if cid != 627:
                d_585.append(ename)
        elif mode == "wheel_D":
            reg_lines.append(
                f"def {ename} : TangleDEntry :=\n"
                f"  mkFastWheelDEntry {cid} cf_{cid} cert_{cid}"
            )
            d_586.append(ename)
            if cid != 627:
                d_585.append(ename)
        elif mode == "linear_C":
            reg_lines.append(
                f"def {ename} : TangleCEntry :=\n"
                f"  mkFastLinearCEntry {cid} dict74Exec word_{cid} ms_{cid} cf_{cid} eqR_{cid} eqI_{cid} lbl_{cid} dict74Exec_valid cert_{cid}"
            )
            c_586.append(ename)
            if cid != 627:
                c_585.append(ename)
        elif mode == "linear_CF":
            reg_lines.append(
                f"def {ename} : TangleCEntryF :=\n"
                f"  mkFastLinearCEntryF {cid} dict74Exec word_{cid} ms_{cid} cf_{cid} eqR_{cid} eqI_{cid} lbl_{cid} dict74Exec_valid cert_{cid}"
            )
            cf_586.append(ename)
            if cid != 627:
                cf_585.append(ename)
        elif mode == "linear_CM":
            reg_lines.append(
                f"def {ename} : TangleCEntryM :=\n"
                f"  mkFastLinearCEntryM {cid} dict74Exec word_{cid} ms_{cid} cf_{cid} eqR_{cid} eqI_{cid} lbl_{cid} dict74Exec_valid cert_{cid}"
            )
            cm_586.append(ename)
            if cid != 627:
                cm_585.append(ename)

    assert len(d_586) == 227
    assert len(c_586) == 0
    assert len(cf_586) == 309
    assert len(cm_586) == 50
    assert len(d_585) + len(c_585) + len(cf_585) + len(cm_585) == 585

    reg_lines.extend(
        [
            "",
            "def fastTangleRegistry586 : TangleEngine.TangleRegistry where",
            f"  D := [{', '.join(d_586)}]",
            f"  C := [{', '.join(c_586)}]",
            f"  CF := [{', '.join(cf_586)}]",
            f"  CM := [{', '.join(cm_586)}]",
            "",
            "def fastTangleRegistry585 : TangleEngine.TangleRegistry where",
            f"  D := [{', '.join(d_585)}]",
            f"  C := [{', '.join(c_585)}]",
            f"  CF := [{', '.join(cf_585)}]",
            f"  CM := [{', '.join(cm_585)}]",
            "",
            "set_option maxRecDepth 2000000",
            "",
            "theorem fastTangleRegistry586_strata :",
            "    fastTangleRegistry586.D.length = 227 ∧",
            "    fastTangleRegistry586.C.length = 0 ∧",
            "    fastTangleRegistry586.CF.length = 309 ∧",
            "    fastTangleRegistry586.CM.length = 50 :=",
            "  ⟨rfl, rfl, rfl, rfl⟩",
            "",
            "theorem fastTangleRegistry586_total :",
            "    fastTangleRegistry586.D.length + fastTangleRegistry586.C.length +",
            "    fastTangleRegistry586.CF.length + fastTangleRegistry586.CM.length = 586 := rfl",
            "",
            "theorem fastTangleRegistry585_total :",
            "    fastTangleRegistry585.D.length + fastTangleRegistry585.C.length +",
            "    fastTangleRegistry585.CF.length + fastTangleRegistry585.CM.length = 585 := rfl",
            "",
            "theorem four_color_of_unavoidable_fast586 {n : Nat}",
            "    (hU : TangleEngine.UnavoidableTangle fastTangleRegistry586)",
            "    (M : SimpleGraph.SphericalMap n) : M.graph.Colorable 4 :=",
            "  four_color_of_unavoidable_tangle fastTangleRegistry586 hU M",
            "",
            "theorem four_color_of_unavoidable_fast586_planeMap {n : Nat}",
            "    (hU : TangleEngine.UnavoidableTangle fastTangleRegistry586)",
            "    (M : PlaneMap n) : M.graph.Colorable 4 :=",
            "  four_color_of_unavoidable_tangle_planeMap fastTangleRegistry586 hU M",
            "",
            "theorem four_color_of_unavoidable_fast585 {n : Nat}",
            "    (hU : TangleEngine.UnavoidableTangle fastTangleRegistry585)",
            "    (M : SimpleGraph.SphericalMap n) : M.graph.Colorable 4 :=",
            "  four_color_of_unavoidable_tangle fastTangleRegistry585 hU M",
            "",
            "theorem four_color_of_unavoidable_fast585_planeMap {n : Nat}",
            "    (hU : TangleEngine.UnavoidableTangle fastTangleRegistry585)",
            "    (M : PlaneMap n) : M.graph.Colorable 4 :=",
            "  four_color_of_unavoidable_tangle_planeMap fastTangleRegistry585 hU M",
            "",
            "end FastTangleRegistry586",
            "",
            "export FastTangleRegistry586 (",
            "  fastTangleRegistry586",
            "  fastTangleRegistry585",
            "  fastTangleRegistry586_strata",
            "  fastTangleRegistry586_total",
            "  fastTangleRegistry585_total",
            "  four_color_of_unavoidable_fast586",
            "  four_color_of_unavoidable_fast586_planeMap",
            "  four_color_of_unavoidable_fast585",
            "  four_color_of_unavoidable_fast585_planeMap",
            ")",
            "",
            "#print axioms FastTangleCerts586.dict74Exec_valid",
            "#print axioms FastTangleRegistry586.dict74Exec_toTE_valid",
            "#print axioms FastTangleRegistry586.fastTangleRegistry586_total",
            "#print axioms FastTangleRegistry586.four_color_of_unavoidable_fast586",
            "#print axioms FastTangleRegistry586.four_color_of_unavoidable_fast586_planeMap",
            "#print axioms FastTangleRegistry586.four_color_of_unavoidable_fast585",
            "#print axioms FastTangleRegistry586.four_color_of_unavoidable_fast585_planeMap",
            "",
        ]
    )

    write_if_changed(os.path.join(OUT_DIR, "FastTangleRegistry586.lean"), "\n".join(reg_lines))
    print(f"Wrote FastTangleRegistry586.lean ({len(reg_lines)} lines)")


if __name__ == "__main__":
    main()
