#!/usr/bin/env python3
import json
from pathlib import Path

DDIR = Path("/Users/fulkanjou/GCOct26/metaproof_experiments/single_rule_k3_compiler/discharging")
RULES_PATH = Path("/Users/fulkanjou/GCOct26/overnight_campaign/expedition_v2/verified/rules_pb_c586_drop1_mc.txt")
ACTIVE_PATH = Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586/active_586_drop593.txt")
POOL_JSON = Path("/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json")
CERT_DIR = Path("/Users/fulkanjou/GCOct26/metaproof_experiments/single_rule_k3_compiler/cert_c586_r281")

def hex3(x):
    assert 0 <= x < 4096, f"out of hex3 range: {x}"
    return f"{x:03x}"

def hex6(x):
    assert 0 <= x < 16777216, f"out of hex6 range: {x}"
    return f"{x:06x}"

def shex6(x):
    return hex6(int(x) + 1000000)

# 1. Parse 281 Part3B rules
toks = RULES_PATH.read_text().split()
idx = 0
assert toks[idx] == "SCALE"
scale_M = int(toks[idx + 1]); idx += 2
assert scale_M == 2520
assert toks[idx] == "PARTS3B"
nparts = int(toks[idx + 1]); idx += 2
assert nparts == 281

def parse_subs(n):
    global idx
    subs = []
    for _ in range(n):
        slo, shi, hlo, hhi, nf = map(int, toks[idx:idx+5]); idx += 5
        fans = []
        for _ in range(nf):
            fans.append((int(toks[idx]), int(toks[idx+1]))); idx += 2
        subs.append(((slo, shi), (hlo, hhi), fans))
    return subs

rules_hex = [hex3(nparts)]
for _ in range(nparts):
    tag = toks[idx]
    nu = int(toks[idx + 1])
    nv = int(toks[idx + 2])
    w = int(toks[idx + 3])
    idx += 4
    su = parse_subs(nu)
    sv = parse_subs(nv) if nv > 0 else []
    rules_hex.append(hex3(nu))
    rules_hex.append(hex3(nv))
    rules_hex.append(shex6(w))
    for sb in su + sv:
        (slo, shi), (hlo, hhi), fans = sb
        rules_hex.extend([hex3(slo), hex3(shi), hex3(hlo), hex3(hhi), hex3(len(fans))])
        for flo, fhi in fans:
            rules_hex.extend([hex3(flo), hex3(fhi)])
assert idx == len(toks)
rules_hex_str = "".join(rules_hex)

# 2. Parse active 586 IDs and pool_configs.json
active_ids = sorted(int(x) for x in ACTIVE_PATH.read_text().split())
assert len(active_ids) == 586
active_set = set(active_ids)
max_cid = max(active_ids)
assert max_cid == 632

pool_cfgs = json.loads(POOL_JSON.read_text())["configs"]
cfgs_hex = [hex3(max_cid + 1)]
for cid in range(max_cid + 1):
    if cid not in active_set:
        cfgs_hex.append(hex3(0))
    else:
        c = pool_cfgs[cid]
        cfgs_hex.append(hex3(1))
        cfgs_hex.append(hex3(c["ring"]))
        cfgs_hex.append(hex3(c["m"]))
        for dg in c["deg"]:
            cfgs_hex.append(hex3(dg))
        for row in c["rot"]:
            for k, v in row:
                cfgs_hex.append(hex3(1 if k == "R" else 0))
                cfgs_hex.append(hex3(v))
cfgs_hex_str = "".join(cfgs_hex)

# 3. Parse Karp tail
karp_data = json.loads((CERT_DIR / "cert_karp_tail.json").read_text())
phi625 = karp_data["phi_625"]
cp_map = karp_data["cplus_3125"]
cp3125 = [
    int(cp_map[f"{a}{b}{c}{d}{e}"])
    for a in range(5, 10)
    for b in range(5, 10)
    for c in range(5, 10)
    for d in range(5, 10)
    for e in range(5, 10)
]

phi_hex_str = hex6(len(phi625)) + "".join(shex6(x) for x in phi625)
cp_hex_str = hex6(len(cp3125)) + "".join(shex6(x) for x in cp3125)

data_lean = f"""import DischargingCore

/-!
# DischargingData586: Exact `R = 281` Rules, `C = 586` Active Config Rotations, and Karp Tables

Auto-generated from:
- `rules_pb_c586_drop1_mc.txt` (`SCALE = 2520`, `281` `Part3B` rules)
- `active_586_drop593.txt` + `pool_configs.json` (`586` active configuration `rot`s)
- `cert_karp_tail.json` (`phi_625` and `cplus_3125`)
-/

namespace DischargingExec

def scaleM586 : Int := 2520

def rules281Hex : String := "{rules_hex_str}"
def rules281 : Array Part3B := decodeRulesHex rules281Hex

def activeCfgs586Hex : String := "{cfgs_hex_str}"
def activeCfgs586 : Array (Option ConfigSpec) := decodeCfgsHex activeCfgs586Hex

def phi625Hex : String := "{phi_hex_str}"
def phi625Data : Array Int := decodeSignedHex6Array phi625Hex

def cp3125Hex : String := "{cp_hex_str}"
def cp3125Data : Array Int := decodeSignedHex6Array cp3125Hex

def countActiveCfgs : Nat :=
  activeCfgs586.foldl (fun acc x => if x.isSome then acc + 1 else acc) 0

theorem rules281_count : rules281.size = 281 := by native_decide

theorem activeCfgs586_count : countActiveCfgs = 586 := by native_decide

theorem rules281_mirror_closed : checkWeightedMirrorClosed rules281 = true := by native_decide

theorem karp3125_and_phi625_verified :
    checkKarpAll rules281 cp3125Data phi625Data 1512 = true := by native_decide

theorem degree16_empty_verified :
    (genCplusWordsKarp 16 scaleM586 cp3125Data phi625Data).isEmpty = true := by native_decide

theorem degree17_empty_verified :
    (genCplusWordsKarp 17 scaleM586 cp3125Data phi625Data).isEmpty = true := by native_decide

end DischargingExec
"""

(DDIR / "DischargingData586.lean").write_text(data_lean)
print(f"Wrote DischargingData586.lean ({len(data_lean)} bytes)")

# 4. Generate compact hex shards CertD05.lean .. CertD15.lean
for d in range(5, 16):
    jpath = CERT_DIR / "certs" / f"cert_d{d}.jsonl"
    lines = [l for l in jpath.read_text().splitlines() if l.strip()]
    parts_hex = [hex6(len(lines))]
    for line in lines:
        obj = json.loads(line)
        lk = [int(ch) for ch in obj["link"]]
        assert len(lk) == d
        for lv in lk:
            parts_hex.append(hex3(lv))
        if "embs" not in obj:
            parts_hex.append(hex3(0))
        else:
            embs = obj["embs"]
            parts_hex.append(hex3(len(embs)))
            for cid, phi, sg, sh in embs:
                m = len(phi)
                assert len(sh) == m
                assert sg in (-1, 1)
                parts_hex.append(hex3(cid))
                parts_hex.append(hex3(m))
                for pv in phi:
                    parts_hex.append(hex3(pv))
                parts_hex.append(hex3(2 if sg == 1 else 0))
                for sv in sh:
                    parts_hex.append(hex3(sv))
    hex_str = "".join(parts_hex)
    d_tag = f"{d:02d}"
    shard_src = f"""import DischargingData586

namespace DischargingExec

def certHexD{d_tag} : String := "{hex_str}"

def verifyShardD{d_tag} : Bool :=
  verifyDegreeShard {d} scaleM586 rules281 activeCfgs586 cp3125Data phi625Data certHexD{d_tag}

theorem cert_d{d_tag}_verified : verifyShardD{d_tag} = true := by native_decide

end DischargingExec
"""
    (DDIR / f"CertD{d_tag}.lean").write_text(shard_src)
    print(f"Wrote CertD{d_tag}.lean (words={len(lines)}, hex_bytes={len(hex_str)})")

# 5. Generate DischargingExec586.lean
imports = "\n".join(f"import CertD{d:02d}" for d in range(5, 16))
conj_shards = " &&\n  ".join(f"verifyShardD{d:02d}" for d in range(5, 16))
proof_rewrites = ", ".join(f"cert_d{d:02d}_verified" for d in range(5, 16))

exec_src = f"""{imports}

/-!
# DischargingExec586: Master Native-Checked `C = 586, R = 281` `Window3Ball` Discharging Certificate

Combines and certifies in Lean 4:
1. Rule count (`rules281.size = 281`), active pool count (`countActiveCfgs = 586`), and weighted
   mirror-closure of all `281` `Part3B` rules (`checkWeightedMirrorClosed rules281 = true`).
2. Exact `maxsatSigned` 5-gram upper bounds (`≤ cp3125Data`) and 625-state Bellman–Ford / Karp
   inequalities (`≤ 1512`) across all `3,125` 5-grams (`checkKarpAll`).
3. Completeness of the canonical link-word lists across `d = 5..8` (`33,172` dihedral-canonical
   words) and `d = 9..17` (`9,156` surviving words in `d = 9..15`, `0` surviving words in `d = 16, 17`).
4. Full `Window3Ball` `ub0 ≤ 0` or `active_586` `RotOcc` (`verifyEmbWitness`) + register-bitmask
   `PreparedDFS` verification across all `42,328` canonical link words (`d = 5..15`).

Zero `sorry`, zero custom axioms.
-/

namespace DischargingExec

def verifyAllDischarging586 : Bool :=
  (rules281.size == 281) &&
  (countActiveCfgs == 586) &&
  checkWeightedMirrorClosed rules281 &&
  checkKarpAll rules281 cp3125Data phi625Data 1512 &&
  {conj_shards} &&
  (genCplusWordsKarp 16 scaleM586 cp3125Data phi625Data).isEmpty &&
  (genCplusWordsKarp 17 scaleM586 cp3125Data phi625Data).isEmpty

theorem discharging_c586_r281_verified : verifyAllDischarging586 = true := by
  unfold verifyAllDischarging586
  rw [rules281_count, activeCfgs586_count,
      rules281_mirror_closed, karp3125_and_phi625_verified,
      {proof_rewrites},
      degree16_empty_verified, degree17_empty_verified]
  decide

end DischargingExec

#print axioms DischargingExec.discharging_c586_r281_verified
"""

(DDIR / "DischargingExec586.lean").write_text(exec_src)
print(f"Wrote DischargingExec586.lean ({len(exec_src)} bytes)")
