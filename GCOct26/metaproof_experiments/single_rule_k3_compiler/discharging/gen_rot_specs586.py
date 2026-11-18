#!/usr/bin/env python3
import json
from pathlib import Path

DDIR = Path("/Users/fulkanjou/GCOct26/metaproof_experiments/single_rule_k3_compiler/discharging")
ACTIVE_PATH = Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586/active_586_drop593.txt")
POOL_JSON = Path("/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json")

active_ids = sorted(int(x) for x in ACTIVE_PATH.read_text().split())
pool_cfgs = json.loads(POOL_JSON.read_text())["configs"]

def hex3(x):
    assert 0 <= x < 4096
    return f"{x:03x}"

parts = [hex3(len(active_ids))]
for cid in active_ids:
    c = pool_cfgs[cid]
    m = c["m"]
    parts.append(hex3(cid))
    parts.append(hex3(m))
    for row in c["rot"]:
        parts.append(hex3(len(row)))
        for k, v in row:
            parts.append(hex3(1 if k == "R" else 0))
            parts.append(hex3(v))

hx = "".join(parts)

lean_src = f"""import GenericRotOccGlue

/-!
# RotSpecs586: Ready-to-Instantiate `specs : List (ℕ × RawRot)` for All 586 Active Configurations

Allows instantiating `VerifiedRotRegistry R` for any 586-configuration `TangleRegistry` in one line:
`def verifiedRot586 : VerifiedRotRegistry R := ⟨rotSpecs586, by native_decide⟩`
-/

namespace SimpleGraph.SphericalMap

@[inline] private def rHexNib (b : UInt8) : ℕ :=
  if 48 ≤ b && b ≤ 57 then b.toNat - 48
  else if 97 ≤ b && b ≤ 102 then b.toNat - 87
  else b.toNat - 55

@[inline] private def rHex3 (bs : ByteArray) (pos : ℕ) : ℕ :=
  rHexNib (bs.get! pos) * 256 + rHexNib (bs.get! (pos + 1)) * 16 + rHexNib (bs.get! (pos + 2))

def decodeRotSpecsHex (s : String) : List (ℕ × RawRot) := Id.run do
  let bs := s.toUTF8
  let n := rHex3 bs 0
  let mut pos := 3
  let mut acc : Array (ℕ × RawRot) := Array.mkEmpty n
  for _ in [0:n] do
    let cid := rHex3 bs pos
    let m   := rHex3 bs (pos + 3)
    pos := pos + 6
    let mut rows : Array (List (Bool × ℕ)) := Array.mkEmpty m
    for _ in [0:m] do
      let g := rHex3 bs pos
      pos := pos + 3
      let mut row : Array (Bool × ℕ) := Array.mkEmpty g
      for _ in [0:g] do
        let rk := rHex3 bs pos
        let rv := rHex3 bs (pos + 3)
        pos := pos + 6
        row := row.push (rk == 1, rv)
      rows := rows.push row.toList
    acc := acc.push (cid, rows)
  return acc.toList

def rotSpecs586Hex : String := "{hx}"

def rotSpecs586 : List (ℕ × RawRot) := decodeRotSpecsHex rotSpecs586Hex

theorem rotSpecs586_length : rotSpecs586.length = 586 := by native_decide

end SimpleGraph.SphericalMap
"""

(DDIR / "RotSpecs586.lean").write_text(lean_src)
print(f"Wrote RotSpecs586.lean ({len(lean_src)} bytes)")
