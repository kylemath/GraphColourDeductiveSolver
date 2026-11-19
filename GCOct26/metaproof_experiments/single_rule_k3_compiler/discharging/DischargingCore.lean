/-!
# DischargingCore: Shared Discharging Data Structures & Hex Stream Decoders

Provides the shared `Init`-only data structures (`Range`, `Sub`, `Part3B`, `Cond`, `Mask128`,
`Mask256`, `ConfigSpec`, `EmbCert`), rule mirror reflection (`mirrorPart3B`), variable site
ordering (`siteKeyLt`), and compact hex-stream decoders (`decodeRulesHex`, `decodeCfgsHex`).

Zero `sorry`, zero `@[extern]`, zero custom axioms.
-/

namespace DischargingExec

structure Range where
  lo : Nat
  hi : Nat
deriving DecidableEq, Repr, Inhabited

@[inline] def Range.isFull (r : Range) : Bool :=
  r.lo == 5 && r.hi == 9

@[inline] def Range.contains (r : Range) (v : Nat) : Bool :=
  decide (r.lo ≤ v) && decide (v ≤ r.hi)

structure Sub where
  sp   : Range
  hat  : Range
  fans : Array Range
deriving DecidableEq, Repr, Inhabited

structure Part3B where
  nU     : Nat
  nV     : Nat
  weight : Int
  subsU  : Array Sub
  subsV  : Array Sub
deriving DecidableEq, Repr, Inhabited

def mirrorSubsU (subs : Array Sub) : Array Sub :=
  let n := subs.size
  if n == 0 then #[]
  else
    Array.ofFn (n := n) fun ⟨k, _⟩ =>
      let idxSp := (4 + 2 * n - k) % n
      let idxHat := (5 + 2 * n - k) % n
      { sp   := subs[idxSp]!.sp
        hat  := subs[idxHat]!.hat
        fans := subs[idxSp]!.fans.reverse }

def mirrorSubsV (subs : Array Sub) : Array Sub :=
  let n := subs.size
  if n == 0 then #[]
  else
    Array.ofFn (n := n) fun ⟨k, _⟩ =>
      let idxSp := (2 * n - k) % n
      let idxHat := (1 + 2 * n - k) % n
      { sp   := subs[idxSp]!.sp
        hat  := subs[idxHat]!.hat
        fans := subs[idxSp]!.fans.reverse }

def mirrorPart3B (p : Part3B) : Part3B :=
  { nU     := p.nU
    nV     := p.nV
    weight := p.weight
    subsU  := mirrorSubsU p.subsU
    subsV  := mirrorSubsV p.subsV }

@[inline] def npriv (L : Nat) : Nat :=
  if L == 5 then 0
  else if L ≥ 9 then 3
  else L - 5

structure Cond where
  varCode : Nat
  lo      : Nat
  hi      : Nat
deriving DecidableEq, Repr, Inhabited

/-! ## Bitmask Types (`Mask128`, `Mask256`) -/

structure Mask128 where
  w0 : UInt64
  w1 : UInt64
deriving DecidableEq, Inhabited

structure Mask256 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
deriving DecidableEq, Inhabited

@[inline] def Mask128.zero : Mask128 := ⟨0, 0⟩
@[inline] def Mask256.zero : Mask256 := ⟨0, 0, 0, 0⟩

@[inline] def Mask128.isNonZero (m : Mask128) : Bool :=
  m.w0 != 0 || m.w1 != 0

@[inline] def Mask128.and (a b : Mask128) : Mask128 :=
  ⟨a.w0 &&& b.w0, a.w1 &&& b.w1⟩

def Mask128.setBit (m : Mask128) (idx : Nat) : Mask128 :=
  if idx < 64 then ⟨m.w0 ||| ((1 : UInt64) <<< idx.toUInt64), m.w1⟩
  else ⟨m.w0, m.w1 ||| ((1 : UInt64) <<< (idx - 64).toUInt64)⟩

@[inline] def Mask256.and (a b : Mask256) : Mask256 :=
  ⟨a.w0 &&& b.w0, a.w1 &&& b.w1, a.w2 &&& b.w2, a.w3 &&& b.w3⟩

def Mask256.setBit (m : Mask256) (idx : Nat) : Mask256 :=
  if idx < 64 then ⟨m.w0 ||| ((1 : UInt64) <<< idx.toUInt64), m.w1, m.w2, m.w3⟩
  else if idx < 128 then ⟨m.w0, m.w1 ||| ((1 : UInt64) <<< (idx - 64).toUInt64), m.w2, m.w3⟩
  else if idx < 192 then ⟨m.w0, m.w1, m.w2 ||| ((1 : UInt64) <<< (idx - 128).toUInt64), m.w3⟩
  else ⟨m.w0, m.w1, m.w2, m.w3 ||| ((1 : UInt64) <<< (idx - 192).toUInt64)⟩

/-! ## Configuration Specs, Witness Certificates, & Variable Ordering -/

structure ConfigSpec where
  id   : Nat
  ring : Nat
  m    : Nat
  deg  : Array Nat
  /-- `(false, b)` for interior `'I' b`, `(true, t)` for ring `'R' t`. -/
  rot  : Array (Array (Bool × Nat))
deriving Inhabited

structure EmbCert where
  cfgId  : Nat
  phi    : Array Nat
  sigma  : Int
  shifts : Array Nat
deriving Inhabited

def siteKey (c : Nat) : Nat × Nat × Nat :=
  if c < 200 then (c - 100, 0, 0)
  else if c < 300 then ((c - 200) / 3, 1, (c - 200) % 3)
  else if c < 400 then (1000 + (c - 300), 2, 0)
  else (2000 + (c - 400) / 3, 3, (c - 400) % 3)

def siteKeyLt (a b : Nat) : Bool :=
  let (a0, a1, a2) := siteKey a
  let (b0, b1, b2) := siteKey b
  if a0 != b0 then a0 < b0
  else if a1 != b1 then a1 < b1
  else a2 < b2

/-! ## Compact 3-Hex-Digit Stream Readers & Decoders -/

@[inline] def hexNib (b : UInt8) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b.toNat - 48)
  else if 97 ≤ b && b ≤ 102 then some (b.toNat - 87)
  else if 65 ≤ b && b ≤ 70 then some (b.toNat - 55)
  else none

@[inline] def readHex3 (bs : ByteArray) (pos : Nat) : Option Nat :=
  if pos + 3 > bs.size then none
  else
    match hexNib (bs.get! pos), hexNib (bs.get! (pos + 1)), hexNib (bs.get! (pos + 2)) with
    | some h2, some h1, some h0 => some (h2 * 256 + h1 * 16 + h0)
    | _, _, _ => none

@[inline] def readHex6 (bs : ByteArray) (pos : Nat) : Option Nat :=
  match readHex3 bs pos, readHex3 bs (pos + 3) with
  | some hi, some lo => some (hi * 4096 + lo)
  | _, _ => none

def decodeSubsAux (bs : ByteArray) (pos0 n : Nat) : Option (Array Sub × Nat) := Id.run do
  let mut pos := pos0
  let mut subs : Array Sub := Array.mkEmpty n
  for _ in [0:n] do
    let some slo := readHex3 bs pos | return none
    let some shi := readHex3 bs (pos + 3) | return none
    let some hlo := readHex3 bs (pos + 6) | return none
    let some hhi := readHex3 bs (pos + 9) | return none
    let some nf  := readHex3 bs (pos + 12) | return none
    pos := pos + 15
    let mut fans : Array Range := Array.mkEmpty nf
    for _ in [0:nf] do
      let some flo := readHex3 bs pos | return none
      let some fhi := readHex3 bs (pos + 3) | return none
      pos := pos + 6
      fans := fans.push ⟨flo, fhi⟩
    subs := subs.push ⟨⟨slo, shi⟩, ⟨hlo, hhi⟩, fans⟩
  return some (subs, pos)

def decodeRulesHex (hexStr : String) : Array Part3B := Id.run do
  let bs := hexStr.toUTF8
  let some nParts := readHex3 bs 0 | return #[]
  let mut pos := 3
  let mut out : Array Part3B := Array.mkEmpty nParts
  for _ in [0:nParts] do
    let some nU := readHex3 bs pos | return #[]
    let some nV := readHex3 bs (pos + 3) | return #[]
    let some wCode := readHex6 bs (pos + 6) | return #[]
    pos := pos + 12
    let weight : Int := (wCode : Int) - 1000000
    let some (su, pos1) := decodeSubsAux bs pos nU | return #[]
    pos := pos1
    let some (sv, pos2) := (if nV > 0 then decodeSubsAux bs pos nV else some (#[], pos)) | return #[]
    pos := pos2
    out := out.push { nU, nV, weight, subsU := su, subsV := sv }
  if pos != bs.size then return #[]
  return out

def decodeCfgsHex (hexStr : String) : Array (Option ConfigSpec) := Id.run do
  let bs := hexStr.toUTF8
  let some nSlots := readHex3 bs 0 | return #[]
  let mut pos := 3
  let mut out : Array (Option ConfigSpec) := Array.mkEmpty nSlots
  for cid in [0:nSlots] do
    let some flag := readHex3 bs pos | return #[]
    pos := pos + 3
    if flag == 0 then
      out := out.push none
    else
      let some ring := readHex3 bs pos | return #[]
      let some m := readHex3 bs (pos + 3) | return #[]
      pos := pos + 6
      let mut deg : Array Nat := Array.mkEmpty m
      for _ in [0:m] do
        let some dg := readHex3 bs pos | return #[]
        pos := pos + 3
        deg := deg.push dg
      let mut rot : Array (Array (Bool × Nat)) := Array.mkEmpty m
      for a in [0:m] do
        let g := deg[a]!
        let mut row : Array (Bool × Nat) := Array.mkEmpty g
        for _ in [0:g] do
          let some rk := readHex3 bs pos | return #[]
          let some rv := readHex3 bs (pos + 3) | return #[]
          pos := pos + 6
          row := row.push (rk == 1, rv)
        rot := rot.push row
      out := out.push (some { id := cid, ring, m, deg, rot })
  if pos != bs.size then return #[]
  return out

end DischargingExec
