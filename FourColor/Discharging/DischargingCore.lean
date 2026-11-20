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

/-! ## Clean First-Principles 2-Ball Rule Schemas & RSST Configuration Builders -/

/-- Human-readable degree interval constraint on a 2-ball rule sector `k ∈ 0..nU-1` around sender `u`
(where sector `k = 2` is the outgoing dart `u → v`):
- `.sp k lo hi`     constrains 1-ring spoke `k` to clamped degree `[lo..hi]`
- `.hat k lo hi`    constrains shared facial hat `k` to clamped degree `[lo..hi]`
- `.fan k fi lo hi` constrains private 2-ring fan `fi` of spoke `k` to clamped degree `[lo..hi]` -/
inductive RuleCond where
  | sp  (sector lo hi : Nat)
  | hat (sector lo hi : Nat)
  | fan (sector fi lo hi : Nat)
deriving DecidableEq, Repr, Inhabited

/-- A mirror-grouped positive 2-ball discharging rule schema at `scale = 10`.
Chiral schemas (`achiral = false`) automatically emit the pair `[p, mirrorPart3B p]`. -/
structure RuleSchema where
  achiral : Bool
  nU      : Nat
  weight  : Int
  conds   : List RuleCond
deriving DecidableEq, Repr, Inhabited

def fullRange : Range := ⟨5, 9⟩
def fullSub   : Sub   := ⟨fullRange, fullRange, #[]⟩

def buildPart3B (rs : RuleSchema) : Part3B :=
  let subsL := (List.range rs.nU).map fun k =>
    let spR := rs.conds.foldl (fun cur c =>
      match c with
      | .sp j lo hi => if Nat.beq j k then ⟨lo, hi⟩ else cur
      | _ => cur) fullRange
    let hatR := rs.conds.foldl (fun cur c =>
      match c with
      | .hat j lo hi => if Nat.beq j k then ⟨lo, hi⟩ else cur
      | _ => cur) fullRange
    let hasFan := rs.conds.any fun c =>
      match c with
      | .fan j _ _ _ => Nat.beq j k
      | _ => false
    let nf := if Nat.ble 5 spR.lo then spR.lo - 5 else 0
    let fansA :=
      if !hasFan then #[]
      else
        ((List.range nf).map fun fi =>
          rs.conds.foldl (fun cur c =>
            match c with
            | .fan j f lo hi => if Nat.beq j k && Nat.beq f fi then ⟨lo, hi⟩ else cur
            | _ => cur) fullRange).toArray
    { sp := spR, hat := hatR, fans := fansA : Sub }
  { nU := rs.nU, nV := 0, weight := rs.weight, subsU := subsL.toArray, subsV := #[] }

def expandSchemas (schemas : List RuleSchema) : Array Part3B :=
  (schemas.flatMap fun rs =>
    let p := buildPart3B rs
    if rs.achiral then [p] else [p, mirrorPart3B p]).toArray

def mirrorPermOfSchemas (schemas : List RuleSchema) : Array Nat :=
  let rec go : List RuleSchema → Nat → List Nat
    | [], _ => []
    | rs :: rest, idx =>
      if rs.achiral then idx :: go rest (idx + 1)
      else (idx + 1) :: idx :: go rest (idx + 2)
  (go schemas 0).toArray

/-- Interior neighbor `(false, b)` and ring neighbor `(true, t)` constructors for `ConfigSpec`. -/
def I (b : Nat) : Bool × Nat := (false, b)
def R (t : Nat) : Bool × Nat := (true, t)

def mkCfg (id ring : Nat) (rot : Array (Array (Bool × Nat))) : ConfigSpec :=
  { id, ring, m := rot.size, deg := rot.map Array.size, rot }

/-! ## Compact Hex Readers (Used Only When Replaying Optional Cached Witness Shards) -/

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

end DischargingExec
