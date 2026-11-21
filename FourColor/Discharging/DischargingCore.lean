/-!
# DischargingCore: Shared Discharging Data Structures & First-Principles Rule/Config Builders

Provides the shared `Init`-only data structures (`Range`, `Sub`, `Part3B`, `Cond`,
`ConfigSpec`, `EmbCert`, `RuleCond`, `RuleSchema`), rule mirror reflection (`mirrorPart3B`),
and variable site ordering (`siteKeyLt`).

Zero `sorry`, zero `@[extern]`, zero custom axioms, zero bitmasks, zero hex decoders.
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

end DischargingExec
