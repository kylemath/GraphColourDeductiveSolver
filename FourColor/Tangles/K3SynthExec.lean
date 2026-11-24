import SingleRuleK3
import FastTangleData633

/-!
# K3SynthExec: Pure `Std`-Backed Zero-Table `K3Prog` Synthesizer & Formal Equivalence to `SingleRuleK3`

Synthesizes all `79` prime 4-strand boundary tangles (`6 CapL + 42 Bimod + 31 CapR`, `17,620`
canonical entries) from `SingleRuleK3.K3Prog.seedK3` using `seedK3`, `glueK3`, `forgetVertex`,
and `54` 2-triangle `spokeGadget` invocations across `52` of the `79` prime tangle programs
(certifying degree-1 boundary hinge spokes via existential hub projection with zero extra axioms).
-/

namespace K3SynthExec
open SingleRuleK3 FastTangleExec FastTangleData633

instance : Inhabited K3Prog := ⟨.seedK3 0 1 2⟩

/-! ## 1. `O(N)` `Std.HashMap`-Backed Frontier Deduplication & Exact Equivalence to `evalK3ProgCanon` -/

def dedupFastAux : List FrontierState → Std.HashMap FrontierState Unit → List FrontierState → List FrontierState
  | [], _, acc => acc.reverse
  | x :: xs, seen, acc =>
      if seen.contains x then dedupFastAux xs seen acc
      else dedupFastAux xs (seen.insert x ()) (x :: acc)

def dedupFast (xs : List FrontierState) : List FrontierState :=
  dedupFastAux xs {} []

theorem mem_dedupFastAux :
    ∀ (xs : List FrontierState) (seen : Std.HashMap FrontierState Unit) (acc : List FrontierState)
      (hInv : ∀ z, seen.contains z = true → z ∈ acc) (y : FrontierState),
      y ∈ dedupFastAux xs seen acc ↔ y ∈ acc ∨ y ∈ xs
  | [], _, acc, _, y => by simp [dedupFastAux]
  | x :: xs, seen, acc, hInv, y => by
      unfold dedupFastAux
      by_cases hc : seen.contains x = true
      · rw [ite_eq_left hc, mem_dedupFastAux xs seen acc hInv y]
        have hx : x ∈ acc := hInv x hc
        constructor
        · rintro (ha | hxs)
          · exact Or.inl ha
          · exact Or.inr (List.mem_cons_of_mem x hxs)
        · rintro (ha | hcons)
          · exact Or.inl ha
          · rcases List.mem_cons.1 hcons with rfl | hxs
            · exact Or.inl hx
            · exact Or.inr hxs
      · rw [ite_eq_right hc]
        have hInv' : ∀ z, (seen.insert x ()).contains z = true → z ∈ x :: acc := by
          intro z hz
          simp only [Std.HashMap.contains_insert, Bool.or_eq_true] at hz
          rcases hz with hzx | hzs
          · rw [beq_iff_eq] at hzx; subst hzx; exact List.mem_cons_self
          · exact List.mem_cons_of_mem x (hInv z hzs)
        rw [mem_dedupFastAux xs (seen.insert x ()) (x :: acc) hInv' y]
        simp [List.mem_cons, or_left_comm, or_assoc]

theorem mem_dedupFast (xs : List FrontierState) (y : FrontierState) :
    y ∈ dedupFast xs ↔ y ∈ xs := by
  unfold dedupFast
  rw [mem_dedupFastAux xs {} [] (fun z hz => by simp at hz) y]
  simp

def evalK3ProgCanonFast : K3Prog → List FrontierState
  | .seedK3 u v w =>
      if (u != v) && (v != w) && (u != w) then
        [[(w, 2), (v, 1), (u, 0)]]
      else
        []
  | .glueK3 p a b w => evalGlueStep a b w (evalK3ProgCanonFast p)
  | .forgetVertex p h => dedupFast ((evalK3ProgCanonFast p).map (eraseVar h))

theorem mem_evalK3ProgCanonFast : ∀ (p : K3Prog) (st : FrontierState),
    st ∈ evalK3ProgCanonFast p ↔ st ∈ evalK3ProgCanon p
  | .seedK3 _ _ _, _ => Iff.rfl
  | .glueK3 p a b w, st => by
      simp only [evalK3ProgCanonFast, evalK3ProgCanon, evalGlueStep, List.mem_flatMap, List.mem_filter]
      constructor
      · rintro ⟨st0, h0, rest⟩; exact ⟨st0, (mem_evalK3ProgCanonFast p st0).1 h0, rest⟩
      · rintro ⟨st0, h0, rest⟩; exact ⟨st0, (mem_evalK3ProgCanonFast p st0).2 h0, rest⟩
  | .forgetVertex p h, st => by
      simp only [evalK3ProgCanonFast, evalK3ProgCanon, evalForgetStep,
        mem_dedupFast, mem_dedupList, List.mem_map]
      constructor
      · rintro ⟨st0, h0, rfl⟩; exact ⟨st0, (mem_evalK3ProgCanonFast p st0).1 h0, rfl⟩
      · rintro ⟨st0, h0, rfl⟩; exact ⟨st0, (mem_evalK3ProgCanonFast p st0).2 h0, rfl⟩

theorem evalK3ProgCanonFast_iff_validColoring (p : K3Prog) (col : Nat → Color4) :
    (∃ σ ∈ allPerms4, ∃ st ∈ evalK3ProgCanonFast p, Consistent st (applyPermTuple σ ∘ col)) ↔
      ValidProgColoring p col := by
  simp only [mem_evalK3ProgCanonFast]
  exact evalK3ProgCanon_iff_validColoring p col

/-! ## 2. Root-Seed Verification & Canonical Tangle Table Synthesis from `evalK3ProgCanonFast` -/

def startsFromSeedK3 : K3Prog → Bool
  | .seedK3 u v w => (u != v) && (v != w) && (u != w)
  | .glueK3 p _ _ _ => startsFromSeedK3 p
  | .forgetVertex p _ => startsFromSeedK3 p

@[inline] def isCanonArc (n code : Nat) : Bool :=
  canon n code == code

def allPerms4Arr : Array (Color4 × Color4 × Color4 × Color4) := allPerms4.toArray

def synthCapCanonTableExec (nRing : Nat) (portVerts : Array Nat) (p : K3Prog) :
    Array (Nat × Nat) := Id.run do
  let states := evalK3ProgCanonFast p
  let uV := portVerts[0]!
  let vV := portVerts[1]!
  let mut acc : Std.HashMap Nat Nat := {}
  for st in states do
    let cu0 := (lookupCol st uV).getD 0
    let cv0 := (lookupCol st vV).getD 0
    let rCols := (Array.range nRing).map fun s => (lookupCol st portVerts[2 + s]!).getD 0
    for σ in allPerms4Arr do
      let mut arcCode : Nat := 0
      for s in [0:nRing] do
        let cs := (applyPermTuple σ rCols[s]!).val
        arcCode := arcCode ||| shlFast cs (2 * s)
      if isCanonArc nRing arcCode && isProperOpenArc nRing arcCode then
        let cu := (applyPermTuple σ cu0).val
        let cv := (applyPermTuple σ cv0).val
        let bit := 1 <<< (4 * cu + cv)
        let prev := acc.getD arcCode 0
        acc := acc.insert arcCode (prev ||| bit)
  let mut out : Array (Nat × Nat) := #[]
  for (k, v) in acc.toList do
    if v != 0 then out := out.push (k, v)
  return out.qsort (fun a b => a.1 < b.1)

def synthBimodCanonTableExec (nTop nBot : Nat) (portVerts : Array Nat) (p : K3Prog) :
    Array (Nat × Array Nat) := Id.run do
  let states := evalK3ProgCanonFast p
  let u1V := portVerts[0]!
  let v1V := portVerts[1]!
  let u2V := portVerts[2]!
  let v2V := portVerts[3]!
  let nTot := nTop + nBot
  let mut acc : Std.HashMap Nat (Array Nat) := {}
  for st in states do
    let cu1_0 := (lookupCol st u1V).getD 0
    let cv1_0 := (lookupCol st v1V).getD 0
    let cu2_0 := (lookupCol st u2V).getD 0
    let cv2_0 := (lookupCol st v2V).getD 0
    let rCols := (Array.range nTot).map fun s => (lookupCol st portVerts[4 + s]!).getD 0
    for σ in allPerms4Arr do
      let mut arcCode : Nat := 0
      for s in [0:nTot] do
        let cs := (applyPermTuple σ rCols[s]!).val
        arcCode := arcCode ||| shlFast cs (2 * s)
      if isCanonArc nTot arcCode && isProperBimodPair nTop nBot arcCode then
        let p1 := 4 * (applyPermTuple σ cu1_0).val + (applyPermTuple σ cv1_0).val
        let p2 := 4 * (applyPermTuple σ cu2_0).val + (applyPermTuple σ cv2_0).val
        let row := match acc[arcCode]? with
          | some r => r
          | none => Array.replicate 16 0
        let row' := row.set! p1 (row[p1]! ||| (1 <<< p2))
        acc := acc.insert arcCode row'
  let mut out : Array (Nat × Array Nat) := #[]
  for (k, row) in acc.toList do
    if row.any (· != 0) then out := out.push (k, row)
  return out.qsort (fun a b => a.1 < b.1)

/-! ## 3. Explicit `K3Prog` Programs from `k3_pyramid_bytecode.json` (`72` Base + `2` Derived = `74`) -/

def k3prog_L_00 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 4 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 4 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 0 2 6
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 6 5
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 2
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 0 6 7
  SingleRuleK3.K3Prog.glueK3 p7 0 7 8
def ports_L_00 : Array Nat := #[0, 1, 3, 4, 5, 6, 7, 8]

def k3prog_L_01 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 3 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 2 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 4
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 2
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 0 5 6
  SingleRuleK3.K3Prog.glueK3 p6 0 6 7
def ports_L_01 : Array Nat := #[0, 1, 3, 4, 5, 6, 7]

def k3prog_L_02 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 4 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 4 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 0 2 6
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 6 5
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 2
  SingleRuleK3.K3Prog.glueK3 p6 0 6 7
def ports_L_02 : Array Nat := #[0, 1, 3, 4, 5, 6, 7]

def k3prog_L_03 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 5 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 4 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 6
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 0 2 7
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 7 6
  let p7 := SingleRuleK3.K3Prog.forgetVertex p6 2
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 0 7 8
  SingleRuleK3.K3Prog.glueK3 p8 0 8 9
def ports_L_03 : Array Nat := #[0, 1, 3, 4, 5, 6, 7, 8, 9]

def k3prog_L_04 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 3 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 2 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 4
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 2
  SingleRuleK3.K3Prog.glueK3 p5 0 5 6
def ports_L_04 : Array Nat := #[0, 1, 3, 4, 5, 6]

def k3prog_L_05 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 3 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 4
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 2
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 1 4 8
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 4 5 9
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 9 8
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 4
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 1 8 7
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 1 7 6
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 5 9 10
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 3 5 11
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 5 11 10
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 5
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 3 11 12
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 0 3 13
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 3 13 12
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 3
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 0 13 14
  SingleRuleK3.K3Prog.glueK3 p20 0 14 15
def ports_L_05 : Array Nat := #[0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

def k3prog_M_00 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 6
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 6 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 5 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 0 1 1200
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 0 1200 3
  SingleRuleK3.K3Prog.forgetVertex p5 1200
def ports_M_00 : Array Nat := #[0, 1, 0, 2, 3, 4, 5, 6]

def k3prog_M_01 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 5 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 1 1200
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 0 1200 3
  SingleRuleK3.K3Prog.forgetVertex p4 1200
def ports_M_01 : Array Nat := #[0, 1, 0, 2, 3, 4, 5]

def k3prog_M_02 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 1 1200
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 1200 3
  SingleRuleK3.K3Prog.forgetVertex p3 1200
def ports_M_02 : Array Nat := #[0, 1, 0, 2, 3, 4]

def k3prog_M_03 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 1 2 0
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 3 7
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 7 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 6 5
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 3 7 8
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 1 3 9
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 9 8
  let p8 := SingleRuleK3.K3Prog.forgetVertex p7 3
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 0 1 1200
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 0 1200 4
  SingleRuleK3.K3Prog.forgetVertex p10 1200
def ports_M_03 : Array Nat := #[0, 1, 0, 2, 4, 5, 6, 7, 8, 9]

def k3prog_M_04 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 1 2 0
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 3 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 3 5 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 3 7
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 3 7 6
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 3
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 0 1 1200
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 0 1200 4
  SingleRuleK3.K3Prog.forgetVertex p8 1200
def ports_M_04 : Array Nat := #[0, 1, 0, 2, 4, 5, 6, 7]

def k3prog_M_05 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 1100
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 4 1100 2
  let p3 := SingleRuleK3.K3Prog.forgetVertex p2 1100
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 2 3
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 0 4 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 4 5 2
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 1 4 9
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 9 3
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 4
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 2 5 6
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 3 9 8
  SingleRuleK3.K3Prog.glueK3 p11 3 8 7
def ports_M_05 : Array Nat := #[0, 1, 2, 3, 5, 6, 7, 8, 9]

def k3prog_M_06 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 3 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 3 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 3 2 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 3 5 4
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 3
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 5 9
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 9 8
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 8 7
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 5 9 10
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 5 11
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 5 11 10
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 5
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 1 4 12
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 4 12 11
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 4
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 0 1 1200
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 0 1200 6
  SingleRuleK3.K3Prog.forgetVertex p17 1200
def ports_M_06 : Array Nat := #[0, 1, 0, 2, 6, 7, 8, 9, 10, 11, 12]

def k3prog_M_07 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 2 4 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 2 4 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 4 1100
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 1100 0
  let p4 := SingleRuleK3.K3Prog.forgetVertex p3 1100
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 4 0 1
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 0 4 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 4 6 5
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 1 4 11
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 11 3
  let p10 := SingleRuleK3.K3Prog.forgetVertex p9 4
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 5 6 7
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 2 5 8
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 5 8 7
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 5
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 3 11 10
  SingleRuleK3.K3Prog.glueK3 p15 3 10 9
def ports_M_07 : Array Nat := #[0, 1, 2, 3, 6, 7, 8, 9, 10, 11]

def k3prog_M_08 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 1 2 0
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 3 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 6 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 3 6 7
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 1 3 8
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 8 7
  let p7 := SingleRuleK3.K3Prog.forgetVertex p6 3
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 0 1 1200
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 0 1200 4
  SingleRuleK3.K3Prog.forgetVertex p9 1200
def ports_M_08 : Array Nat := #[0, 1, 0, 2, 4, 5, 6, 7, 8]

def k3prog_M_09 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 3 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 3 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 3 2 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 3 5 4
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 3
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 5 9
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 4 5 10
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 5 10 9
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 5
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 1 4 11
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 11 10
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 4
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 2 9 8
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 2 8 7
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 0 1 1200
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 0 1200 6
  SingleRuleK3.K3Prog.forgetVertex p16 1200
def ports_M_09 : Array Nat := #[0, 1, 0, 2, 6, 7, 8, 9, 10, 11]

def k3prog_M_10 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 3 4 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 3 4 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 3 4 1100
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 1100 0
  let p4 := SingleRuleK3.K3Prog.forgetVertex p3 1100
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 4 0 1
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 0 4 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 4 6 2
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 1 4 11
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 11 5
  let p10 := SingleRuleK3.K3Prog.forgetVertex p9 4
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 2 6 7
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 3 5 9
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 5 9 10
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 5 10 11
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 5
  SingleRuleK3.K3Prog.glueK3 p15 3 9 8
def ports_M_10 : Array Nat := #[0, 1, 2, 3, 6, 7, 8, 9, 10, 11]

def k3prog_M_11 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 3 4 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 3 4 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 3 4 1100
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 1100 0
  let p4 := SingleRuleK3.K3Prog.forgetVertex p3 1100
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 4 0 1
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 0 4 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 4 6 2
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 1 4 12
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 12 5
  let p10 := SingleRuleK3.K3Prog.forgetVertex p9 4
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 2 6 7
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 3 5 10
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 5 10 11
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 5 11 12
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 5
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 3 10 9
  SingleRuleK3.K3Prog.glueK3 p16 3 9 8
def ports_M_11 : Array Nat := #[0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12]

def k3prog_M_12 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 3 4 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 3 4 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 3 4 1100
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 1100 0
  let p4 := SingleRuleK3.K3Prog.forgetVertex p3 1100
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 4 0 1
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 0 4 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 4 6 2
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 1 4 12
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 12 5
  let p10 := SingleRuleK3.K3Prog.forgetVertex p9 4
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 2 6 7
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 2 7 8
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 3 5 10
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 5 10 11
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 11 12
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 5
  SingleRuleK3.K3Prog.glueK3 p16 3 10 9
def ports_M_12 : Array Nat := #[0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12]

def k3prog_M_13 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 1100
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 4 1100 2
  let p3 := SingleRuleK3.K3Prog.forgetVertex p2 1100
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 2 3
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 0 4 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 4 5 2
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 1 4 8
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 8 3
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 4
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 2 5 6
  SingleRuleK3.K3Prog.glueK3 p10 3 8 7
def ports_M_13 : Array Nat := #[0, 1, 2, 3, 5, 6, 7, 8]

def k3prog_M_14 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 4 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 2 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 3 5
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 0 2 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 6 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 7 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 5 11
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 1 5 12
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 5 12 11
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 5
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 3 11 10
  SingleRuleK3.K3Prog.glueK3 p13 3 10 9
def ports_M_14 : Array Nat := #[0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12]

def k3prog_M_15 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 4 3 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 4 3 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 4 5 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 3 1100
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 1100 0
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 1100
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 4 0 1
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 0 4 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 7 2
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 1 4 13
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 13 6
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 4
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 2 7 8
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 2 8 9
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 3 5 10
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 6 11
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 5 11 10
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 5
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 6 11 12
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 6 12 13
  SingleRuleK3.K3Prog.forgetVertex p19 6
def ports_M_15 : Array Nat := #[0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13]

def k3prog_M_16 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 2 3 5
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 2 5 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 3 5 7
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 5 4 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 5 6 7
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 1100
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 4 1100 0
  let p8 := SingleRuleK3.K3Prog.forgetVertex p7 1100
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 0 1
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 0 4 8
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 8 2
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 1 4 14
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 14 6
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 4
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 2 8 9
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 2 9 10
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 3 7 11
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 6 7 12
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 7 12 11
  let p20 := SingleRuleK3.K3Prog.forgetVertex p19 7
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 6 12 13
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 6 13 14
  SingleRuleK3.K3Prog.forgetVertex p22 6
def ports_M_16 : Array Nat := #[0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14]

def k3prog_M_17 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 3 5 6
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 3 5 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 3 4 2
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 3 4 1100
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 1100 0
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 1100
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 4 0 1
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 0 4 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 7 2
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 1 4 14
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 14 5
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 4
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 5 6 13
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 5 13 14
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 5
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 2 7 8
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 2 8 9
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 3 6 11
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 6 11 12
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 6 12 13
  let p20 := SingleRuleK3.K3Prog.forgetVertex p19 6
  SingleRuleK3.K3Prog.glueK3 p20 3 11 10
def ports_M_17 : Array Nat := #[0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14]

def k3prog_M_18 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 4 5 6
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 4 5 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 4 3 1100
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 3 1100 1
  let p4 := SingleRuleK3.K3Prog.forgetVertex p3 1100
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 3 1 0
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 0 2
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 3 10
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 10 4
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 6 11
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 11 10
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 4
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 1 3 14
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 3 14 5
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 3
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 6 13
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 5 13 14
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 5
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 6 11 12
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 6 12 13
  let p20 := SingleRuleK3.K3Prog.forgetVertex p19 6
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 2 10 9
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 2 9 8
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 0 1 1200
  let p24 := SingleRuleK3.K3Prog.glueK3 p23 0 1200 7
  SingleRuleK3.K3Prog.forgetVertex p24 1200
def ports_M_18 : Array Nat := #[0, 1, 0, 2, 7, 8, 9, 10, 11, 12, 13, 14]

def k3prog_M_19 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 4 5 6
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 4 5 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 4 3 1100
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 3 1100 1
  let p4 := SingleRuleK3.K3Prog.forgetVertex p3 1100
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 3 1 0
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 0 2
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 3 9
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 9 4
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 1 3 15
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 15 5
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 3
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 2 9 8
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 9 10
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 4 6 11
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 4 11 10
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 4
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 6 11 12
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 5 6 13
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 6 13 12
  let p20 := SingleRuleK3.K3Prog.forgetVertex p19 6
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 5 13 14
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 5 14 15
  let p23 := SingleRuleK3.K3Prog.forgetVertex p22 5
  let p24 := SingleRuleK3.K3Prog.glueK3 p23 0 1 1200
  let p25 := SingleRuleK3.K3Prog.glueK3 p24 0 1200 7
  SingleRuleK3.K3Prog.forgetVertex p25 1200
def ports_M_19 : Array Nat := #[0, 1, 0, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15]

def k3prog_M_20 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 4 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 5 2
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 2 3
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 0 5 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 5 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 5 7 6
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 5
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 1 3 10
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 3 10 9
  SingleRuleK3.K3Prog.glueK3 p11 3 9 8
def ports_M_20 : Array Nat := #[0, 1, 2, 3, 6, 7, 8, 9, 10]

def k3prog_M_21 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 4 1 0
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 4 1 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 4 5 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 1 1100
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 1100 2
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 1100
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 4 2 3
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 0 4 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 7 2
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 4 10
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 10 6
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 4
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 2 7 8
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 3 10 9
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 6 10 11
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 6 12
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 6 12 11
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 6
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 5 12 13
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 1 5 14
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 5 14 13
  SingleRuleK3.K3Prog.forgetVertex p20 5
def ports_M_21 : Array Nat := #[0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14]

def k3prog_M_22 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 4 3 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 4 3 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 4 5 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 3 1100
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 1100 0
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 1100
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 4 0 1
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 0 4 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 7 2
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 1 4 14
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 14 6
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 4
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 2 7 8
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 3 5 11
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 5 6 12
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 12 11
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 5
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 6 12 13
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 6 13 14
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 6
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 3 11 10
  SingleRuleK3.K3Prog.glueK3 p20 3 10 9
def ports_M_22 : Array Nat := #[0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14]

def k3prog_M_23 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 4 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 2 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 3 5
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 0 2 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 6 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 7 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 5 11
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 11 10
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 3 10 9
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 5 11 12
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 1 5 13
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 5 13 12
  SingleRuleK3.K3Prog.forgetVertex p14 5
def ports_M_23 : Array Nat := #[0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13]

def k3prog_M_24 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 4 3 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 4 3 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 4 5 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 3 1100
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 1100 0
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 1100
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 4 0 1
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 0 4 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 7 2
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 1 4 14
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 14 6
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 4
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 2 7 8
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 2 8 9
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 3 5 10
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 10 11
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 5 6 12
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 5 12 11
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 5
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 6 12 13
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 6 13 14
  SingleRuleK3.K3Prog.forgetVertex p20 6
def ports_M_24 : Array Nat := #[0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14]

def k3prog_M_25 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 4 0 6
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 4 0 1
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 4 1 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 0 1100
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 1100 2
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 1100
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 4 2 3
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 4 9
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 9 6
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 4 12
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 12 5
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 4
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 0 6 7
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 6 7 8
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 6 8 9
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 6
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 2 9 10
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 3 12 11
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 5 12 13
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 1 5 14
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 5 14 13
  SingleRuleK3.K3Prog.forgetVertex p20 5
def ports_M_25 : Array Nat := #[0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14]

def k3prog_M_26 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 2 1 0
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 2 1 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 3 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 4 7
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 7 6
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 4 7 8
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 4 9
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 4 9 8
  let p8 := SingleRuleK3.K3Prog.forgetVertex p7 4
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 9 10
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 1 3 11
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 3 11 10
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 3
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 0 1 1200
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 0 1200 5
  SingleRuleK3.K3Prog.forgetVertex p14 1200
def ports_M_26 : Array Nat := #[0, 1, 0, 2, 5, 6, 7, 8, 9, 10, 11]

def k3prog_M_27 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 2 1 0
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 2 1 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 3 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 4 8
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 8 7
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 7 6
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 4 8 9
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 4 10
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 10 9
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 4
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 1 3 11
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 3 11 10
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 3
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 0 1 1200
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 0 1200 5
  SingleRuleK3.K3Prog.forgetVertex p14 1200
def ports_M_27 : Array Nat := #[0, 1, 0, 2, 5, 6, 7, 8, 9, 10, 11]

def k3prog_M_28 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 6
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 4 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 6 2
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 2 3
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 1 3 5
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 0 6 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 6 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 6 8 7
  let p10 := SingleRuleK3.K3Prog.forgetVertex p9 6
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 3 5 11
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 3 11 10
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 3 10 9
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 5 11 12
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 1 5 13
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 5 13 12
  SingleRuleK3.K3Prog.forgetVertex p16 5
def ports_M_28 : Array Nat := #[0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13]

def k3prog_M_29 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 4 3 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 4 3 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 4 5 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 6 7
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 3 1100
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 4 1100 0
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 1100
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 4 0 1
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 0 4 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 8 2
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 1 4 15
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 15 7
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 4
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 2 8 9
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 3 5 10
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 10 11
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 5 6 12
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 5 12 11
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 5
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 6 7 13
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 6 13 12
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 6
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 7 13 14
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 7 14 15
  SingleRuleK3.K3Prog.forgetVertex p23 7
def ports_M_29 : Array Nat := #[0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15]

def k3prog_M_30 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 5 6 7
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 5 6 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 5 4 1100
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 1100 1
  let p4 := SingleRuleK3.K3Prog.forgetVertex p3 1100
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 4 1 0
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 4 0 2
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 4 2 3
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 4 11
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 11 5
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 5 7 12
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 5 12 11
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 5
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 1 4 16
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 4 16 6
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 4
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 0 2 8
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 2 8 9
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 3 11 10
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 7 12 13
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 6 7 14
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 7 14 13
  let p22 := SingleRuleK3.K3Prog.forgetVertex p21 7
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 6 14 15
  let p24 := SingleRuleK3.K3Prog.glueK3 p23 6 15 16
  SingleRuleK3.K3Prog.forgetVertex p24 6
def ports_M_30 : Array Nat := #[0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16]

def k3prog_M_31 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 4 2 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 4 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 3 6
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 4 6 5
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 4
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 0 2 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 7 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 2 8 9
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 6 11
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 5 6 12
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 6 12 11
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 6
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 1 5 13
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 13 12
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 5
  SingleRuleK3.K3Prog.glueK3 p16 3 11 10
def ports_M_31 : Array Nat := #[0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13]

def k3prog_M_32 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 2 3 5
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 2 5 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 3 5 7
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 5 4 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 5 6 7
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 1100
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 4 1100 0
  let p8 := SingleRuleK3.K3Prog.forgetVertex p7 1100
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 0 1
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 0 4 8
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 8 2
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 1 4 14
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 14 6
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 4
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 6 7 13
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 6 13 14
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 6
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 3 7 12
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 7 12 13
  let p20 := SingleRuleK3.K3Prog.forgetVertex p19 7
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 2 8 9
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 2 9 10
  SingleRuleK3.K3Prog.glueK3 p22 3 12 11
def ports_M_32 : Array Nat := #[0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14]

def k3prog_M_33 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 4 3 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 4 3 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 4 5 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 3 1100
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 1100 0
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 1100
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 4 0 1
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 0 4 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 7 2
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 1 4 14
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 14 6
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 4
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 2 7 8
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 2 8 9
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 3 5 11
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 6 12
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 5 12 11
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 5
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 6 12 13
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 6 13 14
  let p20 := SingleRuleK3.K3Prog.forgetVertex p19 6
  SingleRuleK3.K3Prog.glueK3 p20 3 11 10
def ports_M_33 : Array Nat := #[0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14]

def k3prog_M_34 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 4 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 2 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 6 5
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 6 3
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 6 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 6 7 5
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 6
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 1 5 15
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 5 15 7
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 5
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 0 2 8
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 2 8 9
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 2 9 10
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 3 7 13
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 7 13 14
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 7 14 15
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 7
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 3 13 12
  SingleRuleK3.K3Prog.glueK3 p20 3 12 11
def ports_M_34 : Array Nat := #[0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15]

def k3prog_M_35 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 2 3 5
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 2 5 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 3 5 8
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 5 4 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 5 6 8
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 4 6 7
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 7 6 9
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 6 9 8
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 6
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 2 4 1100
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 1100 0
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 1100
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 0 1
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 0 4 10
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 4 10 2
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 3 8 14
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 8 14 9
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 8
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 1 4 18
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 4 18 7
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 4
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 2 10 11
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 2 11 12
  let p24 := SingleRuleK3.K3Prog.glueK3 p23 3 14 13
  let p25 := SingleRuleK3.K3Prog.glueK3 p24 9 14 15
  let p26 := SingleRuleK3.K3Prog.glueK3 p25 7 9 16
  let p27 := SingleRuleK3.K3Prog.glueK3 p26 9 16 15
  let p28 := SingleRuleK3.K3Prog.forgetVertex p27 9
  let p29 := SingleRuleK3.K3Prog.glueK3 p28 7 16 17
  let p30 := SingleRuleK3.K3Prog.glueK3 p29 7 17 18
  SingleRuleK3.K3Prog.forgetVertex p30 7
def ports_M_35 : Array Nat := #[0, 1, 2, 3, 10, 11, 12, 13, 14, 15, 16, 17, 18]

def k3prog_M_36 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 1 2 0
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 3 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 3 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 3 6 7
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 3 4 8
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 8 7
  let p7 := SingleRuleK3.K3Prog.forgetVertex p6 3
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 8 9
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 1 4 10
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 10 9
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 4
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 0 1 1200
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 0 1200 5
  SingleRuleK3.K3Prog.forgetVertex p13 1200
def ports_M_36 : Array Nat := #[0, 1, 0, 2, 5, 6, 7, 8, 9, 10]

def k3prog_M_37 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 6
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 6 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 6 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 5 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 0 1 1200
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 0 1200 3
  SingleRuleK3.K3Prog.forgetVertex p5 1200
def ports_M_37 : Array Nat := #[0, 1, 0, 2, 3, 4, 5, 6]

def k3prog_M_38 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 5
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 5 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 5 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 1 1200
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 0 1200 3
  SingleRuleK3.K3Prog.forgetVertex p4 1200
def ports_M_38 : Array Nat := #[0, 1, 0, 2, 3, 4, 5]

def k3prog_R_00 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 3 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 2 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 4
  SingleRuleK3.K3Prog.forgetVertex p4 2
def ports_R_00 : Array Nat := #[0, 1, 3, 4, 5]

def k3prog_R_01 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 4 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 3
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 2
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 0 4 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 4 5 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 7 6
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 4
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 5 8
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 5 8 7
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 5
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 3 8 9
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 1 3 10
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 3 10 9
  SingleRuleK3.K3Prog.forgetVertex p15 3
def ports_R_01 : Array Nat := #[0, 1, 6, 7, 8, 9, 10]

def k3prog_R_02 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 4 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 3
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 2
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 0 4 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 4 5 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 7 6
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 4
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 5 7 8
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 3 5 9
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 5 9 8
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 5
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 3 9 10
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 1 3 11
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 3 11 10
  SingleRuleK3.K3Prog.forgetVertex p16 3
def ports_R_02 : Array Nat := #[0, 1, 6, 7, 8, 9, 10, 11]

def k3prog_R_03 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 3 6 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 3 4 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 6 4 7
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 2 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 5 7
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 2 1100
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 1100 0
  let p8 := SingleRuleK3.K3Prog.forgetVertex p7 1100
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 2 0 1
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 0 2 8
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 2 8 3
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 3 6 9
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 3 9 8
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 3
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 6 7 10
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 6 10 9
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 6
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 1 2 14
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 2 14 5
  let p20 := SingleRuleK3.K3Prog.forgetVertex p19 2
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 7 10 11
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 5 7 12
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 7 12 11
  let p24 := SingleRuleK3.K3Prog.forgetVertex p23 7
  let p25 := SingleRuleK3.K3Prog.glueK3 p24 5 12 13
  let p26 := SingleRuleK3.K3Prog.glueK3 p25 5 13 14
  SingleRuleK3.K3Prog.forgetVertex p26 5
def ports_R_03 : Array Nat := #[0, 1, 8, 9, 10, 11, 12, 13, 14]

def k3prog_R_04 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 4 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 2 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 6
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 6 3
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 2
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 0 4 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 5 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 8 7
  let p10 := SingleRuleK3.K3Prog.forgetVertex p9 4
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 5 8 9
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 5 6 10
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 5 10 9
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 5
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 6 10 11
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 3 6 12
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 6 12 11
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 6
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 3 12 13
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 1 3 14
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 3 14 13
  SingleRuleK3.K3Prog.forgetVertex p21 3
def ports_R_04 : Array Nat := #[0, 1, 7, 8, 9, 10, 11, 12, 13, 14]

def k3prog_R_05 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 4 2 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 4 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 4 2 1100
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 1100 0
  let p4 := SingleRuleK3.K3Prog.forgetVertex p3 1100
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 0 1
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 0 2 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 6 3
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 1 2 12
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 2 12 5
  let p10 := SingleRuleK3.K3Prog.forgetVertex p9 2
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 3 6 7
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 3 4 8
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 3 8 7
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 3
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 4 8 9
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 4 5 10
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 4 10 9
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 4
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 5 10 11
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 5 11 12
  SingleRuleK3.K3Prog.forgetVertex p20 5
def ports_R_05 : Array Nat := #[0, 1, 6, 7, 8, 9, 10, 11, 12]

def k3prog_R_06 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 2 4 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 2 4 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 5 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 4 1100
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 1100 0
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 1100
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 0 1
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 0 2 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 7 3
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 1 2 13
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 2 13 6
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 2
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 3 7 8
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 3 4 9
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 3 9 8
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 3
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 4 5 10
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 4 10 9
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 4
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 5 6 11
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 5 11 10
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 5
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 6 11 12
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 6 12 13
  SingleRuleK3.K3Prog.forgetVertex p23 6
def ports_R_06 : Array Nat := #[0, 1, 7, 8, 9, 10, 11, 12, 13]

def k3prog_R_07 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 4 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 2 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 6
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 6 3
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 2
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 0 4 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 5 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 8 7
  let p10 := SingleRuleK3.K3Prog.forgetVertex p9 4
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 5 6 9
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 5 9 8
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 5
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 6 9 10
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 3 6 11
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 6 11 10
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 6
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 3 11 12
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 1 3 13
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 3 13 12
  SingleRuleK3.K3Prog.forgetVertex p20 3
def ports_R_07 : Array Nat := #[0, 1, 7, 8, 9, 10, 11, 12, 13]

def k3prog_R_08 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 4 2 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 4 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 4 2 1100
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 1100 0
  let p4 := SingleRuleK3.K3Prog.forgetVertex p3 1100
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 0 1
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 0 2 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 6 3
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 1 2 11
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 2 11 5
  let p10 := SingleRuleK3.K3Prog.forgetVertex p9 2
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 3 6 7
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 3 4 8
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 3 8 7
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 3
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 4 5 9
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 4 9 8
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 4
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 5 9 10
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 5 10 11
  SingleRuleK3.K3Prog.forgetVertex p19 5
def ports_R_08 : Array Nat := #[0, 1, 6, 7, 8, 9, 10, 11]

def k3prog_R_09 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 3 6 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 3 4 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 6 4 7
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 2 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 5 7
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 2 1100
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 1100 0
  let p8 := SingleRuleK3.K3Prog.forgetVertex p7 1100
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 2 0 1
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 0 2 8
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 2 8 3
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 1 2 14
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 2 14 5
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 2
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 3 8 9
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 3 6 10
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 3 10 9
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 3
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 6 7 11
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 6 11 10
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 6
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 5 7 12
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 7 12 11
  let p24 := SingleRuleK3.K3Prog.forgetVertex p23 7
  let p25 := SingleRuleK3.K3Prog.glueK3 p24 5 12 13
  let p26 := SingleRuleK3.K3Prog.glueK3 p25 5 13 14
  SingleRuleK3.K3Prog.forgetVertex p26 5
def ports_R_09 : Array Nat := #[0, 1, 8, 9, 10, 11, 12, 13, 14]

def k3prog_R_10 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 2 4 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 2 4 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 5 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 4 1100
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 1100 0
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 1100
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 0 1
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 0 2 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 7 3
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 1 2 14
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 2 14 6
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 2
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 3 7 8
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 3 4 9
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 3 9 8
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 3
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 4 5 10
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 4 10 9
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 4
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 5 10 11
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 5 6 12
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 5 12 11
  let p22 := SingleRuleK3.K3Prog.forgetVertex p21 5
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 6 12 13
  let p24 := SingleRuleK3.K3Prog.glueK3 p23 6 13 14
  SingleRuleK3.K3Prog.forgetVertex p24 6
def ports_R_10 : Array Nat := #[0, 1, 7, 8, 9, 10, 11, 12, 13, 14]

def k3prog_R_11 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 4 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 3
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 2
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 0 4 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 4 6 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 5 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 8 7
  let p10 := SingleRuleK3.K3Prog.forgetVertex p9 4
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 3 5 9
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 5 9 8
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 5
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 3 9 10
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 1 3 11
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 3 11 10
  SingleRuleK3.K3Prog.forgetVertex p16 3
def ports_R_11 : Array Nat := #[0, 1, 6, 7, 8, 9, 10, 11]

def k3prog_R_12 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 2 1 0
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 2 1 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 1 1100
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 1100 4
  let p4 := SingleRuleK3.K3Prog.forgetVertex p3 1100
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 5 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 0 2 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 7 4
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 2 3 12
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 2 12 6
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 2
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 4 7 8
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 5 9
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 4 9 8
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 4
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 5 6 10
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 5 10 9
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 5
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 6 10 11
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 6 11 12
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 6
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 3 12 13
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 1 3 14
  let p24 := SingleRuleK3.K3Prog.glueK3 p23 3 14 13
  SingleRuleK3.K3Prog.forgetVertex p24 3
def ports_R_12 : Array Nat := #[0, 1, 7, 8, 9, 10, 11, 12, 13, 14]

def k3prog_R_13 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 2 4 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 2 4 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 5 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 6 7
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 1100
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 1100 0
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 1100
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 0 1
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 0 2 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 2 8 3
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 1 2 15
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 2 15 7
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 2
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 3 8 9
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 3 4 10
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 3 10 9
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 3
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 4 5 11
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 4 11 10
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 4
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 5 6 12
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 5 12 11
  let p22 := SingleRuleK3.K3Prog.forgetVertex p21 5
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 6 7 13
  let p24 := SingleRuleK3.K3Prog.glueK3 p23 6 13 12
  let p25 := SingleRuleK3.K3Prog.forgetVertex p24 6
  let p26 := SingleRuleK3.K3Prog.glueK3 p25 7 13 14
  let p27 := SingleRuleK3.K3Prog.glueK3 p26 7 14 15
  SingleRuleK3.K3Prog.forgetVertex p27 7
def ports_R_13 : Array Nat := #[0, 1, 8, 9, 10, 11, 12, 13, 14, 15]

def k3prog_R_14 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 2 4 5
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 2 5 6
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 4 5 7
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 5 6 8
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 5 8 7
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 3
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 4 1100
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 1100 0
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 1100
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 2 0 1
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 0 2 9
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 2 9 3
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 3 4 11
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 4 11 7
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 4
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 3 9 10
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 3 10 11
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 3
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 7 8 12
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 7 12 11
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 7
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 1 2 16
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 2 16 6
  let p24 := SingleRuleK3.K3Prog.forgetVertex p23 2
  let p25 := SingleRuleK3.K3Prog.glueK3 p24 8 12 13
  let p26 := SingleRuleK3.K3Prog.glueK3 p25 6 8 14
  let p27 := SingleRuleK3.K3Prog.glueK3 p26 8 14 13
  let p28 := SingleRuleK3.K3Prog.forgetVertex p27 8
  let p29 := SingleRuleK3.K3Prog.glueK3 p28 6 14 15
  let p30 := SingleRuleK3.K3Prog.glueK3 p29 6 15 16
  SingleRuleK3.K3Prog.forgetVertex p30 6
def ports_R_14 : Array Nat := #[0, 1, 9, 10, 11, 12, 13, 14, 15, 16]

def k3prog_R_15 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 4 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 2 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 6
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 6 3
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 2
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 0 4 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 7 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 5 9
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 9 8
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 4
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 5 9 10
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 5 6 11
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 5 11 10
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 5
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 6 11 12
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 3 6 13
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 6 13 12
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 6
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 3 13 14
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 1 3 15
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 3 15 14
  SingleRuleK3.K3Prog.forgetVertex p22 3
def ports_R_15 : Array Nat := #[0, 1, 7, 8, 9, 10, 11, 12, 13, 14, 15]

def k3prog_R_16 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 2 3 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 2 4 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 4 5 8
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 3 4 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 8 7
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 4 7 6
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 4
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 3 1100
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 1100 0
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 1100
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 2 0 1
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 0 2 9
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 2 9 3
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 1 2 17
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 2 17 5
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 2
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 3 9 10
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 3 6 11
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 3 11 10
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 3
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 6 7 12
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 6 12 11
  let p22 := SingleRuleK3.K3Prog.forgetVertex p21 6
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 7 8 13
  let p24 := SingleRuleK3.K3Prog.glueK3 p23 7 13 12
  let p25 := SingleRuleK3.K3Prog.forgetVertex p24 7
  let p26 := SingleRuleK3.K3Prog.glueK3 p25 8 13 14
  let p27 := SingleRuleK3.K3Prog.glueK3 p26 5 8 15
  let p28 := SingleRuleK3.K3Prog.glueK3 p27 8 15 14
  let p29 := SingleRuleK3.K3Prog.forgetVertex p28 8
  let p30 := SingleRuleK3.K3Prog.glueK3 p29 5 15 16
  let p31 := SingleRuleK3.K3Prog.glueK3 p30 5 16 17
  SingleRuleK3.K3Prog.forgetVertex p31 5
def ports_R_16 : Array Nat := #[0, 1, 9, 10, 11, 12, 13, 14, 15, 16, 17]

def k3prog_R_17 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 3 7 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 3 4 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 7 4 8
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 2 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 5 8
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 5 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 6 5 9
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 5 9 8
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 5
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 2 1100
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 2 1100 0
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 1100
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 2 0 1
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 0 2 10
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 2 10 3
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 7 8 14
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 8 14 9
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 8
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 1 2 18
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 2 18 6
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 2
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 3 10 11
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 3 7 12
  let p24 := SingleRuleK3.K3Prog.glueK3 p23 3 12 11
  let p25 := SingleRuleK3.K3Prog.forgetVertex p24 3
  let p26 := SingleRuleK3.K3Prog.glueK3 p25 7 12 13
  let p27 := SingleRuleK3.K3Prog.glueK3 p26 7 13 14
  let p28 := SingleRuleK3.K3Prog.forgetVertex p27 7
  let p29 := SingleRuleK3.K3Prog.glueK3 p28 9 14 15
  let p30 := SingleRuleK3.K3Prog.glueK3 p29 6 9 16
  let p31 := SingleRuleK3.K3Prog.glueK3 p30 9 16 15
  let p32 := SingleRuleK3.K3Prog.forgetVertex p31 9
  let p33 := SingleRuleK3.K3Prog.glueK3 p32 6 16 17
  let p34 := SingleRuleK3.K3Prog.glueK3 p33 6 17 18
  SingleRuleK3.K3Prog.forgetVertex p34 6
def ports_R_17 : Array Nat := #[0, 1, 10, 11, 12, 13, 14, 15, 16, 17, 18]

def k3prog_R_18 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 1 0 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 3 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 4
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 2
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 5 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 6 5 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 5 7 4
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 5
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 0 4 8
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 8 7
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 4
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 7 8 9
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 6 7 10
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 7 10 9
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 7
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 6 10 11
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 3 6 12
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 6 12 11
  let p20 := SingleRuleK3.K3Prog.forgetVertex p19 6
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 3 12 13
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 1 3 14
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 3 14 13
  SingleRuleK3.K3Prog.forgetVertex p23 3
def ports_R_18 : Array Nat := #[0, 1, 8, 9, 10, 11, 12, 13, 14]

def k3prog_R_19 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 1 3 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 0
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 3 2 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 0 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 6
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 2
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 0 5 4
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 4 5 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 5 7 6
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 5
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 6 12
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 6 12 7
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 6
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 0 4 8
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 4 8 9
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 4 7 10
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 4 10 9
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 4
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 7 10 11
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 7 11 12
  let p20 := SingleRuleK3.K3Prog.forgetVertex p19 7
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 3 12 13
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 1 3 14
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 3 14 13
  SingleRuleK3.K3Prog.forgetVertex p23 3
def ports_R_19 : Array Nat := #[0, 1, 8, 9, 10, 11, 12, 13, 14]

def k3prog_R_20 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 4 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 6
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 3 7
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 7 6
  let p7 := SingleRuleK3.K3Prog.forgetVertex p6 2
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 0 4 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 5 9
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 9 8
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 4
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 5 6 10
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 5 10 9
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 5
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 6 7 11
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 6 11 10
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 6
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 7 11 12
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 3 7 13
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 7 13 12
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 7
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 3 13 14
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 1 3 15
  let p24 := SingleRuleK3.K3Prog.glueK3 p23 3 15 14
  SingleRuleK3.K3Prog.forgetVertex p24 3
def ports_R_20 : Array Nat := #[0, 1, 8, 9, 10, 11, 12, 13, 14, 15]

def k3prog_R_21 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 2 1 0
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 2 1 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 1 1100
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 1100 4
  let p4 := SingleRuleK3.K3Prog.forgetVertex p3 1100
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 5 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 0 2 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 7 4
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 2 3 13
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 2 13 6
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 2
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 4 7 8
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 5 9
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 4 9 8
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 4
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 5 9 10
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 5 6 11
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 5 11 10
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 5
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 6 11 12
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 6 12 13
  let p22 := SingleRuleK3.K3Prog.forgetVertex p21 6
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 3 13 14
  let p24 := SingleRuleK3.K3Prog.glueK3 p23 1 3 15
  let p25 := SingleRuleK3.K3Prog.glueK3 p24 3 15 14
  SingleRuleK3.K3Prog.forgetVertex p25 3
def ports_R_21 : Array Nat := #[0, 1, 7, 8, 9, 10, 11, 12, 13, 14, 15]

def k3prog_R_22 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 2 5 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 2 4 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 5 4 8
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 3 7
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 7 8
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 5 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 5 1100
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 1100 0
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 1100
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 2 0 1
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 0 2 9
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 2 9 3
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 3 7 10
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 3 10 9
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 3
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 7 8 11
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 7 11 10
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 7
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 1 2 17
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 2 17 6
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 2
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 8 11 12
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 5 8 13
  let p24 := SingleRuleK3.K3Prog.glueK3 p23 8 13 12
  let p25 := SingleRuleK3.K3Prog.forgetVertex p24 8
  let p26 := SingleRuleK3.K3Prog.glueK3 p25 5 13 14
  let p27 := SingleRuleK3.K3Prog.glueK3 p26 5 6 15
  let p28 := SingleRuleK3.K3Prog.glueK3 p27 5 15 14
  let p29 := SingleRuleK3.K3Prog.forgetVertex p28 5
  let p30 := SingleRuleK3.K3Prog.glueK3 p29 6 15 16
  let p31 := SingleRuleK3.K3Prog.glueK3 p30 6 16 17
  SingleRuleK3.K3Prog.forgetVertex p31 6
def ports_R_22 : Array Nat := #[0, 1, 9, 10, 11, 12, 13, 14, 15, 16, 17]

def k3prog_R_23 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 2 4 5
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 2 5 6
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 4 5 7
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 5 6 8
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 5 8 7
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 3
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 4 1100
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 1100 0
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 1100
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 2 0 1
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 0 2 9
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 2 9 3
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 1 2 17
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 2 17 6
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 2
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 3 9 10
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 3 4 11
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 3 11 10
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 3
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 4 11 12
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 4 7 13
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 4 13 12
  let p23 := SingleRuleK3.K3Prog.forgetVertex p22 4
  let p24 := SingleRuleK3.K3Prog.glueK3 p23 7 8 14
  let p25 := SingleRuleK3.K3Prog.glueK3 p24 7 14 13
  let p26 := SingleRuleK3.K3Prog.forgetVertex p25 7
  let p27 := SingleRuleK3.K3Prog.glueK3 p26 6 8 15
  let p28 := SingleRuleK3.K3Prog.glueK3 p27 8 15 14
  let p29 := SingleRuleK3.K3Prog.forgetVertex p28 8
  let p30 := SingleRuleK3.K3Prog.glueK3 p29 6 15 16
  let p31 := SingleRuleK3.K3Prog.glueK3 p30 6 16 17
  SingleRuleK3.K3Prog.forgetVertex p31 6
def ports_R_23 : Array Nat := #[0, 1, 9, 10, 11, 12, 13, 14, 15, 16, 17]

def k3prog_R_24 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 2 3 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 2 4 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 4 5 8
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 3 4 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 8 7
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 4 7 6
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 4
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 3 1100
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 1100 0
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 1100
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 2 0 1
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 0 2 9
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 2 9 3
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 3 6 10
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 3 10 9
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 3
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 6 7 11
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 6 11 10
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 6
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 1 2 17
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 2 17 5
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 2
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 7 11 12
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 7 8 13
  let p24 := SingleRuleK3.K3Prog.glueK3 p23 7 13 12
  let p25 := SingleRuleK3.K3Prog.forgetVertex p24 7
  let p26 := SingleRuleK3.K3Prog.glueK3 p25 8 13 14
  let p27 := SingleRuleK3.K3Prog.glueK3 p26 5 8 15
  let p28 := SingleRuleK3.K3Prog.glueK3 p27 8 15 14
  let p29 := SingleRuleK3.K3Prog.forgetVertex p28 8
  let p30 := SingleRuleK3.K3Prog.glueK3 p29 5 15 16
  let p31 := SingleRuleK3.K3Prog.glueK3 p30 5 16 17
  SingleRuleK3.K3Prog.forgetVertex p31 5
def ports_R_24 : Array Nat := #[0, 1, 9, 10, 11, 12, 13, 14, 15, 16, 17]

def k3prog_R_25 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 3 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 4
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 2
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 5 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 4 5 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 5 6 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 5 8 7
  let p10 := SingleRuleK3.K3Prog.forgetVertex p9 5
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 0 4 9
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 4 9 7
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 4
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 7 9 10
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 7 8 11
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 7 11 10
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 7
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 8 11 12
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 6 8 13
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 8 13 12
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 8
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 6 13 14
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 3 6 15
  let p24 := SingleRuleK3.K3Prog.glueK3 p23 6 15 14
  let p25 := SingleRuleK3.K3Prog.forgetVertex p24 6
  let p26 := SingleRuleK3.K3Prog.glueK3 p25 3 15 16
  let p27 := SingleRuleK3.K3Prog.glueK3 p26 1 3 17
  let p28 := SingleRuleK3.K3Prog.glueK3 p27 3 17 16
  SingleRuleK3.K3Prog.forgetVertex p28 3
def ports_R_25 : Array Nat := #[0, 1, 9, 10, 11, 12, 13, 14, 15, 16, 17]

def k3prog_R_26 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 2 5 6
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 2 6 7
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 5 6 8
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 6 7 9
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 6 9 8
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 6
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 5 4
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 4 3
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 5 1100
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 2 1100 0
  let p10 := SingleRuleK3.K3Prog.forgetVertex p9 1100
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 2 0 1
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 0 2 10
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 2 10 3
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 4 5 13
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 13 8
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 5
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 3 4 12
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 4 12 13
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 4
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 3 10 11
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 3 11 12
  let p22 := SingleRuleK3.K3Prog.forgetVertex p21 3
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 8 9 14
  let p24 := SingleRuleK3.K3Prog.glueK3 p23 8 14 13
  let p25 := SingleRuleK3.K3Prog.forgetVertex p24 8
  let p26 := SingleRuleK3.K3Prog.glueK3 p25 1 2 18
  let p27 := SingleRuleK3.K3Prog.glueK3 p26 2 18 7
  let p28 := SingleRuleK3.K3Prog.forgetVertex p27 2
  let p29 := SingleRuleK3.K3Prog.glueK3 p28 9 14 15
  let p30 := SingleRuleK3.K3Prog.glueK3 p29 7 9 16
  let p31 := SingleRuleK3.K3Prog.glueK3 p30 9 16 15
  let p32 := SingleRuleK3.K3Prog.forgetVertex p31 9
  let p33 := SingleRuleK3.K3Prog.glueK3 p32 7 16 17
  let p34 := SingleRuleK3.K3Prog.glueK3 p33 7 17 18
  SingleRuleK3.K3Prog.forgetVertex p34 7
def ports_R_26 : Array Nat := #[0, 1, 10, 11, 12, 13, 14, 15, 16, 17, 18]

def k3prog_R_27 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 5 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 6
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 4 5 9
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 5 9 6
  let p7 := SingleRuleK3.K3Prog.forgetVertex p6 5
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 6 7
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 2 3 8
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 2 8 7
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 2
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 0 4 10
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 9 11
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 4 11 10
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 4
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 6 9 12
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 9 12 11
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 9
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 6 7 13
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 6 13 12
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 6
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 7 8 14
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 7 14 13
  let p24 := SingleRuleK3.K3Prog.forgetVertex p23 7
  let p25 := SingleRuleK3.K3Prog.glueK3 p24 8 14 15
  let p26 := SingleRuleK3.K3Prog.glueK3 p25 3 8 16
  let p27 := SingleRuleK3.K3Prog.glueK3 p26 8 16 15
  let p28 := SingleRuleK3.K3Prog.forgetVertex p27 8
  let p29 := SingleRuleK3.K3Prog.glueK3 p28 3 16 17
  let p30 := SingleRuleK3.K3Prog.glueK3 p29 1 3 18
  let p31 := SingleRuleK3.K3Prog.glueK3 p30 3 18 17
  SingleRuleK3.K3Prog.forgetVertex p31 3
def ports_R_27 : Array Nat := #[0, 1, 10, 11, 12, 13, 14, 15, 16, 17, 18]

def k3prog_R_28 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 2 3 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 3 4 6
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 4 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 5 9
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 4 9 8
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 4 6 7
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 4 7 8
  let p7 := SingleRuleK3.K3Prog.forgetVertex p6 4
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 3 1100
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 2 1100 0
  let p10 := SingleRuleK3.K3Prog.forgetVertex p9 1100
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 2 0 1
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 0 2 10
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 2 10 3
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 1 2 19
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 2 19 5
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 2
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 3 10 11
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 3 6 12
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 3 12 11
  let p20 := SingleRuleK3.K3Prog.forgetVertex p19 3
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 6 7 13
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 6 13 12
  let p23 := SingleRuleK3.K3Prog.forgetVertex p22 6
  let p24 := SingleRuleK3.K3Prog.glueK3 p23 7 8 14
  let p25 := SingleRuleK3.K3Prog.glueK3 p24 7 14 13
  let p26 := SingleRuleK3.K3Prog.forgetVertex p25 7
  let p27 := SingleRuleK3.K3Prog.glueK3 p26 8 9 15
  let p28 := SingleRuleK3.K3Prog.glueK3 p27 8 15 14
  let p29 := SingleRuleK3.K3Prog.forgetVertex p28 8
  let p30 := SingleRuleK3.K3Prog.glueK3 p29 9 15 16
  let p31 := SingleRuleK3.K3Prog.glueK3 p30 5 9 17
  let p32 := SingleRuleK3.K3Prog.glueK3 p31 9 17 16
  let p33 := SingleRuleK3.K3Prog.forgetVertex p32 9
  let p34 := SingleRuleK3.K3Prog.glueK3 p33 5 17 18
  let p35 := SingleRuleK3.K3Prog.glueK3 p34 5 18 19
  SingleRuleK3.K3Prog.forgetVertex p35 5
def ports_R_28 : Array Nat := #[0, 1, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]

def k3prog_M_39 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 7
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 4 7 2
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 4 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 3 4 5
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 1 4 14
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 4 14 5
  let p7 := SingleRuleK3.K3Prog.forgetVertex p6 4
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 5 6
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 2 7 8
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 2 8 9
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 3 6 10
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 6 10 11
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 5 6 12
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 6 12 11
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 6
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 5 12 13
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 5 13 14
  SingleRuleK3.K3Prog.forgetVertex p17 5
def ports_M_39 : Array Nat := #[0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14]

def k3prog_M_40 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 3 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 3 10
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 3 10 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 3 4 5
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 3 5 6
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 1 3 15
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 15 6
  let p8 := SingleRuleK3.K3Prog.forgetVertex p7 3
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 2 10 9
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 2 9 8
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 10 11
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 4 5 12
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 12 11
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 4
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 6 13
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 5 13 12
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 5
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 6 13 14
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 6 14 15
  let p20 := SingleRuleK3.K3Prog.forgetVertex p19 6
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 0 1 1100
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 0 1100 7
  SingleRuleK3.K3Prog.forgetVertex p22 1100
def ports_M_40 : Array Nat := #[0, 1, 0, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15]

def k3prog_M_41 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 3 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 3 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 3 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 3 5 4
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 3
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 5 8
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 4 5 9
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 5 9 8
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 5
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 1 4 10
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 10 9
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 4
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 2 8 7
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 0 1 1100
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 0 1100 6
  SingleRuleK3.K3Prog.forgetVertex p15 1100
def ports_M_41 : Array Nat := #[0, 1, 0, 2, 6, 7, 8, 9, 10]

def k3prog_R_29 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 9
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 9 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 5
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 5 6
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 3 15
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 15 6
  let p8 := SingleRuleK3.K3Prog.forgetVertex p7 2
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 5 7
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 5 6 8
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 5 8 7
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 5
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 9 10
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 4 7 11
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 4 11 10
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 4
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 7 8 12
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 7 12 11
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 7
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 6 8 13
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 8 13 12
  let p22 := SingleRuleK3.K3Prog.forgetVertex p21 8
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 6 13 14
  let p24 := SingleRuleK3.K3Prog.glueK3 p23 6 14 15
  let p25 := SingleRuleK3.K3Prog.forgetVertex p24 6
  let p26 := SingleRuleK3.K3Prog.glueK3 p25 3 15 16
  let p27 := SingleRuleK3.K3Prog.glueK3 p26 1 3 17
  let p28 := SingleRuleK3.K3Prog.glueK3 p27 3 17 16
  SingleRuleK3.K3Prog.forgetVertex p28 3
def ports_R_29 : Array Nat := #[0, 1, 9, 10, 11, 12, 13, 14, 15, 16, 17]

def k3prog_R_30 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 9
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 9 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 5
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 5 6
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 3 15
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 15 6
  let p8 := SingleRuleK3.K3Prog.forgetVertex p7 2
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 5 7
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 5 6 8
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 5 8 7
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 5
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 7 10
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 4 10 9
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 4
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 7 8 11
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 7 11 10
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 7
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 8 11 12
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 6 8 13
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 8 13 12
  let p22 := SingleRuleK3.K3Prog.forgetVertex p21 8
  let p23 := SingleRuleK3.K3Prog.glueK3 p22 6 13 14
  let p24 := SingleRuleK3.K3Prog.glueK3 p23 6 14 15
  let p25 := SingleRuleK3.K3Prog.forgetVertex p24 6
  let p26 := SingleRuleK3.K3Prog.glueK3 p25 3 15 16
  let p27 := SingleRuleK3.K3Prog.glueK3 p26 1 3 17
  let p28 := SingleRuleK3.K3Prog.glueK3 p27 3 17 16
  SingleRuleK3.K3Prog.forgetVertex p28 3
def ports_R_30 : Array Nat := #[0, 1, 9, 10, 11, 12, 13, 14, 15, 16, 17]

def capsL_progs : Array (Array Nat × K3Prog) := #[(ports_L_00, k3prog_L_00), (ports_L_01, k3prog_L_01), (ports_L_02, k3prog_L_02), (ports_L_03, k3prog_L_03), (ports_L_04, k3prog_L_04), (ports_L_05, k3prog_L_05)]

def bimods79_progs : Array (Array Nat × K3Prog) := #[(ports_M_00, k3prog_M_00), (ports_M_01, k3prog_M_01), (ports_M_02, k3prog_M_02), (ports_M_03, k3prog_M_03), (ports_M_04, k3prog_M_04), (ports_M_05, k3prog_M_05), (ports_M_06, k3prog_M_06), (ports_M_07, k3prog_M_07), (ports_M_08, k3prog_M_08), (ports_M_09, k3prog_M_09), (ports_M_10, k3prog_M_10), (ports_M_11, k3prog_M_11), (ports_M_12, k3prog_M_12), (ports_M_13, k3prog_M_13), (ports_M_14, k3prog_M_14), (ports_M_15, k3prog_M_15), (ports_M_16, k3prog_M_16), (ports_M_17, k3prog_M_17), (ports_M_18, k3prog_M_18), (ports_M_19, k3prog_M_19), (ports_M_20, k3prog_M_20), (ports_M_21, k3prog_M_21), (ports_M_22, k3prog_M_22), (ports_M_23, k3prog_M_23), (ports_M_24, k3prog_M_24), (ports_M_25, k3prog_M_25), (ports_M_26, k3prog_M_26), (ports_M_27, k3prog_M_27), (ports_M_28, k3prog_M_28), (ports_M_29, k3prog_M_29), (ports_M_30, k3prog_M_30), (ports_M_31, k3prog_M_31), (ports_M_32, k3prog_M_32), (ports_M_33, k3prog_M_33), (ports_M_34, k3prog_M_34), (ports_M_35, k3prog_M_35), (ports_M_36, k3prog_M_36), (ports_M_37, k3prog_M_37), (ports_M_38, k3prog_M_38), (ports_M_39, k3prog_M_39), (ports_M_40, k3prog_M_40), (ports_M_41, k3prog_M_41)]

def capsR_progs : Array (Array Nat × K3Prog) := #[(ports_R_00, k3prog_R_00), (ports_R_01, k3prog_R_01), (ports_R_02, k3prog_R_02), (ports_R_03, k3prog_R_03), (ports_R_04, k3prog_R_04), (ports_R_05, k3prog_R_05), (ports_R_06, k3prog_R_06), (ports_R_07, k3prog_R_07), (ports_R_08, k3prog_R_08), (ports_R_09, k3prog_R_09), (ports_R_10, k3prog_R_10), (ports_R_11, k3prog_R_11), (ports_R_12, k3prog_R_12), (ports_R_13, k3prog_R_13), (ports_R_14, k3prog_R_14), (ports_R_15, k3prog_R_15), (ports_R_16, k3prog_R_16), (ports_R_17, k3prog_R_17), (ports_R_18, k3prog_R_18), (ports_R_19, k3prog_R_19), (ports_R_20, k3prog_R_20), (ports_R_21, k3prog_R_21), (ports_R_22, k3prog_R_22), (ports_R_23, k3prog_R_23), (ports_R_24, k3prog_R_24), (ports_R_25, k3prog_R_25), (ports_R_26, k3prog_R_26), (ports_R_27, k3prog_R_27), (ports_R_28, k3prog_R_28), (ports_R_29, k3prog_R_29), (ports_R_30, k3prog_R_30)]

def insertOrMask (k bit : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(k, bit)]
  | (k', m') :: rest =>
      if k < k' then (k, bit) :: (k', m') :: rest
      else if k == k' then (k', m' ||| bit) :: rest
      else (k', m') :: insertOrMask k bit rest

def decodeRow16 (m256 : Nat) : Array Nat :=
  (Array.range 16).map fun p1 => (m256 >>> (16 * p1)) % 65536

def capProgItems (nRing : Nat) (pts : List Nat) (p : K3Prog) : List (Nat × Nat) :=
  let uV := pts.getD 0 0
  let vV := pts.getD 1 0
  (evalK3ProgCanonFast p).flatMap fun st =>
    let cu0 := (lookupCol st uV).getD 0
    let cv0 := (lookupCol st vV).getD 0
    allPerms4.filterMap fun σ =>
      let arcCode := code (fun s => (applyPermTuple σ ((lookupCol st (pts.getD (2 + s) 0)).getD 0)).val) nRing
      if isCanonArc nRing arcCode && isProperOpenArc nRing arcCode then
        let cu := (applyPermTuple σ cu0).val
        let cv := (applyPermTuple σ cv0).val
        some (arcCode, 4 * cu + cv)
      else
        none

def synthCapCanonTablePure (nRing : Nat) (pts : List Nat) (p : K3Prog) : Array (Nat × Nat) :=
  ((capProgItems nRing pts p).foldl (fun tbl (k, b) => insertOrMask k (1 <<< b) tbl) []).toArray

def bimodProgItems (nTop nBot : Nat) (pts : List Nat) (p : K3Prog) : List (Nat × Nat) :=
  let u1V := pts.getD 0 0
  let v1V := pts.getD 1 0
  let u2V := pts.getD 2 0
  let v2V := pts.getD 3 0
  let nTot := nTop + nBot
  (evalK3ProgCanonFast p).flatMap fun st =>
    let cu1_0 := (lookupCol st u1V).getD 0
    let cv1_0 := (lookupCol st v1V).getD 0
    let cu2_0 := (lookupCol st u2V).getD 0
    let cv2_0 := (lookupCol st v2V).getD 0
    allPerms4.filterMap fun σ =>
      let arcCode := code (fun s => (applyPermTuple σ ((lookupCol st (pts.getD (4 + s) 0)).getD 0)).val) nTot
      if isCanonArc nTot arcCode && isProperBimodPair nTop nBot arcCode then
        let p1 := 4 * (applyPermTuple σ cu1_0).val + (applyPermTuple σ cv1_0).val
        let p2 := 4 * (applyPermTuple σ cu2_0).val + (applyPermTuple σ cv2_0).val
        some (arcCode, 16 * p1 + p2)
      else
        none

def synthBimodCanonTablePure (nTop nBot : Nat) (pts : List Nat) (p : K3Prog) : Array (Nat × Array Nat) :=
  (((bimodProgItems nTop nBot pts p).foldl (fun tbl (k, b) => insertOrMask k (1 <<< b) tbl) []).map
    fun (k, m256) => (k, decodeRow16 m256)).toArray

def checkCapsLSynth : Bool :=
  decide (capsL_progs.size = 6) && decide (dict79Exec.capsL.size = 6) &&
  (List.range 6).all fun i =>
    let (pts, p) := capsL_progs[i]!
    let C := dict79Exec.capsL[i]!
    startsFromSeedK3 p && (synthCapCanonTablePure C.nRing pts.toList p == C.canonTable)

def checkBimods42Synth : Bool :=
  decide (bimods79_progs.size = 42) && decide (dict79Exec.bimods.size = 42) &&
  (List.range 42).all fun i =>
    let (pts, p) := bimods79_progs[i]!
    let M := dict79Exec.bimods[i]!
    startsFromSeedK3 p && (synthBimodCanonTablePure M.nTop M.nBot pts.toList p == M.canonTable)

def checkCapsRSynth : Bool :=
  decide (capsR_progs.size = 31) && decide (dict79Exec.capsR.size = 31) &&
  (List.range 31).all fun i =>
    let (pts, p) := capsR_progs[i]!
    let C := dict79Exec.capsR[i]!
    startsFromSeedK3 p && (synthCapCanonTablePure C.nRing pts.toList p == C.canonTable)

def checkAll79FromSeedK3 : Bool :=
  checkCapsLSynth && checkBimods42Synth && checkCapsRSynth

/-! ## 4. Bidirectional Syntax-Directed `K3Prog` Atom Equivalence & Pure `seedK3` `PrimeDict` (`79` Atoms) -/

deriving instance DecidableEq for FastTangleExec.CapAtomSpec, FastTangleExec.BimodAtomSpec, FastTangleExec.PrimeDict

def isTriEdge (u v w x y : Nat) : Bool :=
  ((u == x && v == y) || (v == x && u == y)) ||
  ((v == x && w == y) || (w == x && v == y)) ||
  ((u == x && w == y) || (w == x && u == y))

/-- Syntactic check that `(x, y)` is forced distinct on unforgotten vertices of `p`. -/
def progHasEdge : K3Prog → Nat → Nat → Bool
  | .seedK3 u v w, x, y => isTriEdge u v w x y
  | .glueK3 q a b w, x, y => progHasEdge q x y || isTriEdge a b w x y
  | .forgetVertex q h, x, y => (x != h) && (y != h) && progHasEdge q x y

private theorem neq_of_properTri_isTriEdge {u v w x y : Nat} {col : Nat → Color4}
    (htri : properTri (col u) (col v) (col w) = true)
    (he : isTriEdge u v w x y = true) : col x ≠ col y := by
  simp only [properTri, Bool.and_eq_true, bne_iff_ne] at htri
  rcases htri with ⟨⟨huv, hvw⟩, huw⟩
  simp only [isTriEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
  rcases he with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact huv
  · exact huv.symm
  · exact hvw
  · exact hvw.symm
  · exact huw
  · exact huw.symm

theorem validProgColoring_neq_of_progHasEdge :
    ∀ (p : K3Prog) (col : Nat → Color4) (x y : Nat),
      ValidProgColoring p col → progHasEdge p x y = true → col x ≠ col y
  | .seedK3 u v w, col, x, y, hVal, hE =>
      neq_of_properTri_isTriEdge hVal hE
  | .glueK3 q a b w, col, x, y, ⟨hValQ, hTri⟩, hE => by
      simp only [progHasEdge, Bool.or_eq_true] at hE
      rcases hE with hQ | hT
      · exact validProgColoring_neq_of_progHasEdge q col x y hValQ hQ
      · exact neq_of_properTri_isTriEdge hTri hT
  | .forgetVertex q h, col, x, y, ⟨ch, hValQ⟩, hE => by
      simp only [progHasEdge, Bool.and_eq_true, bne_iff_ne] at hE
      rcases hE with ⟨⟨hxh, hyh⟩, hQ⟩
      have hNe := validProgColoring_neq_of_progHasEdge q (updateCol col h ch) x y hValQ hQ
      rwa [updateCol_ne col ch hxh, updateCol_ne col ch hyh] at hNe

/-- Live (unforgotten) frontier variables of a `K3Prog`. -/
def liveVars : K3Prog → List Nat
  | .seedK3 u v w => [u, v, w]
  | .glueK3 q a b w => a :: b :: w :: liveVars q
  | .forgetVertex q h => (liveVars q).filter (· != h)

/-- Syntax-directed compiler extracting `(forgottenInteriorVerts, exactUndirectedEdges)` from a
well-formed `K3Prog` (recognizing `seedK3`, `glueK3`, `< 1000` interior `forgetVertex`, and
3-step `≥ 1000` `spokeGadget` blocks, while forbidding reuse of forgotten vertices). -/
def traceProg : K3Prog → Option (List Nat × List (Nat × Nat))
  | .seedK3 u v w =>
      if Nat.blt u 1000 && Nat.blt v 1000 && Nat.blt w 1000 &&
         (u != v) && (v != w) && (u != w) then
        some ([], [(u, v), (v, w), (u, w)])
      else
        none
  | .glueK3 q a b w =>
      if Nat.blt a 1000 && Nat.blt b 1000 && Nat.blt w 1000 &&
         (a != b) && (b != w) && (a != w) then
        match traceProg q with
        | none => none
        | some (forg, edges) =>
            if !(forg.contains a) && !(forg.contains b) && !(forg.contains w) then
              some (forg, (a, b) :: (b, w) :: (a, w) :: edges)
            else
              none
      else
        none
  | .forgetVertex pInner h =>
      if Nat.ble 1000 h then
        match pInner with
        | .glueK3 (.glueK3 q a b z1) x z2 w =>
            if (z1 == h) && (z2 == h) &&
               Nat.blt a 1000 && Nat.blt b 1000 && Nat.blt x 1000 && Nat.blt w 1000 &&
               (a != b) && (x != w) && ((x == a) || (x == b)) then
              match traceProg q with
              | none => none
              | some (forg, edges) =>
                  if !(forg.contains a) && !(forg.contains b) && !(forg.contains w) then
                    some (forg, (a, b) :: (x, w) :: edges)
                  else
                    none
            else
              none
        | _ => none
      else
        match traceProg pInner with
        | none => none
        | some (forg, edges) =>
            if !(forg.contains h) then
              some (h :: forg, edges)
            else
              none

def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupNat xs

def hasUndirEdge (edges : List (Nat × Nat)) (u v : Nat) : Bool :=
  edges.any fun (x, y) => (x == u && y == v) || (x == v && y == u)

def capAllowsEdge (mLocal nRing : Nat) (ringAdjL intAdjL : List (List Nat))
    (pts : List Nat) (x y : Nat) : Bool :=
  (Nat.blt x mLocal && Nat.blt y mLocal &&
    ((Nat.blt x y && (intAdjL.getD y []).contains x) ||
     (Nat.blt y x && (intAdjL.getD x []).contains y))) ||
  (Nat.blt x mLocal && (ringAdjL.getD x []).any (fun t => pts.getD (2 + t) 9999 == y)) ||
  (Nat.blt y mLocal && (ringAdjL.getD y []).any (fun t => pts.getD (2 + t) 9999 == x)) ||
  ((List.range (nRing - 1)).any fun s =>
    let u := pts.getD (2 + s) 9999
    let v := pts.getD (2 + s + 1) 9999
    (x == u && y == v) || (x == v && y == u))

def bimodAllowsEdge (mLocal nTop nBot : Nat) (topAdjL botAdjL intAdjL : List (List Nat))
    (pts : List Nat) (x y : Nat) : Bool :=
  (Nat.blt x mLocal && Nat.blt y mLocal &&
    ((Nat.blt x y && (intAdjL.getD y []).contains x) ||
     (Nat.blt y x && (intAdjL.getD x []).contains y))) ||
  (Nat.blt x mLocal && (topAdjL.getD x []).any (fun t => pts.getD (4 + t) 9999 == y)) ||
  (Nat.blt y mLocal && (topAdjL.getD y []).any (fun t => pts.getD (4 + t) 9999 == x)) ||
  (Nat.blt x mLocal && (botAdjL.getD x []).any (fun t => pts.getD (4 + nTop + t) 9999 == y)) ||
  (Nat.blt y mLocal && (botAdjL.getD y []).any (fun t => pts.getD (4 + nTop + t) 9999 == x)) ||
  ((List.range (nTop - 1)).any fun s =>
    let u := pts.getD (4 + s) 9999
    let v := pts.getD (4 + s + 1) 9999
    (x == u && y == v) || (x == v && y == u)) ||
  ((List.range (nBot - 1)).any fun s =>
    let u := pts.getD (4 + nTop + s) 9999
    let v := pts.getD (4 + nTop + s + 1) 9999
    (x == u && y == v) || (x == v && y == u))

def checkCapProgCover (C : CapAtomSpec) (pts : List Nat) (p : K3Prog) : Bool :=
  let ringAdjL := C.ringAdj.toList.map Array.toList
  let intAdjL := C.intAdj.toList.map Array.toList
  startsFromSeedK3 p &&
  Nat.ble C.mLocal ringAdjL.length &&
  Nat.ble C.mLocal intAdjL.length &&
  Nat.blt C.poleU C.mLocal &&
  Nat.blt C.poleV C.mLocal &&
  ((List.range C.mLocal).all fun a =>
    (ringAdjL.getD a []).all (fun t => Nat.blt t C.nRing) &&
    (intAdjL.getD a []).all (fun b => Nat.blt b C.mLocal && (b != a) && (intAdjL.getD b []).contains a)) &&
  (pts.length == 2 + C.nRing) &&
  (pts.getD 0 9999 == C.poleU) &&
  (pts.getD 1 9999 == C.poleV) &&
  (pts.all fun v => (liveVars p).contains v) &&
  nodupNat (pts.drop 2) &&
  ((pts.drop 2).all fun rv => Nat.ble C.mLocal rv && Nat.blt rv 1000) &&
  match traceProg p with
  | none => false
  | some (forg, edges) =>
      (forg.all fun h => Nat.blt h C.mLocal && (h != C.poleU) && (h != C.poleV)) &&
      ((List.range C.mLocal).all fun a =>
        ((ringAdjL.getD a []).all fun t => hasUndirEdge edges a (pts.getD (2 + t) 9999)) &&
        ((intAdjL.getD a []).all fun b => Nat.ble a b || hasUndirEdge edges b a)) &&
      ((List.range (C.nRing - 1)).all fun s =>
        hasUndirEdge edges (pts.getD (2 + s) 9999) (pts.getD (2 + s + 1) 9999)) &&
      (edges.all fun (x, y) => capAllowsEdge C.mLocal C.nRing ringAdjL intAdjL pts x y)

def checkBimodProgCover (M : BimodAtomSpec) (pts : List Nat) (p : K3Prog) : Bool :=
  let topAdjL := M.topAdj.toList.map Array.toList
  let botAdjL := M.botAdj.toList.map Array.toList
  let intAdjL := M.intAdj.toList.map Array.toList
  startsFromSeedK3 p &&
  Nat.ble M.mLocal topAdjL.length &&
  Nat.ble M.mLocal botAdjL.length &&
  Nat.ble M.mLocal intAdjL.length &&
  Nat.blt M.lu1 M.mLocal &&
  Nat.blt M.lv1 M.mLocal &&
  Nat.blt M.lu2 M.mLocal &&
  Nat.blt M.lv2 M.mLocal &&
  ((List.range M.mLocal).all fun a =>
    (topAdjL.getD a []).all (fun t => Nat.blt t M.nTop) &&
    (botAdjL.getD a []).all (fun t => Nat.blt t M.nBot) &&
    (intAdjL.getD a []).all (fun b => Nat.blt b M.mLocal && (b != a) && (intAdjL.getD b []).contains a)) &&
  (pts.length == 4 + M.nTop + M.nBot) &&
  (pts.getD 0 9999 == M.lu1) &&
  (pts.getD 1 9999 == M.lv1) &&
  (pts.getD 2 9999 == M.lu2) &&
  (pts.getD 3 9999 == M.lv2) &&
  (pts.all fun v => (liveVars p).contains v) &&
  nodupNat (pts.drop 4) &&
  ((pts.drop 4).all fun rv => Nat.ble M.mLocal rv && Nat.blt rv 1000) &&
  match traceProg p with
  | none => false
  | some (forg, edges) =>
      (forg.all fun h =>
        Nat.blt h M.mLocal && (h != M.lu1) && (h != M.lv1) && (h != M.lu2) && (h != M.lv2)) &&
      ((List.range M.mLocal).all fun a =>
        ((topAdjL.getD a []).all fun t => hasUndirEdge edges a (pts.getD (4 + t) 9999)) &&
        ((botAdjL.getD a []).all fun t => hasUndirEdge edges a (pts.getD (4 + M.nTop + t) 9999)) &&
        ((intAdjL.getD a []).all fun b => Nat.ble a b || hasUndirEdge edges b a)) &&
      ((List.range (M.nTop - 1)).all fun s =>
        hasUndirEdge edges (pts.getD (4 + s) 9999) (pts.getD (4 + s + 1) 9999)) &&
      ((List.range (M.nBot - 1)).all fun s =>
        hasUndirEdge edges (pts.getD (4 + M.nTop + s) 9999) (pts.getD (4 + M.nTop + s + 1) 9999)) &&
      (edges.all fun (x, y) => bimodAllowsEdge M.mLocal M.nTop M.nBot topAdjL botAdjL intAdjL pts x y)

def checkAll79ProgCover : Bool :=
  let capsLL := dict79Exec.capsL.toList
  let progsLL := capsL_progs.toList.map (fun (pts, p) => (pts.toList, p))
  let bimodsL := dict79Exec.bimods.toList
  let progsML := bimods79_progs.toList.map (fun (pts, p) => (pts.toList, p))
  let capsRL := dict79Exec.capsR.toList
  let progsRL := capsR_progs.toList.map (fun (pts, p) => (pts.toList, p))
  (capsLL.length == 6) && (progsLL.length == 6) &&
  (bimodsL.length == 42) && (progsML.length == 42) &&
  (capsRL.length == 31) && (progsRL.length == 31) &&
  (List.range 6).all (fun i =>
    let (pts, p) := progsLL.getD i ([], .seedK3 0 0 0)
    checkCapProgCover (capsLL.getD i default) pts p) &&
  (List.range 42).all (fun i =>
    let (pts, p) := progsML.getD i ([], .seedK3 0 0 0)
    checkBimodProgCover (bimodsL.getD i default) pts p) &&
  (List.range 31).all (fun i =>
    let (pts, p) := progsRL.getD i ([], .seedK3 0 0 0)
    checkCapProgCover (capsRL.getD i default) pts p)

/-- Prime tangle dictionary whose `79` canonical boundary tables (`6 L + 42 M + 31 R`) are constructed
purely from `SingleRuleK3.K3Prog.seedK3` via `startsFromSeedK3` + `evalK3ProgCanonFast`. -/
def synthDict79FromSeedK3 : PrimeDict :=
  { capsL := (Array.range 6).map fun i =>
      let (pts, p) := capsL_progs[i]!
      let C := dict79Exec.capsL[i]!
      { C with canonTable := if startsFromSeedK3 p then synthCapCanonTablePure C.nRing pts.toList p else #[] }
    bimods := (Array.range 42).map fun i =>
      let (pts, p) := bimods79_progs[i]!
      let M := dict79Exec.bimods[i]!
      { M with canonTable := if startsFromSeedK3 p then synthBimodCanonTablePure M.nTop M.nBot pts.toList p else #[] }
    capsR := (Array.range 31).map fun i =>
      let (pts, p) := capsR_progs[i]!
      let C := dict79Exec.capsR[i]!
      { C with canonTable := if startsFromSeedK3 p then synthCapCanonTablePure C.nRing pts.toList p else #[] } }

end K3SynthExec
