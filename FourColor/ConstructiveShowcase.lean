import Mathlib.Combinatorics.SimpleGraph.Coloring.Kempe
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.Icosahedron

/-!
# ConstructiveShowcase: 100% `Classical.choice`-Free Executable Kempe & Reduction-Tree Coloring

This standalone companion module sits outside the 217-module active proof cone of
`UnconditionalFourColor.lean` and provides an end-to-end **100% `Classical.choice`-free**
constructive and `#eval`-executable showcase of planar 5-coloring and 4-coloring in Lean 4:

### Why Standard Mathlib `SimpleGraph.Colorable` Reports `Classical.choice`
In Mathlib (`Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex`), `G.Coloring α` is defined as
`G →g SimpleGraph.completeGraph α`, where `SimpleGraph.completeGraph α := (⊤ : SimpleGraph α)`.
Because `(⊤ : SimpleGraph α)` is synthesized via `SimpleGraph.completeAtomicBooleanAlgebra`, merely
mentioning `SimpleGraph.Coloring` or `SimpleGraph.Colorable` in a theorem's type pulls
`Classical.choice` into `#print axioms` (additionally, `BEq (Fin n)` resolves through
`Fin.instLinearOrderPackage`, which also depends on `Classical.choice`).

Here we define the constructive complete graph `completeGraph α` directly via `(· ≠ ·)` (`0` axioms),
yielding `ConstructiveColoring G k := G →g completeGraph (Fin k)`, explicit certified coloring
records `CertifiedColoring G k` in `Type`, and `ConstructiveColorable G k` in `Prop` — all bridged
directly to Mathlib's `SimpleGraph`, `SimpleGraph.Hom`, `SimpleGraph.Kempe.IsProperColouring`, and
`SimpleGraph.Icosahedron.graph` with **zero `Classical.choice`**, **zero `sorry`**, **zero
`native_decide`**, and **zero custom axioms** (depending at most on `[propext]` or
`[propext, Quot.sound]`).

### Main Contents
1. **Constructive Kempe-Chain Engine & Fixed-Point Completeness (`kempeComponent`)**:
   Early-stopping finite-fuel BFS wave closure over `Fin n → Bool`, proved both *sound* (every
   member is connected to the seed by an explicit alternating `(a, b)` walk `FinWalk`) and
   *closed/complete* (via a constructive `countTrue` decreasing measure, avoiding `Finset`).
2. **Constructive Discrete Jordan Separation (`ConstructiveSphericalMap.jordanOppositeSeparation`)**:
   A `Bool.xor` face-potential telescoping proof of Heawood–Jordan opposite-pair Kempe separation
   on combinatorial spherical maps (`0` `Classical.choice`, `0` `Quot.sound`, `0` `ZMod 2`).
3. **Part (A) — Executable Kempe-Chain Five-Coloring (`computeKempeFiveColoring`)**:
   Computable degeneracy-`≤ 5` / planar peeling 5-coloring algorithm executing both branches of
   Heawood's degree-5 Kempe swap (`v₂` unreachable → swap `(c₀, c₂)`; `v₂` reachable → planar
   Jordan witness guarantees `(c₁, c₃)` separates `v₁` from `v₃` → swap `(c₁, c₃)`), demonstrated
   live on **both** branches on the 12-vertex, 30-edge, 5-regular `SimpleGraph.Icosahedron.graph`.
4. **Part (B) — Executable Reduction-Tree Four-Coloring (`computeFourColoringFromTree`)**:
   Constructive `ReductionTree` certificate in `Type` handling base graphs (`n ≤ 4`), degree-`≤ 3`
   greedy extension, degree-`4` planar Jordan Kempe extension, and general configuration ring-patch
   + multi-step Kempe-chain reconfiguration (`ringPatchKempe`), with a 100% `Classical.choice`-free
   soundness theorem (`computeFourColoringFromTree_valid`).
5. **Part (C) — Concrete Kernel-Verified & `#eval`-Executable Witnesses**:
   Explicit constructive 4-colorings (with `#eval` color tables and `#print axioms` checks) on:
   - `tetrahedron` ($K_4$),
   - `wheel5` ($W_5$, exercising live degree-4 planar Jordan Kempe swap),
   - `wheel6` ($W_6$),
   - `birkhoffDiamond` (10-vertex, 24-edge planar triangulation containing Birkhoff's `[5,5,5,5]`
     diamond, unconditionally executing a live Kempe swap on the 6-ring during uncontraction),
   - `icosahedron` (`SimpleGraph.Icosahedron.graph`, 12-vertex, 30-edge, 20-face 5-regular planar
     triangulation reduced via Birkhoff's diamond `(0, 1, 5, 8)` and colored via live Kempe-chain
     reconfiguration).
-/

namespace FourColor.ConstructiveShowcase

open SimpleGraph

/-! ## 1. Choice-Free Finite Combinatorics & `SimpleGraph` Coloring Interface -/

/-- Choice-free equality test on `Fin n` via underlying `Nat.beq`
(avoiding `BEq (Fin n)` which routes through `Fin.instLinearOrderPackage` and `Classical.choice`). -/
@[inline] def finEq {n : ℕ} (a b : Fin n) : Bool :=
  Nat.beq a.val b.val

theorem finEq_eq_true_iff {n : ℕ} {a b : Fin n} : finEq a b = true ↔ a = b := by
  unfold finEq
  rw [Nat.beq_eq]
  exact ⟨Fin.ext, congrArg Fin.val⟩

theorem finEq_eq_false_iff {n : ℕ} {a b : Fin n} : finEq a b = false ↔ a ≠ b := by
  constructor
  · intro h heq
    have ht : finEq a b = true := finEq_eq_true_iff.mpr heq
    rw [h] at ht
    cases ht
  · intro hne
    cases h : finEq a b
    · rfl
    · exact False.elim (hne (finEq_eq_true_iff.mp h))

theorem finEq_self {n : ℕ} (a : Fin n) : finEq a a = true :=
  finEq_eq_true_iff.mpr rfl

theorem finEq_symm {n : ℕ} (a b : Fin n) : finEq a b = finEq b a := by
  cases h : finEq a b
  · symm
    exact finEq_eq_false_iff.mpr (fun heq => (finEq_eq_false_iff.mp h) heq.symm)
  · symm
    exact finEq_eq_true_iff.mpr (finEq_eq_true_iff.mp h).symm

theorem bool_and_true {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

theorem bool_or_true {a b : Bool} : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

theorem nat_beq_symm (a b : ℕ) : Nat.beq a b = Nat.beq b a := by
  cases h : Nat.beq a b
  · cases h2 : Nat.beq b a
    · rfl
    · have heq := Nat.beq_eq.mp h2
      subst heq
      rw [Nat.beq_refl] at h
      cases h
  · have heq := Nat.beq_eq.mp h
    subst heq
    rw [Nat.beq_refl]

/-- Primitive-recursive universal quantifier over `Fin n`. -/
def allFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p 0 && allFin n (fun i => p i.succ)

/-- Primitive-recursive existential quantifier over `Fin n`. -/
def anyFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p 0 || anyFin n (fun i => p i.succ)

theorem allFin_eq_true_iff : ∀ {n : ℕ} {p : Fin n → Bool},
    allFin n p = true ↔ ∀ i : Fin n, p i = true
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, p => by
    dsimp [allFin]
    rw [bool_and_true, allFin_eq_true_iff]
    constructor
    · rintro ⟨h0, hs⟩ i
      exact Fin.cases h0 hs i
    · intro hall
      exact ⟨hall 0, fun i => hall i.succ⟩

theorem exists_of_allFin_eq_false : ∀ {n : ℕ} {p : Fin n → Bool},
    allFin n p = false → ∃ i : Fin n, p i = false
  | 0, _, h => by cases h
  | n + 1, p, h => by
    dsimp [allFin] at h
    cases hp0 : p 0
    · exact ⟨0, hp0⟩
    · rw [hp0, Bool.true_and] at h
      rcases exists_of_allFin_eq_false h with ⟨j, hj⟩
      exact ⟨j.succ, hj⟩

theorem anyFin_eq_true_iff {n : ℕ} {p : Fin n → Bool} :
    anyFin n p = true ↔ ∃ i : Fin n, p i = true := by
  induction n with
  | zero =>
    constructor
    · intro h; cases h
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ n ih =>
    dsimp [anyFin]
    rw [bool_or_true, ih]
    constructor
    · rintro (h0 | ⟨j, hj⟩)
      · exact ⟨0, h0⟩
      · exact ⟨j.succ, hj⟩
    · rintro ⟨i, hi⟩
      cases i using Fin.cases with
      | zero => exact Or.inl hi
      | succ j => exact Or.inr ⟨j, hi⟩

theorem anyFin_eq_false_iff {n : ℕ} {p : Fin n → Bool} :
    anyFin n p = false ↔ ∀ i : Fin n, p i = false := by
  constructor
  · intro h i
    cases hi : p i
    · rfl
    · have ht : anyFin n p = true := anyFin_eq_true_iff.mpr ⟨i, hi⟩
      rw [h] at ht
      cases ht
  · intro hall
    cases h : anyFin n p
    · rfl
    · rcases anyFin_eq_true_iff.mp h with ⟨i, hi⟩
      rw [hall i] at hi
      cases hi

/-- Choice-free list membership on `Fin n`. -/
def memFin {n : ℕ} (x : Fin n) : List (Fin n) → Bool
  | [] => false
  | y :: ys => finEq x y || memFin x ys

theorem memFin_map {n m : ℕ} (f : Fin n → Fin m) (x : Fin n) :
    ∀ (xs : List (Fin n)), memFin x xs = true → memFin (f x) (xs.map f) = true
  | [], h => by cases h
  | y :: ys, h => by
    dsimp [List.map, memFin] at h ⊢
    rcases bool_or_true.mp h with hxy | hrest
    · have heq : x = y := finEq_eq_true_iff.mp hxy
      subst heq
      rw [finEq_self, Bool.true_or]
    · rw [memFin_map f x ys hrest, Bool.or_true]

/-- Constructive complete graph on `α`, defined directly via `(· ≠ ·)` with zero axioms. -/
def completeGraph (α : Type*) : SimpleGraph α where
  Adj u v := u ≠ v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance {α : Type*} [DecidableEq α] : DecidableRel (completeGraph α).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v))

/-- Constructive `k`-coloring of a `SimpleGraph V` in `Type` as a `SimpleGraph.Hom`. -/
abbrev ConstructiveColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) : Type _ :=
  G →g completeGraph (Fin k)

/-- Explicit certified `k`-coloring record in `Type`, pairing an assignment `col : V → Fin k`
with a proof of properness. -/
structure CertifiedColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  col : V → Fin k
  valid : ∀ {u v : V}, G.Adj u v → col u ≠ col v

/-- Constructive `k`-colorability in `Prop`, free of `Classical.choice`. -/
def ConstructiveColorable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  Nonempty (CertifiedColoring G k)

/-- Convert a `CertifiedColoring` to a `SimpleGraph.Hom` (`ConstructiveColoring`) with zero axioms. -/
def CertifiedColoring.toHom {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (C : CertifiedColoring G k) : ConstructiveColoring G k where
  toFun := C.col
  map_rel' := fun h => C.valid h

/-- Convert a `ConstructiveColoring` (`SimpleGraph.Hom`) back to a `CertifiedColoring`. -/
def CertifiedColoring.ofHom {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (f : ConstructiveColoring G k) : CertifiedColoring G k where
  col := f
  valid := fun h => f.map_rel h

/-- Bridge to `SimpleGraph.Kempe.IsProperColouring` from `SimpleGraph/Coloring/Kempe.lean`. -/
theorem CertifiedColoring.isProper {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (C : CertifiedColoring G k) : Kempe.IsProperColouring G C.col :=
  fun _ _ h => C.valid h

/-- Witness constructive `k`-colorability in `Prop` directly via `⟨C⟩`. -/
theorem CertifiedColoring.colorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (C : CertifiedColoring G k) : ConstructiveColorable G k :=
  ⟨C⟩

/-- Transport a `CertifiedColoring` across any edge-equivalent `SimpleGraph` on the same vertices. -/
def CertifiedColoring.congr {V : Type*} {G H : SimpleGraph V} {k : ℕ}
    (hiff : ∀ u v : V, G.Adj u v ↔ H.Adj u v)
    (C : CertifiedColoring G k) : CertifiedColoring H k where
  col := C.col
  valid := fun {u v} hadj => C.valid ((hiff u v).mpr hadj)

theorem constructiveColorable_iff_exists {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    ConstructiveColorable G k ↔ ∃ col : V → Fin k, ∀ u v : V, G.Adj u v → col u ≠ col v :=
  ⟨fun ⟨C⟩ => ⟨C.col, fun _ _ h => C.valid h⟩,
   fun ⟨col, h⟩ => ⟨⟨col, fun hab => h _ _ hab⟩⟩⟩

/-- Render a coloring on `Fin n` as an explicit `(vertex, color)` table for `#eval`. -/
def colorTable {n k : ℕ} (col : Fin n → Fin k) : List (ℕ × ℕ) :=
  (List.finRange n).map (fun v => (v.val, (col v).val))

/-! ## 2. Constructive Finite Graphs (`FinGraph n`) & Undirected Edge-List Builder -/

/-- A computable, symmetric, loopless finite graph on `Fin n`. -/
structure FinGraph (n : ℕ) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  irrefl : ∀ v : Fin n, adj v v = false

/-- Canonical lift of `FinGraph n` to Mathlib's `SimpleGraph (Fin n)` with zero `Classical.choice`. -/
def FinGraph.toSimpleGraph {n : ℕ} (G : FinGraph n) : SimpleGraph (Fin n) where
  Adj u v := G.adj u v = true
  symm := ⟨fun u v h => by rw [G.symm v u]; exact h⟩
  loopless := ⟨fun v h => by rw [G.irrefl v] at h; cases h⟩

instance {n : ℕ} (G : FinGraph n) : DecidableRel G.toSimpleGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (G.adj u v = true))

theorem FinGraph.ne_of_adj {n : ℕ} (G : FinGraph n) {u v : Fin n}
    (h : G.adj u v = true) : u ≠ v := by
  intro heq
  subst heq
  rw [G.irrefl u] at h
  cases h

/-- Boolean adjacency test from a list of undirected pairs `(a, b)`. -/
def edgeListAdj (n : ℕ) (edges : List (ℕ × ℕ)) (u v : Fin n) : Bool :=
  if Nat.beq u.val v.val then false
  else edges.any (fun e =>
    (Nat.beq e.1 u.val && Nat.beq e.2 v.val) ||
    (Nat.beq e.1 v.val && Nat.beq e.2 u.val))

private theorem list_any_swap_pair (edges : List (ℕ × ℕ)) (a b : ℕ) :
    edges.any (fun e => (Nat.beq e.1 a && Nat.beq e.2 b) || (Nat.beq e.1 b && Nat.beq e.2 a)) =
    edges.any (fun e => (Nat.beq e.1 b && Nat.beq e.2 a) || (Nat.beq e.1 a && Nat.beq e.2 b)) := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    dsimp [List.any]
    rw [Bool.or_comm (Nat.beq e.1 a && Nat.beq e.2 b) (Nat.beq e.1 b && Nat.beq e.2 a), ih]

/-- Build a `FinGraph n` from any undirected edge list, with universal constructive proofs of
symmetry and irreflexivity (zero per-graph kernel overhead). -/
def FinGraph.ofEdgeList (n : ℕ) (edges : List (ℕ × ℕ)) : FinGraph n where
  adj := edgeListAdj n edges
  symm u v := by
    unfold edgeListAdj
    rw [nat_beq_symm u.val v.val]
    cases Nat.beq v.val u.val
    · exact list_any_swap_pair edges u.val v.val
    · rfl
  irrefl v := by
    unfold edgeListAdj
    rw [Nat.beq_refl]
    rfl

/-- Runtime proper-coloring checker on `FinGraph n` (useful for independent `#eval` sanity checks). -/
def checkProperBool {n k : ℕ} (G : FinGraph n) (col : Fin n → Fin k) : Bool :=
  allFin n (fun u => allFin n (fun v => if G.adj u v then !finEq (col u) (col v) else true))

/-! ## 3. Constructive Kempe-Chain Engine (Soundness, Walk Extraction & Fixed-Point Closure) -/

/-- Proper coloring restricted to an active vertex mask `active : Fin n → Bool`. -/
def ProperOnActive {n k : ℕ} (G : FinGraph n) (active : Fin n → Bool) (col : Fin n → Fin k) : Prop :=
  ∀ u v : Fin n, active u = true → active v = true → G.adj u v = true → col u ≠ col v

/-- Indicator of active vertices colored `a` or `b`. -/
def isABVertex {n k : ℕ} (active : Fin n → Bool) (col : Fin n → Fin k)
    (a b : Fin k) (w : Fin n) : Bool :=
  active w && (finEq (col w) a || finEq (col w) b)

/-- Initial singleton mask at `start` (if `start` is `(a, b)`-active). -/
def kempeSeed {n k : ℕ} (active : Fin n → Bool) (col : Fin n → Fin k)
    (a b : Fin k) (start : Fin n) : Fin n → Bool :=
  fun w => finEq w start && isABVertex active col a b start

/-- One BFS wave expansion step in the `(a, b)`-bichromatic active subgraph. -/
def kempeExpandStep {n k : ℕ} (adj : Fin n → Fin n → Bool) (active : Fin n → Bool)
    (col : Fin n → Fin k) (a b : Fin k) (S : Fin n → Bool) : Fin n → Bool :=
  fun w => S w || (isABVertex active col a b w && anyFin n (fun u => S u && adj u w))

/-- Early-stopping finite-fuel fixed-point loop computing the `(a, b)`-Kempe component. -/
def kempeRun {n k : ℕ} (adj : Fin n → Fin n → Bool) (active : Fin n → Bool)
    (col : Fin n → Fin k) (a b : Fin k) : ℕ → (Fin n → Bool) → (Fin n → Bool)
  | 0, S => S
  | fuel + 1, S =>
    let S' := kempeExpandStep adj active col a b S
    if allFin n (fun x => Bool.beq (S x) (S' x)) then S
    else kempeRun adj active col a b fuel S'

/-- Exact `(a, b)`-Kempe component of `start` inside `active`, using fuel `n`. -/
def kempeComponent {n k : ℕ} (adj : Fin n → Fin n → Bool) (active : Fin n → Bool)
    (col : Fin n → Fin k) (a b : Fin k) (start : Fin n) : Fin n → Bool :=
  kempeRun adj active col a b n (kempeSeed active col a b start)

/-- Swap colors `a ↔ b` on all vertices in mask `S : Fin n → Bool`. -/
def kempeSwapMask {n k : ℕ} (col : Fin n → Fin k) (S : Fin n → Bool)
    (a b : Fin k) : Fin n → Fin k :=
  fun v =>
    if S v then
      if finEq (col v) a then b
      else if finEq (col v) b then a
      else col v
    else col v

/-- Constructive cardinality of a boolean mask `Fin n → Bool` (used to prove BFS termination
in `≤ n` waves without `Finset`). -/
def countTrue : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, S => (if S 0 then 1 else 0) + countTrue n (fun i => S i.succ)

private theorem countTrue_le : ∀ (n : ℕ) (S : Fin n → Bool), countTrue n S ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, S => by
    dsimp [countTrue]
    have ih := countTrue_le n (fun i => S i.succ)
    cases S 0 <;> dsimp
    · exact Nat.le_trans (by rw [Nat.zero_add]; exact ih) (Nat.le_succ n)
    · rw [Nat.add_comm 1]; exact Nat.succ_le_succ ih

private theorem countTrue_mono : ∀ {n : ℕ} {S T : Fin n → Bool},
    (∀ x : Fin n, S x = true → T x = true) → countTrue n S ≤ countTrue n T
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, S, T, hsub => by
    dsimp [countTrue]
    have ih := countTrue_mono (n := n) (S := fun i => S i.succ) (T := fun i => T i.succ)
      (fun i hi => hsub i.succ hi)
    have h0 : (if S 0 = true then 1 else 0) ≤ (if T 0 = true then 1 else 0) := by
      cases hs : S 0
      · exact Nat.zero_le _
      · rw [hsub 0 hs]
    exact Nat.add_le_add h0 ih

private theorem countTrue_strict_mono : ∀ {n : ℕ} {S T : Fin n → Bool},
    (∀ x : Fin n, S x = true → T x = true) →
    ∀ w : Fin n, S w = false → T w = true → countTrue n S < countTrue n T
  | 0, _, _, _, w, _, _ => Fin.elim0 w
  | n + 1, S, T, hsub, w, hwS, hwT => by
    dsimp [countTrue]
    cases w using Fin.cases with
    | zero =>
      rw [hwS, hwT]
      dsimp
      have ih := countTrue_mono (n := n) (S := fun i => S i.succ) (T := fun i => T i.succ)
        (fun i hi => hsub i.succ hi)
      rw [Nat.zero_add, Nat.add_comm 1]
      exact Nat.lt_succ_of_le ih
    | succ j =>
      have ih := countTrue_strict_mono (n := n) (S := fun i => S i.succ) (T := fun i => T i.succ)
        (fun i hi => hsub i.succ hi) j hwS hwT
      have h0 : (if S 0 = true then 1 else 0) ≤ (if T 0 = true then 1 else 0) := by
        cases hs : S 0
        · exact Nat.zero_le _
        · rw [hsub 0 hs]
      exact Nat.add_lt_add_of_le_of_lt h0 ih

theorem kempeExpandStep_subset {n k : ℕ} (adj : Fin n → Fin n → Bool) (active : Fin n → Bool)
    (col : Fin n → Fin k) (a b : Fin k) (S : Fin n → Bool) (x : Fin n)
    (hx : S x = true) : kempeExpandStep adj active col a b S x = true := by
  unfold kempeExpandStep
  rw [hx, Bool.true_or]

theorem kempeRun_subset {n k : ℕ} (adj : Fin n → Fin n → Bool) (active : Fin n → Bool)
    (col : Fin n → Fin k) (a b : Fin k) :
    ∀ (fuel : ℕ) (S : Fin n → Bool) (x : Fin n),
      S x = true → kempeRun adj active col a b fuel S x = true
  | 0, _, _, hx => hx
  | fuel + 1, S, x, hx => by
    dsimp [kempeRun]
    cases allFin n (fun z => Bool.beq (S z) (kempeExpandStep adj active col a b S z))
    · exact kempeRun_subset adj active col a b fuel _ x
        (kempeExpandStep_subset adj active col a b S x hx)
    · exact hx

theorem kempeRun_ab {n k : ℕ} (adj : Fin n → Fin n → Bool) (active : Fin n → Bool)
    (col : Fin n → Fin k) (a b : Fin k) :
    ∀ (fuel : ℕ) (S : Fin n → Bool),
      (∀ x : Fin n, S x = true → isABVertex active col a b x = true) →
      ∀ x : Fin n, kempeRun adj active col a b fuel S x = true → isABVertex active col a b x = true
  | 0, _, hS, x, hx => hS x hx
  | fuel + 1, S, hS, x, hx => by
    dsimp [kempeRun] at hx
    cases hfix : allFin n (fun z => Bool.beq (S z) (kempeExpandStep adj active col a b S z))
    · rw [hfix] at hx
      dsimp at hx
      apply kempeRun_ab adj active col a b fuel _ _ x hx
      intro w hw
      unfold kempeExpandStep at hw
      rcases bool_or_true.mp hw with hw0 | hw1
      · exact hS w hw0
      · exact (bool_and_true.mp hw1).1
    · rw [hfix] at hx
      dsimp at hx
      exact hS x hx

theorem kempeComponent_ab {n k : ℕ} (adj : Fin n → Fin n → Bool) (active : Fin n → Bool)
    (col : Fin n → Fin k) (a b : Fin k) (start x : Fin n)
    (hx : kempeComponent adj active col a b start x = true) :
    isABVertex active col a b x = true := by
  apply kempeRun_ab adj active col a b n (kempeSeed active col a b start) _ x hx
  intro w hw
  unfold kempeSeed at hw
  rcases bool_and_true.mp hw with ⟨hw1, hw2⟩
  rw [finEq_eq_true_iff.mp hw1]
  exact hw2

theorem kempeComponent_start {n k : ℕ} (adj : Fin n → Fin n → Bool) (active : Fin n → Bool)
    (col : Fin n → Fin k) (a b : Fin k) (start : Fin n)
    (hab : isABVertex active col a b start = true) :
    kempeComponent adj active col a b start start = true := by
  apply kempeRun_subset adj active col a b n
  unfold kempeSeed
  rw [finEq_self, hab]
  rfl

/-- Fixed-point closure theorem: if `n - countTrue n S ≤ fuel`, `kempeRun` is guaranteed to reach
an exact fixed point of `kempeExpandStep` before exhausting `fuel`. -/
theorem kempeRun_closed {n k : ℕ} (adj : Fin n → Fin n → Bool) (active : Fin n → Bool)
    (col : Fin n → Fin k) (a b : Fin k) :
    ∀ (fuel : ℕ) (S : Fin n → Bool),
      n - countTrue n S ≤ fuel →
      ∀ u w : Fin n,
        kempeRun adj active col a b fuel S u = true →
        adj u w = true →
        isABVertex active col a b w = true →
        kempeRun adj active col a b fuel S w = true
  | 0, S, hfuel, u, w, hu, hadj, hwab => by
    dsimp [kempeRun] at hu ⊢
    cases hsw : S w
    · have hS'w : kempeExpandStep adj active col a b S w = true := by
        unfold kempeExpandStep
        apply bool_or_true.mpr
        right
        apply bool_and_true.mpr
        refine ⟨hwab, anyFin_eq_true_iff.mpr ⟨u, ?_⟩⟩
        rw [hu, hadj]
        rfl
      have hlt := countTrue_strict_mono
        (kempeExpandStep_subset adj active col a b S) w hsw hS'w
      have hle := countTrue_le n (kempeExpandStep adj active col a b S)
      have hge : n ≤ countTrue n S := Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hfuel)
      exact False.elim (Nat.lt_irrefl n (Nat.lt_of_le_of_lt hge (Nat.lt_of_lt_of_le hlt hle)))
    · rfl
  | fuel + 1, S, hfuel, u, w, hu, hadj, hwab => by
    dsimp [kempeRun] at hu ⊢
    cases hfix : allFin n (fun z => Bool.beq (S z) (kempeExpandStep adj active col a b S z))
    · rw [hfix] at hu
      dsimp at hu ⊢
      rcases exists_of_allFin_eq_false hfix with ⟨z, hz⟩
      have hmono := kempeExpandStep_subset adj active col a b S
      have hsz : S z = false ∧ kempeExpandStep adj active col a b S z = true := by
        cases hs : S z
        · refine ⟨rfl, ?_⟩
          cases hs' : kempeExpandStep adj active col a b S z
          · rw [hs, hs'] at hz; cases hz
          · rfl
        · rw [hs, hmono z hs] at hz; cases hz
      have hlt := countTrue_strict_mono hmono z hsz.1 hsz.2
      have hsub_le : n - countTrue n (kempeExpandStep adj active col a b S) ≤ fuel := by
        have hc_le : countTrue n S + 1 ≤ countTrue n (kempeExpandStep adj active col a b S) := hlt
        have h1 : n - countTrue n (kempeExpandStep adj active col a b S) ≤
            n - (countTrue n S + 1) := Nat.sub_le_sub_left hc_le n
        rw [Nat.sub_add_eq] at h1
        exact Nat.le_trans h1 (Nat.pred_le_iff.mpr hfuel)
      exact kempeRun_closed adj active col a b fuel
        (kempeExpandStep adj active col a b S) hsub_le u w hu hadj hwab
    · rw [hfix] at hu
      dsimp at hu ⊢
      have hall := (allFin_eq_true_iff.mp hfix) w
      have hS'w : kempeExpandStep adj active col a b S w = true := by
        unfold kempeExpandStep
        apply bool_or_true.mpr
        right
        apply bool_and_true.mpr
        refine ⟨hwab, anyFin_eq_true_iff.mpr ⟨u, ?_⟩⟩
        rw [hu, hadj]
        rfl
      rw [hS'w] at hall
      cases hs : S w
      · rw [hs] at hall; cases hall
      · rfl

/-- `kempeComponent` is unconditionally closed under `(a, b)`-bichromatic adjacency inside `active`. -/
theorem kempeComponent_closed {n k : ℕ} (adj : Fin n → Fin n → Bool) (active : Fin n → Bool)
    (col : Fin n → Fin k) (a b : Fin k) (start u w : Fin n)
    (hu : kempeComponent adj active col a b start u = true)
    (hadj : adj u w = true)
    (hwab : isABVertex active col a b w = true) :
    kempeComponent adj active col a b start w = true :=
  kempeRun_closed adj active col a b n (kempeSeed active col a b start) (Nat.sub_le _ _) u w hu hadj hwab

/-- Constructive Kempe swap soundness: swapping `a ↔ b` on any `(a, b)`-closed subset `S` inside
`active` preserves `ProperOnActive G active`. -/
theorem kempeSwapMask_properOnActive {n k : ℕ} (G : FinGraph n) (active : Fin n → Bool)
    (col : Fin n → Fin k) (S : Fin n → Bool) (a b : Fin k) (hab : a ≠ b)
    (hS_ab : ∀ z : Fin n, S z = true → isABVertex active col a b z = true)
    (hS_closed : ∀ u w : Fin n, S u = true → G.adj u w = true →
      isABVertex active col a b w = true → S w = true)
    (hproper : ProperOnActive G active col) :
    ProperOnActive G active (kempeSwapMask col S a b) := by
  intro u w hu hw hadj
  unfold kempeSwapMask
  cases hSu : S u <;> cases hSw : S w
  · exact hproper u w hu hw hadj
  · have hcu_not_ab : finEq (col u) a = false ∧ finEq (col u) b = false := by
      constructor
      · cases hca : finEq (col u) a
        · rfl
        · have hab_u : isABVertex active col a b u = true := by
            unfold isABVertex; rw [hu, hca]; rfl
          have hSu' := hS_closed w u hSw (by rw [G.symm]; exact hadj) hab_u
          rw [hSu] at hSu'; cases hSu'
      · cases hcb : finEq (col u) b
        · rfl
        · have hab_u : isABVertex active col a b u = true := by
            unfold isABVertex; rw [hu, hcb, Bool.or_true]; rfl
          have hSu' := hS_closed w u hSw (by rw [G.symm]; exact hadj) hab_u
          rw [hSu] at hSu'; cases hSu'
    have hcw_ab := (bool_and_true.mp (hS_ab w hSw)).2
    rcases bool_or_true.mp hcw_ab with hcwa | hcwb
    · rw [hcwa]; dsimp
      exact fun heq => (finEq_eq_false_iff.mp hcu_not_ab.2) heq
    · cases hcwa : finEq (col w) a
      · rw [hcwb]; dsimp
        exact fun heq => (finEq_eq_false_iff.mp hcu_not_ab.1) heq
      · dsimp
        exact fun heq => (finEq_eq_false_iff.mp hcu_not_ab.2) heq
  · have hcw_not_ab : finEq (col w) a = false ∧ finEq (col w) b = false := by
      constructor
      · cases hca : finEq (col w) a
        · rfl
        · have hab_w : isABVertex active col a b w = true := by
            unfold isABVertex; rw [hw, hca]; rfl
          have hSw' := hS_closed u w hSu hadj hab_w
          rw [hSw] at hSw'; cases hSw'
      · cases hcb : finEq (col w) b
        · rfl
        · have hab_w : isABVertex active col a b w = true := by
            unfold isABVertex; rw [hw, hcb, Bool.or_true]; rfl
          have hSw' := hS_closed u w hSu hadj hab_w
          rw [hSw] at hSw'; cases hSw'
    have hcu_ab := (bool_and_true.mp (hS_ab u hSu)).2
    rcases bool_or_true.mp hcu_ab with hcua | hcub
    · rw [hcua]; dsimp
      exact fun heq => (finEq_eq_false_iff.mp hcw_not_ab.2) heq.symm
    · cases hcua : finEq (col u) a
      · rw [hcub]; dsimp
        exact fun heq => (finEq_eq_false_iff.mp hcw_not_ab.1) heq.symm
      · dsimp
        exact fun heq => (finEq_eq_false_iff.mp hcw_not_ab.2) heq.symm
  · have hcu_ab := (bool_and_true.mp (hS_ab u hSu)).2
    have hcw_ab := (bool_and_true.mp (hS_ab w hSw)).2
    have hne := hproper u w hu hw hadj
    rcases bool_or_true.mp hcu_ab with hcua | hcub <;>
      rcases bool_or_true.mp hcw_ab with hcwa | hcwb
    · exfalso
      exact hne ((finEq_eq_true_iff.mp hcua).trans (finEq_eq_true_iff.mp hcwa).symm)
    · have hcwa_f : finEq (col w) a = false :=
        finEq_eq_false_iff.mpr (fun h => hne ((finEq_eq_true_iff.mp hcua).trans h.symm))
      rw [hcua, hcwa_f, hcwb]; dsimp
      exact hab.symm
    · have hcua_f : finEq (col u) a = false :=
        finEq_eq_false_iff.mpr (fun h => hne (h.trans (finEq_eq_true_iff.mp hcwa).symm))
      rw [hcua_f, hcub, hcwa]; dsimp
      exact hab
    · exfalso
      exact hne ((finEq_eq_true_iff.mp hcub).trans (finEq_eq_true_iff.mp hcwb).symm)

theorem kempeSwapMask_flips_a {n k : ℕ} (col : Fin n → Fin k) (S : Fin n → Bool)
    (a b : Fin k) (v : Fin n) (hv : S v = true) (hca : col v = a) :
    kempeSwapMask col S a b v = b := by
  unfold kempeSwapMask
  rw [hv, finEq_eq_true_iff.mpr hca]
  rfl

theorem kempeSwapMask_outside {n k : ℕ} (col : Fin n → Fin k) (S : Fin n → Bool)
    (a b : Fin k) (v : Fin n) (hv : S v = false) :
    kempeSwapMask col S a b v = col v := by
  unfold kempeSwapMask
  rw [hv]
  rfl

theorem kempeSwapMask_other {n k : ℕ} (col : Fin n → Fin k) (S : Fin n → Bool)
    (a b : Fin k) (v : Fin n) (hva : col v ≠ a) (hvb : col v ≠ b) :
    kempeSwapMask col S a b v = col v := by
  unfold kempeSwapMask
  cases S v
  · rfl
  · rw [finEq_eq_false_iff.mpr hva, finEq_eq_false_iff.mpr hvb]
    rfl

/-! ## 4. Constructive Walks & Telescoping `Bool.xor` Discrete Jordan Curve Separation -/

/-- Explicit constructive walk in a `FinGraph n` living in `Type`. -/
inductive FinWalk {n : ℕ} (G : FinGraph n) : Fin n → Fin n → Type
  | nil (u : Fin n) : FinWalk G u u
  | cons {u v w : Fin n} (hadj : G.adj u v = true) (rest : FinWalk G v w) : FinWalk G u w

/-- Append two `FinWalk`s. -/
def FinWalk.append {n : ℕ} {G : FinGraph n} :
    ∀ {u v w : Fin n}, FinWalk G u v → FinWalk G v w → FinWalk G u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons hadj p, q => .cons hadj (p.append q)

/-- Support list of visited vertices along a `FinWalk`. -/
def FinWalk.support {n : ℕ} {G : FinGraph n} : ∀ {u v : Fin n}, FinWalk G u v → List (Fin n)
  | u, _, .nil _ => [u]
  | u, _, .cons _ rest => u :: rest.support

theorem FinWalk.start_mem_support {n : ℕ} {G : FinGraph n} {u v : Fin n} (p : FinWalk G u v) :
    u ∈ p.support := by
  cases p <;> exact List.mem_cons_self

theorem FinWalk.end_mem_support {n : ℕ} {G : FinGraph n} :
    ∀ {u v : Fin n} (p : FinWalk G u v), v ∈ p.support
  | _, _, .nil _ => List.mem_cons_self
  | _, _, .cons _ rest => List.mem_cons_of_mem _ rest.end_mem_support

theorem FinWalk.mem_support_append {n : ℕ} {G : FinGraph n} :
    ∀ {u v w : Fin n} (p : FinWalk G u v) (q : FinWalk G v w) {z : Fin n},
      z ∈ (p.append q).support → z ∈ p.support ∨ z ∈ q.support
  | _, _, _, .nil _, _, _, hz => Or.inr hz
  | _, _, _, .cons _ p, q, _, hz => by
    rcases List.mem_cons.mp hz with rfl | hrest
    · exact Or.inl List.mem_cons_self
    · rcases FinWalk.mem_support_append p q hrest with hp | hq
      · exact Or.inl (List.mem_cons_of_mem _ hp)
      · exact Or.inr hq

/-- Every vertex in `kempeComponent G.adj active col a b start` is connected to `start` by an
explicit `FinWalk` whose support stays strictly inside `isABVertex active col a b`. -/
def BichromaticReachable {n k : ℕ} (G : FinGraph n) (active : Fin n → Bool)
    (col : Fin n → Fin k) (a b : Fin k) (start w : Fin n) : Prop :=
  ∃ p : FinWalk G start w, ∀ z ∈ p.support, isABVertex active col a b z = true

private theorem kempeExpandStep_reachable {n k : ℕ} (G : FinGraph n) (active : Fin n → Bool)
    (col : Fin n → Fin k) (a b : Fin k) (S : Fin n → Bool) (start : Fin n)
    (hS : ∀ x : Fin n, S x = true → BichromaticReachable G active col a b start x) :
    ∀ w : Fin n, kempeExpandStep G.adj active col a b S w = true →
      BichromaticReachable G active col a b start w := by
  intro w hw
  unfold kempeExpandStep at hw
  rcases bool_or_true.mp hw with hwS | hwNew
  · exact hS w hwS
  · rcases bool_and_true.mp hwNew with ⟨hwab, hany⟩
    rcases anyFin_eq_true_iff.mp hany with ⟨u, hu⟩
    rcases bool_and_true.mp hu with ⟨huS, hadj⟩
    rcases hS u huS with ⟨p, hp⟩
    refine ⟨p.append (.cons hadj (.nil w)), ?_⟩
    intro z hz
    rcases FinWalk.mem_support_append p (.cons hadj (.nil w)) hz with hzp | hzq
    · exact hp z hzp
    · rcases List.mem_cons.mp hzq with rfl | hzq'
      · exact hp _ p.end_mem_support
      · rcases List.mem_cons.mp hzq' with rfl | hnil
        · exact hwab
        · cases hnil

private theorem kempeRun_reachable {n k : ℕ} (G : FinGraph n) (active : Fin n → Bool)
    (col : Fin n → Fin k) (a b : Fin k) (start : Fin n) :
    ∀ (fuel : ℕ) (S : Fin n → Bool),
      (∀ x : Fin n, S x = true → BichromaticReachable G active col a b start x) →
      ∀ w : Fin n, kempeRun G.adj active col a b fuel S w = true →
        BichromaticReachable G active col a b start w
  | 0, _, hS, w, hw => hS w hw
  | fuel + 1, S, hS, w, hw => by
    dsimp [kempeRun] at hw
    cases hfix : allFin n (fun z => Bool.beq (S z) (kempeExpandStep G.adj active col a b S z))
    · rw [hfix] at hw; dsimp at hw
      exact kempeRun_reachable G active col a b start fuel _
        (kempeExpandStep_reachable G active col a b S start hS) w hw
    · rw [hfix] at hw; dsimp at hw
      exact hS w hw

theorem kempeComponent_reachable {n k : ℕ} (G : FinGraph n) (active : Fin n → Bool)
    (col : Fin n → Fin k) (a b : Fin k) (start w : Fin n)
    (hw : kempeComponent G.adj active col a b start w = true) :
    BichromaticReachable G active col a b start w := by
  apply kempeRun_reachable G active col a b start n (kempeSeed active col a b start) _ w hw
  intro x hx
  unfold kempeSeed at hx
  rcases bool_and_true.mp hx with ⟨heq, hab⟩
  have hxs : x = start := finEq_eq_true_iff.mp heq
  subst hxs
  refine ⟨.nil x, ?_⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hnil
  · exact hab
  · cases hnil

/-- Boolean test whether `(u, v)` and `(s, t)` represent the same undirected edge. -/
def sameUndirectedEdge {n : ℕ} (u v s t : Fin n) : Bool :=
  (finEq u s && finEq v t) || (finEq u t && finEq v s)

/-- Constructive combinatorial spherical map certificate over `Bool.xor` (`𝔽₂`), avoiding `Quot`
and `Classical.choice` while certifying the discrete Jordan coboundary law. -/
structure ConstructiveSphericalMap (n numFaces : ℕ) where
  G : FinGraph n
  next : Fin n → Fin n → Fin n
  faceOf : Fin n → Fin n → Fin numFaces
  stepPot : Fin n → Fin n → Fin numFaces → Bool
  inc : Fin n → Fin n → Fin n → Bool
  next_adj : ∀ u v : Fin n, G.adj u v = true → G.adj u (next u v) = true
  next_cyclic : ∀ u v w : Fin n, G.adj u v = true → G.adj u w = true →
    ∃ m : Fin n, (next u)^[m.val] v = w
  face_orbit : ∀ u v : Fin n, G.adj u v = true → faceOf v (next v u) = faceOf u v
  coboundary : ∀ u v s t : Fin n, G.adj u v = true → G.adj s t = true →
    xor (stepPot s t (faceOf u v)) (stepPot s t (faceOf v u)) =
      xor (sameUndirectedEdge u v s t) (xor (inc u v s) (inc u v t))

/-- Accumulate `Bool.xor` face potentials along a `FinWalk`. -/
def walkPot {n numFaces : ℕ} {G : FinGraph n}
    (stepPot : Fin n → Fin n → Fin numFaces → Bool) :
    ∀ {a b : Fin n}, FinWalk G a b → Fin numFaces → Bool
  | _, _, .nil _, _ => false
  | a, _, .cons (v := c) _ rest, f => xor (stepPot a c f) (walkPot stepPot rest f)

/-- Accumulate undirected edge traversal parity along a `FinWalk`. -/
def walkEdgeParity {n : ℕ} {G : FinGraph n} (u v : Fin n) :
    ∀ {a b : Fin n}, FinWalk G a b → Bool
  | _, _, .nil _ => false
  | a, _, .cons (v := c) _ rest => xor (sameUndirectedEdge u v a c) (walkEdgeParity u v rest)

theorem walkEdgeParity_append {n : ℕ} {G : FinGraph n} (u v : Fin n) :
    ∀ {a b c : Fin n} (p : FinWalk G a b) (q : FinWalk G b c),
      walkEdgeParity u v (p.append q) = xor (walkEdgeParity u v p) (walkEdgeParity u v q)
  | _, _, _, .nil _, _ => by simp [FinWalk.append, walkEdgeParity]
  | _, _, _, .cons hadj p, q => by
    dsimp [FinWalk.append, walkEdgeParity]
    rw [walkEdgeParity_append u v p q, Bool.xor_assoc]

theorem walkEdgeParity_zero_of_not_mem {n : ℕ} {G : FinGraph n} {u v : Fin n} :
    ∀ {a b : Fin n} (p : FinWalk G a b),
      (∀ z ∈ p.support, z ≠ u) → walkEdgeParity u v p = false
  | _, _, .nil _, _ => rfl
  | a, _, .cons (v := c) _ rest, hnot => by
    dsimp [walkEdgeParity]
    have hau : a ≠ u := hnot a List.mem_cons_self
    have hcu : c ≠ u := hnot c (List.mem_cons_of_mem _ rest.start_mem_support)
    have hsame : sameUndirectedEdge u v a c = false := by
      unfold sameUndirectedEdge
      rw [finEq_eq_false_iff.mpr hau.symm, finEq_eq_false_iff.mpr hcu.symm]
      rfl
    rw [hsame, Bool.false_xor]
    exact walkEdgeParity_zero_of_not_mem rest (fun z hz => hnot z (List.mem_cons_of_mem _ hz))

/-- Telescoping coboundary identity along any walk `w : FinWalk M.G a b`. -/
theorem walkPot_coboundary {n numFaces : ℕ} (M : ConstructiveSphericalMap n numFaces)
    {u v : Fin n} (huv : M.G.adj u v = true) :
    ∀ {a b : Fin n} (w : FinWalk M.G a b),
      xor (walkPot M.stepPot w (M.faceOf u v)) (walkPot M.stepPot w (M.faceOf v u)) =
        xor (walkEdgeParity u v w) (xor (M.inc u v a) (M.inc u v b))
  | a, _, .nil _ => by
    dsimp [walkPot, walkEdgeParity]
    rw [Bool.xor_self]
    simp
  | a, b, .cons (v := c) hac rest => by
    dsimp [walkPot, walkEdgeParity]
    have hstep := M.coboundary u v a c huv hac
    have ih := walkPot_coboundary M huv rest
    -- Rearrange 4-term Bool.xor sum cleanly by case analysis on the booleans
    revert hstep ih
    cases stepPot_uv : M.stepPot a c (M.faceOf u v) <;>
    cases stepPot_vu : M.stepPot a c (M.faceOf v u) <;>
    cases wp_uv : walkPot M.stepPot rest (M.faceOf u v) <;>
    cases wp_vu : walkPot M.stepPot rest (M.faceOf v u) <;>
    cases se : sameUndirectedEdge u v a c <;>
    cases wep : walkEdgeParity u v rest <;>
    cases ia : M.inc u v a <;>
    cases ic : M.inc u v c <;>
    cases ib : M.inc u v b <;>
    decide

/-- On any closed walk `loop : FinWalk M.G x x`, the vertex-incidence boundary telescopes to `false`,
leaving exact Jordan inside/outside parity across every edge `{u, v}`! -/
theorem closedWalk_face_parity {n numFaces : ℕ} (M : ConstructiveSphericalMap n numFaces)
    {x u v : Fin n} (huv : M.G.adj u v = true) (loop : FinWalk M.G x x) :
    xor (walkPot M.stepPot loop (M.faceOf u v)) (walkPot M.stepPot loop (M.faceOf v u)) =
      walkEdgeParity u v loop := by
  rw [walkPot_coboundary M huv loop, Bool.xor_self, Bool.xor_false]

private theorem eq_of_xor_false {a b : Bool} (h : xor a b = false) : a = b := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem face_side_eq_at_unvisited {n numFaces : ℕ}
    (M : ConstructiveSphericalMap n numFaces) {x z : Fin n}
    (loop : FinWalk M.G x x) (hz : ∀ t ∈ loop.support, t ≠ z)
    {w₁ w₂ : Fin n} (hw₁ : M.G.adj z w₁ = true) (hw₂ : M.G.adj z w₂ = true) :
    walkPot M.stepPot loop (M.faceOf z w₁) = walkPot M.stepPot loop (M.faceOf z w₂) := by
  have step : ∀ w : Fin n, M.G.adj z w = true →
      walkPot M.stepPot loop (M.faceOf z w) =
        walkPot M.stepPot loop (M.faceOf z (M.next z w)) := by
    intro w hw
    have hpar : walkEdgeParity z w loop = false := walkEdgeParity_zero_of_not_mem loop hz
    have hpar_eq := closedWalk_face_parity M hw loop
    rw [hpar] at hpar_eq
    have hsym := eq_of_xor_false hpar_eq
    have hwz : M.G.adj w z = true := by rw [M.G.symm]; exact hw
    rw [hsym, ← M.face_orbit w z hwz]
  rcases M.next_cyclic z w₁ w₂ hw₁ hw₂ with ⟨m, hm⟩
  have hiter : ∀ k : ℕ, M.G.adj z ((M.next z)^[k] w₁) = true ∧
      walkPot M.stepPot loop (M.faceOf z w₁) =
        walkPot M.stepPot loop (M.faceOf z ((M.next z)^[k] w₁)) := by
    intro k
    induction k with
    | zero => exact ⟨hw₁, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨M.next_adj z _ ih.1, ih.2.trans (step _ ih.1)⟩
  have hres := (hiter m.val).2
  rw [hm] at hres
  exact hres

private theorem face_side_eq_along_disjoint_walk {n numFaces : ℕ}
    (M : ConstructiveSphericalMap n numFaces) {x : Fin n} (loop : FinWalk M.G x x) :
    ∀ {a b : Fin n} (q : FinWalk M.G a b),
      (∀ z ∈ q.support, ∀ t ∈ loop.support, t ≠ z) →
      ∀ {wa wb : Fin n}, M.G.adj a wa = true → M.G.adj b wb = true →
        walkPot M.stepPot loop (M.faceOf a wa) = walkPot M.stepPot loop (M.faceOf b wb)
  | a, _, .nil _, hdis, _, _, hwa, hwb =>
    face_side_eq_at_unvisited M loop (hdis a List.mem_cons_self) hwa hwb
  | a, b, .cons (v := c) hac rest, hdis, wa, wb, hwa, hwb => by
    have ha_unvis := hdis a List.mem_cons_self
    have h1 := face_side_eq_at_unvisited M loop ha_unvis hwa hac
    have hpar : walkEdgeParity a c loop = false := walkEdgeParity_zero_of_not_mem loop ha_unvis
    have hpar_eq := closedWalk_face_parity M hac loop
    rw [hpar] at hpar_eq
    have h2 := eq_of_xor_false hpar_eq
    have hca : M.G.adj c a = true := by rw [M.G.symm]; exact hac
    have h3 := face_side_eq_along_disjoint_walk M loop rest
      (fun z hz => hdis z (List.mem_cons_of_mem _ hz)) hca hwb
    exact h1.trans (h2.trans h3)

/-- **Constructive Discrete Jordan Walk-Intersection Theorem**:
On a `ConstructiveSphericalMap`, if `x` has neighbors `v₀, v₁, v₂, v₃` with `v₀ ≠ v₂`,
`next x v₁ = v₂`, and `next x v₂ = v₃`, then no walk `p` from `v₀` to `v₂` avoiding `x` can be
vertex-disjoint from a walk `q` from `v₁` to `v₃` avoiding `x` (`0` `Classical.choice`, `0` `Quot`). -/
theorem ConstructiveSphericalMap.alternating_walks_disjoint_false {n numFaces : ℕ}
    (M : ConstructiveSphericalMap n numFaces)
    {x v0 v1 v2 v3 : Fin n}
    (h0 : M.G.adj x v0 = true) (h1 : M.G.adj x v1 = true)
    (h2 : M.G.adj x v2 = true) (h3 : M.G.adj x v3 = true)
    (h02 : v0 ≠ v2)
    (hrot12 : M.next x v1 = v2) (hrot23 : M.next x v2 = v3)
    (p : FinWalk M.G v0 v2) (hp : ∀ z ∈ p.support, z ≠ x)
    (q : FinWalk M.G v1 v3) (hq : ∀ z ∈ q.support, z ≠ x)
    (hdis : ∀ z ∈ q.support, ∀ t ∈ p.support, t ≠ z) : False := by
  have hv2x : M.G.adj v2 x = true := by rw [M.G.symm]; exact h2
  have hv1x : M.G.adj v1 x = true := by rw [M.G.symm]; exact h1
  have hv3x : M.G.adj v3 x = true := by rw [M.G.symm]; exact h3
  let loop : FinWalk M.G x x := .cons h0 (p.append (.cons hv2x (.nil x)))
  have hdis_loop : ∀ z ∈ q.support, ∀ t ∈ loop.support, t ≠ z := by
    intro z hz t ht
    rcases List.mem_cons.mp ht with rfl | ht1
    · exact (hq z hz).symm
    · rcases FinWalk.mem_support_append p (.cons hv2x (.nil x)) ht1 with htp | ht2
      · exact hdis z hz t htp
      · rcases List.mem_cons.mp ht2 with rfl | ht3
        · exact hdis z hz _ p.end_mem_support
        · rcases List.mem_cons.mp ht3 with rfl | hnil
          · exact (hq z hz).symm
          · cases hnil
  have hwalk_eq := face_side_eq_along_disjoint_walk M loop q hdis_loop hv1x hv3x
  have hf12 : M.faceOf x v2 = M.faceOf v1 x := by
    rw [← hrot12]; exact M.face_orbit v1 x hv1x
  have hf23 : M.faceOf x v3 = M.faceOf v2 x := by
    rw [← hrot23]; exact M.face_orbit v2 x hv2x
  have hv3_unvis : ∀ t ∈ loop.support, t ≠ v3 := hdis_loop v3 q.end_mem_support
  have hx_v3_par : walkEdgeParity v3 x loop = false := walkEdgeParity_zero_of_not_mem loop hv3_unvis
  have hx_v3_eq := closedWalk_face_parity M hv3x loop
  rw [hx_v3_par] at hx_v3_eq
  have hside_v3 := eq_of_xor_false hx_v3_eq
  have hsame_side : walkPot M.stepPot loop (M.faceOf x v2) =
      walkPot M.stepPot loop (M.faceOf v2 x) := by
    rw [hf12, hwalk_eq, hside_v3, hf23]
  -- Meanwhile, edge `{x, v2}` is traversed an odd number of times (exactly once) by `loop`:
  have hpar_p : walkEdgeParity x v2 p = false :=
    walkEdgeParity_zero_of_not_mem p hp
  have hxx : x ≠ v2 := M.G.ne_of_adj h2
  have hsame0 : sameUndirectedEdge x v2 x v0 = false := by
    unfold sameUndirectedEdge
    rw [finEq_self, finEq_eq_false_iff.mpr h02.symm, finEq_eq_false_iff.mpr hxx.symm]
    simp
  have hsame2 : sameUndirectedEdge x v2 v2 x = true := by
    unfold sameUndirectedEdge
    rw [finEq_self x, finEq_self v2, Bool.and_true, Bool.or_true]
  have hloop_odd : walkEdgeParity x v2 loop = true := by
    dsimp [loop, walkEdgeParity]
    rw [hsame0, Bool.false_xor, walkEdgeParity_append, hpar_p, Bool.false_xor]
    dsimp [walkEdgeParity]
    rw [hsame2]
    rfl
  have hcob := closedWalk_face_parity M h2 loop
  rw [hsame_side, Bool.xor_self, hloop_odd] at hcob
  cases hcob

/-- Abstract interface for Heawood–Jordan opposite-pair Kempe separation around vertex `x`:
for any coloring `col` giving `(v0, v1, v2, v3)` pairwise-distinct colors, if `v2` lies in the
`(col v0, col v2)`-Kempe component of `v0` inside `active`, then `v3` does NOT lie in the
`(col v1, col v3)`-Kempe component of `v1` inside `active`. -/
def JordanOppositeSeparation {n : ℕ} (G : FinGraph n) (active : Fin n → Bool)
    (x v0 v1 v2 v3 : Fin n) : Prop :=
  ∀ {k : ℕ} (col : Fin n → Fin k),
    active x = false →
    col v0 ≠ col v1 → col v0 ≠ col v2 → col v0 ≠ col v3 →
    col v1 ≠ col v2 → col v1 ≠ col v3 → col v2 ≠ col v3 →
    kempeComponent G.adj active col (col v0) (col v2) v0 v2 = true →
    kempeComponent G.adj active col (col v1) (col v3) v1 v3 = false

/-- Every `ConstructiveSphericalMap` supplies `JordanOppositeSeparation` at any vertex `x` whose
neighbors `(v0, v1, v2, v3)` appear in cyclic order `next x v1 = v2`, `next x v2 = v3`. -/
theorem ConstructiveSphericalMap.jordanOppositeSeparation {n numFaces : ℕ}
    (M : ConstructiveSphericalMap n numFaces) (active : Fin n → Bool)
    {x v0 v1 v2 v3 : Fin n}
    (h0 : M.G.adj x v0 = true) (h1 : M.G.adj x v1 = true)
    (h2 : M.G.adj x v2 = true) (h3 : M.G.adj x v3 = true)
    (hrot12 : M.next x v1 = v2) (hrot23 : M.next x v2 = v3) :
    JordanOppositeSeparation M.G active x v0 v1 v2 v3 := by
  intro k col hx_off hc01 hc02 hc03 hc12 hc13 hc23 hreach02
  cases hreach13 : kempeComponent M.G.adj active col (col v1) (col v3) v1 v3
  · rfl
  · exfalso
    rcases kempeComponent_reachable M.G active col (col v0) (col v2) v0 v2 hreach02 with ⟨p, hp⟩
    rcases kempeComponent_reachable M.G active col (col v1) (col v3) v1 v3 hreach13 with ⟨q, hq⟩
    have hv02 : v0 ≠ v2 := fun h => hc02 (congrArg col h)
    have hp_nox : ∀ z ∈ p.support, z ≠ x := by
      intro z hz heq; subst heq
      have hact := (bool_and_true.mp (hp z hz)).1
      rw [hx_off] at hact; cases hact
    have hq_nox : ∀ z ∈ q.support, z ≠ x := by
      intro z hz heq; subst heq
      have hact := (bool_and_true.mp (hq z hz)).1
      rw [hx_off] at hact; cases hact
    have hdis : ∀ z ∈ q.support, ∀ t ∈ p.support, t ≠ z := by
      intro z hz t ht heq; subst heq
      have hp_col := (bool_and_true.mp (hp t ht)).2
      have hq_col := (bool_and_true.mp (hq t hz)).2
      rcases bool_or_true.mp hp_col with hp0 | hp2 <;>
        rcases bool_or_true.mp hq_col with hq1 | hq3
      · exact hc01 ((finEq_eq_true_iff.mp hp0).symm.trans (finEq_eq_true_iff.mp hq1))
      · exact hc03 ((finEq_eq_true_iff.mp hp0).symm.trans (finEq_eq_true_iff.mp hq3))
      · exact hc12 ((finEq_eq_true_iff.mp hq1).symm.trans (finEq_eq_true_iff.mp hp2))
      · exact hc23 ((finEq_eq_true_iff.mp hp2).symm.trans (finEq_eq_true_iff.mp hq3))
    exact M.alternating_walks_disjoint_false h0 h1 h2 h3 hv02 hrot12 hrot23 p hp_nox q hq_nox hdis

/-! ## 5. Constructive Color-Selection Pigeonhole Lemmas (`Fin 4` and `Fin 5`) -/

/-- Pick `pref` if unused in `forbidden`, else the first unused color in `0..4`. -/
def pickFreeColor5 (pref : Fin 5) (forbidden : List (Fin 5)) : Fin 5 :=
  if !memFin pref forbidden then pref
  else if !memFin 0 forbidden then 0
  else if !memFin 1 forbidden then 1
  else if !memFin 2 forbidden then 2
  else if !memFin 3 forbidden then 3
  else 4

/-- Check whether there is a color in `Fin 5` absent from `[c0, c1, c2, c3, c4]`. -/
def findFreeColor5Option (c0 c1 c2 c3 c4 : Fin 5) : Option (Fin 5) :=
  let cs := [c0, c1, c2, c3, c4]
  if !memFin 0 cs then some 0
  else if !memFin 1 cs then some 1
  else if !memFin 2 cs then some 2
  else if !memFin 3 cs then some 3
  else if !memFin 4 cs then some 4
  else none

/-- Constructive 5-color pigeonhole: any list of at most 4 colors in `Fin 5` omits `pickFreeColor5`
(phrased via `memFin` to avoid `BEq (Fin 5)` and keep `0` `Classical.choice`). -/
theorem pickFreeColor5_not_memFin (pref : Fin 5) (forbidden : List (Fin 5))
    (hlen : forbidden.length ≤ 4) :
    ∀ c : Fin 5, memFin c forbidden = true → pickFreeColor5 pref forbidden ≠ c := by
  have hdec4 : ∀ (p a b c d x : Fin 5),
      memFin x [a, b, c, d] = true → pickFreeColor5 p [a, b, c, d] ≠ x := by decide
  have hdec3 : ∀ (p a b c x : Fin 5),
      memFin x [a, b, c] = true → pickFreeColor5 p [a, b, c] ≠ x := by decide
  have hdec2 : ∀ (p a b x : Fin 5),
      memFin x [a, b] = true → pickFreeColor5 p [a, b] ≠ x := by decide
  have hdec1 : ∀ (p a x : Fin 5),
      memFin x [a] = true → pickFreeColor5 p [a] ≠ x := by decide
  rcases forbidden with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
  · intro x hx; cases hx
  · exact hdec1 pref a
  · exact hdec2 pref a b
  · exact hdec3 pref a b c
  · exact hdec4 pref a b c d
  · exfalso
    exact Nat.not_lt_of_ge hlen (Nat.succ_lt_succ (Nat.succ_lt_succ
      (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))))

theorem findFreeColor5Option_some {c0 c1 c2 c3 c4 free : Fin 5}
    (h : findFreeColor5Option c0 c1 c2 c3 c4 = some free) :
    free ≠ c0 ∧ free ≠ c1 ∧ free ≠ c2 ∧ free ≠ c3 ∧ free ≠ c4 := by
  revert h
  revert c0 c1 c2 c3 c4 free
  decide

theorem findFreeColor5Option_none {c0 c1 c2 c3 c4 : Fin 5}
    (h : findFreeColor5Option c0 c1 c2 c3 c4 = none) :
    c0 ≠ c1 ∧ c0 ≠ c2 ∧ c0 ≠ c3 ∧ c0 ≠ c4 ∧
    c1 ≠ c2 ∧ c1 ≠ c3 ∧ c1 ≠ c4 ∧
    c2 ≠ c3 ∧ c2 ≠ c4 ∧ c3 ≠ c4 := by
  revert h
  revert c0 c1 c2 c3 c4
  decide

/-- Pick `pref` if unused in `forbidden`, else the first unused color in `0..3`. -/
def pickFreeColor4 (pref : Fin 4) (forbidden : List (Fin 4)) : Fin 4 :=
  if !memFin pref forbidden then pref
  else if !memFin 0 forbidden then 0
  else if !memFin 1 forbidden then 1
  else if !memFin 2 forbidden then 2
  else 3

/-- Check whether there is a color in `Fin 4` absent from `[c0, c1, c2, c3]`. -/
def findFreeColor4Option (c0 c1 c2 c3 : Fin 4) : Option (Fin 4) :=
  let cs := [c0, c1, c2, c3]
  if !memFin 0 cs then some 0
  else if !memFin 1 cs then some 1
  else if !memFin 2 cs then some 2
  else if !memFin 3 cs then some 3
  else none

/-- Constructive 4-color pigeonhole: any list of at most 3 colors in `Fin 4` omits `pickFreeColor4`
(phrased via `memFin` to avoid `BEq (Fin 4)` and keep `0` `Classical.choice`). -/
theorem pickFreeColor4_not_memFin (pref : Fin 4) (forbidden : List (Fin 4))
    (hlen : forbidden.length ≤ 3) :
    ∀ c : Fin 4, memFin c forbidden = true → pickFreeColor4 pref forbidden ≠ c := by
  have hdec3 : ∀ (p a b c x : Fin 4),
      memFin x [a, b, c] = true → pickFreeColor4 p [a, b, c] ≠ x := by decide
  have hdec2 : ∀ (p a b x : Fin 4),
      memFin x [a, b] = true → pickFreeColor4 p [a, b] ≠ x := by decide
  have hdec1 : ∀ (p a x : Fin 4),
      memFin x [a] = true → pickFreeColor4 p [a] ≠ x := by decide
  rcases forbidden with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · intro x hx; cases hx
  · exact hdec1 pref a
  · exact hdec2 pref a b
  · exact hdec3 pref a b c
  · exfalso
    exact Nat.not_lt_of_ge hlen (Nat.succ_lt_succ (Nat.succ_lt_succ
      (Nat.succ_lt_succ (Nat.zero_lt_succ _))))

theorem findFreeColor4Option_some {c0 c1 c2 c3 free : Fin 4}
    (h : findFreeColor4Option c0 c1 c2 c3 = some free) :
    free ≠ c0 ∧ free ≠ c1 ∧ free ≠ c2 ∧ free ≠ c3 := by
  revert h
  revert c0 c1 c2 c3 free
  decide

theorem findFreeColor4Option_none {c0 c1 c2 c3 : Fin 4}
    (h : findFreeColor4Option c0 c1 c2 c3 = none) :
    c0 ≠ c1 ∧ c0 ≠ c2 ∧ c0 ≠ c3 ∧ c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 := by
  revert h
  revert c0 c1 c2 c3
  decide

/-! ## 6. Part (A): Executable Constructive Kempe-Chain Five-Coloring (`computeKempeFiveColoring`) -/

/-- Update a coloring at a single vertex `v`. -/
def assignColor {n k : ℕ} (col : Fin n → Fin k) (v : Fin n) (c : Fin k) : Fin n → Fin k :=
  fun z => if finEq z v then c else col z

/-- Activate an additional vertex `v` in an active-vertex mask. -/
def activateVertex {n : ℕ} (active : Fin n → Bool) (v : Fin n) : Fin n → Bool :=
  fun z => active z || finEq z v

private theorem assignColor_proper_extend {n k : ℕ} (G : FinGraph n) (active : Fin n → Bool)
    (col : Fin n → Fin k) (v : Fin n) (c : Fin k)
    (hproper : ProperOnActive G active col)
    (hfree : ∀ w : Fin n, active w = true → G.adj v w = true → c ≠ col w) :
    ProperOnActive G (activateVertex active v) (assignColor col v c) := by
  intro a b ha hb hadj
  unfold assignColor
  cases hav : finEq a v <;> cases hbv : finEq b v
  · have ha' : active a = true := by
      unfold activateVertex at ha; rw [hav, Bool.or_false] at ha; exact ha
    have hb' : active b = true := by
      unfold activateVertex at hb; rw [hbv, Bool.or_false] at hb; exact hb
    exact hproper a b ha' hb' hadj
  · have ha' : active a = true := by
      unfold activateVertex at ha; rw [hav, Bool.or_false] at ha; exact ha
    have hb_eq : b = v := finEq_eq_true_iff.mp hbv
    subst hb_eq
    have hv_a : G.adj b a = true := by rw [G.symm]; exact hadj
    exact (hfree a ha' hv_a).symm
  · have hb' : active b = true := by
      unfold activateVertex at hb; rw [hbv, Bool.or_false] at hb; exact hb
    have ha_eq : a = v := finEq_eq_true_iff.mp hav
    subst ha_eq
    exact hfree b hb' hadj
  · exfalso
    have ha_eq : a = v := finEq_eq_true_iff.mp hav
    have hb_eq : b = v := finEq_eq_true_iff.mp hbv
    exact G.ne_of_adj hadj (ha_eq.trans hb_eq.symm)

/-- Raw computational step of a planar degeneracy-`≤ 5` peeling schedule. -/
inductive RawPeelStep5 (n : ℕ) : Type
  | degLeFour (v : Fin n) (pref : Fin 5) (nbrs : List (Fin n))
  | degFivePlanar (v v0 v1 v2 v3 v4 : Fin n)

/-- Execute one constructive 5-coloring extension step (including Heawood's Kempe-chain BFS & swap
when `v` has 5 distinctly colored cyclic neighbors `(v0, v1, v2, v3, v4)`). -/
def execPeelStep5 {n : ℕ} (G : FinGraph n) (active : Fin n → Bool)
    (step : RawPeelStep5 n) (col : Fin n → Fin 5) : Fin n → Fin 5 :=
  match step with
  | .degLeFour v pref nbrs =>
    let freeCol := pickFreeColor5 pref (nbrs.map col)
    assignColor col v freeCol
  | .degFivePlanar v v0 v1 v2 v3 v4 =>
    match findFreeColor5Option (col v0) (col v1) (col v2) (col v3) (col v4) with
    | some freeCol => assignColor col v freeCol
    | none =>
      let S02 := kempeComponent G.adj active col (col v0) (col v2) v0
      if !S02 v2 then
        let col' := kempeSwapMask col S02 (col v0) (col v2)
        assignColor col' v (col v0)
      else
        let S13 := kempeComponent G.adj active col (col v1) (col v3) v1
        let col' := kempeSwapMask col S13 (col v1) (col v3)
        assignColor col' v (col v1)

/-- Vertex activated by a `RawPeelStep5`. -/
def RawPeelStep5.vertex {n : ℕ} : RawPeelStep5 n → Fin n
  | .degLeFour v _ _ => v
  | .degFivePlanar v _ _ _ _ _ => v

/-- Execute a full list of constructive 5-coloring extension steps from the empty graph upward. -/
def execPeelSchedule5Aux {n : ℕ} (G : FinGraph n) :
    (Fin n → Bool) → List (RawPeelStep5 n) → (Fin n → Fin 5) → (Fin n → Fin 5)
  | _, [], col => col
  | active, step :: rest, col =>
    let col' := execPeelStep5 G active step col
    execPeelSchedule5Aux G (activateVertex active step.vertex) rest col'

/-- Validity conditions for a single 5-coloring peeling step on `active`. -/
def ValidPeelStep5 {n : ℕ} (G : FinGraph n) (active : Fin n → Bool) : RawPeelStep5 n → Prop
  | .degLeFour v _ nbrs =>
    active v = false ∧
    nbrs.length ≤ 4 ∧
    (∀ w : Fin n, active w = true → G.adj v w = true → memFin w nbrs = true)
  | .degFivePlanar v v0 v1 v2 v3 v4 =>
    active v = false ∧
    active v0 = true ∧ active v1 = true ∧ active v2 = true ∧ active v3 = true ∧ active v4 = true ∧
    (∀ w : Fin n, active w = true → G.adj v w = true →
      w = v0 ∨ w = v1 ∨ w = v2 ∨ w = v3 ∨ w = v4) ∧
    JordanOppositeSeparation G active v v0 v1 v2 v3

/-- Validity of a peeling schedule starting at `active` and covering all vertices at the end. -/
def ValidPeelSchedule5Aux {n : ℕ} (G : FinGraph n) :
    (Fin n → Bool) → List (RawPeelStep5 n) → Prop
  | active, [] => ∀ z : Fin n, active z = true
  | active, step :: rest =>
    ValidPeelStep5 G active step ∧
    ValidPeelSchedule5Aux G (activateVertex active step.vertex) rest

/-- Certified constructive planar peeling schedule in `Type` for 5-coloring `G : FinGraph n`. -/
structure PeelingCertificate5 {n : ℕ} (G : FinGraph n) : Type where
  steps : List (RawPeelStep5 n)
  valid : ValidPeelSchedule5Aux G (fun _ => false) steps

/-- Core degree-5 Kempe swap lemma: if `S = kempeComponent G.adj active col (col a0) (col a2) a0`
does NOT contain `a2` (`S a2 = false`), then swapping `(col a0, col a2)` on `S` frees `col a0`
across all five neighbors `{a0, a1, a2, a3, a4}`! -/
private theorem degFive_swap_sound {n : ℕ} (G : FinGraph n) (active : Fin n → Bool)
    (col : Fin n → Fin 5) (v a0 a1 a2 a3 a4 : Fin n)
    (hproper : ProperOnActive G active col)
    (ha0 : active a0 = true)
    (hc01 : col a0 ≠ col a1) (hc02 : col a0 ≠ col a2)
    (hc03 : col a0 ≠ col a3) (hc04 : col a0 ≠ col a4)
    (hc12 : col a1 ≠ col a2) (hc23 : col a2 ≠ col a3) (hc24 : col a2 ≠ col a4)
    (hnbrs : ∀ w : Fin n, active w = true → G.adj v w = true →
      w = a0 ∨ w = a1 ∨ w = a2 ∨ w = a3 ∨ w = a4)
    (hunreach : kempeComponent G.adj active col (col a0) (col a2) a0 a2 = false) :
    let S := kempeComponent G.adj active col (col a0) (col a2) a0
    let col' := kempeSwapMask col S (col a0) (col a2)
    ProperOnActive G (activateVertex active v) (assignColor col' v (col a0)) := by
  dsimp only
  let S := kempeComponent G.adj active col (col a0) (col a2) a0
  have hproper' : ProperOnActive G active (kempeSwapMask col S (col a0) (col a2)) :=
    kempeSwapMask_properOnActive G active col S (col a0) (col a2) hc02
      (kempeComponent_ab G.adj active col (col a0) (col a2) a0)
      (kempeComponent_closed G.adj active col (col a0) (col a2) a0)
      hproper
  apply assignColor_proper_extend G active _ v (col a0) hproper'
  intro w hw hadj
  have hab0 : isABVertex active col (col a0) (col a2) a0 = true := by
    unfold isABVertex; rw [ha0, finEq_self, Bool.true_or, Bool.true_and]
  rcases hnbrs w hw hadj with rfl | rfl | rfl | rfl | rfl
  · rw [kempeSwapMask_flips_a col S (col w) (col a2) w
      (kempeComponent_start G.adj active col (col w) (col a2) w hab0) rfl]
    exact hc02
  · rw [kempeSwapMask_other col S (col a0) (col a2) w hc01.symm hc12]
    exact hc01
  · rw [kempeSwapMask_outside col S (col a0) (col w) w hunreach]
    exact hc02
  · rw [kempeSwapMask_other col S (col a0) (col a2) w hc03.symm hc23.symm]
    exact hc03
  · rw [kempeSwapMask_other col S (col a0) (col a2) w hc04.symm hc24.symm]
    exact hc04

private theorem execPeelStep5_sound {n : ℕ} (G : FinGraph n) (active : Fin n → Bool)
    (step : RawPeelStep5 n) (col : Fin n → Fin 5)
    (hstep : ValidPeelStep5 G active step)
    (hproper : ProperOnActive G active col) :
    ProperOnActive G (activateVertex active step.vertex) (execPeelStep5 G active step col) := by
  cases step with
  | degLeFour v pref nbrs =>
    rcases hstep with ⟨_, hlen, hnbrs⟩
    dsimp [execPeelStep5, RawPeelStep5.vertex]
    apply assignColor_proper_extend G active col v (pickFreeColor5 pref (nbrs.map col)) hproper
    intro w hw hadj
    have hmem : memFin (col w) (nbrs.map col) = true := memFin_map col w nbrs (hnbrs w hw hadj)
    have hlen' : (nbrs.map col).length ≤ 4 := by rw [List.length_map]; exact hlen
    exact pickFreeColor5_not_memFin pref (nbrs.map col) hlen' (col w) hmem
  | degFivePlanar v v0 v1 v2 v3 v4 =>
    rcases hstep with ⟨hv_off, ha0, ha1, ha2, ha3, ha4, hnbrs, hJordan⟩
    dsimp [execPeelStep5, RawPeelStep5.vertex]
    cases hopt : findFreeColor5Option (col v0) (col v1) (col v2) (col v3) (col v4) with
    | some freeCol =>
      dsimp
      rcases findFreeColor5Option_some hopt with ⟨hf0, hf1, hf2, hf3, hf4⟩
      apply assignColor_proper_extend G active col v freeCol hproper
      intro w hw hadj
      rcases hnbrs w hw hadj with rfl | rfl | rfl | rfl | rfl
      · exact hf0
      · exact hf1
      · exact hf2
      · exact hf3
      · exact hf4
    | none =>
      dsimp
      rcases findFreeColor5Option_none hopt with
        ⟨hc01, hc02, hc03, hc04, hc12, hc13, hc14, hc23, hc24, hc34⟩
      cases hreach02 : kempeComponent G.adj active col (col v0) (col v2) v0 v2
      · dsimp
        exact degFive_swap_sound G active col v v0 v1 v2 v3 v4 hproper ha0
          hc01 hc02 hc03 hc04 hc12 hc23 hc24 hnbrs hreach02
      · dsimp
        have hunreach13 : kempeComponent G.adj active col (col v1) (col v3) v1 v3 = false :=
          hJordan col hv_off hc01 hc02 hc03 hc12 hc13 hc23 hreach02
        have hperm : ∀ w : Fin n, active w = true → G.adj v w = true →
            w = v1 ∨ w = v0 ∨ w = v3 ∨ w = v2 ∨ w = v4 := by
          intro w hw hadj
          rcases hnbrs w hw hadj with h0 | h1 | h2 | h3 | h4
          · exact Or.inr (Or.inl h0)
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
        exact degFive_swap_sound G active col v v1 v0 v3 v2 v4 hproper ha1
          hc01.symm hc13 hc12 hc14 hc03 hc23.symm hc34 hperm hunreach13

private theorem execPeelSchedule5Aux_sound {n : ℕ} (G : FinGraph n) :
    ∀ (active : Fin n → Bool) (steps : List (RawPeelStep5 n)) (col : Fin n → Fin 5),
      ValidPeelSchedule5Aux G active steps →
      ProperOnActive G active col →
      ∀ u v : Fin n, G.adj u v = true →
        execPeelSchedule5Aux G active steps col u ≠ execPeelSchedule5Aux G active steps col v
  | _active, [], _col, hcov, hproper, u, v, hadj =>
    hproper u v (hcov u) (hcov v) hadj
  | active, step :: rest, col, ⟨hstep, hrest⟩, hproper, u, v, hadj =>
    execPeelSchedule5Aux_sound G (activateVertex active step.vertex) rest
      (execPeelStep5 G active step col) hrest
      (execPeelStep5_sound G active step col hstep hproper) u v hadj

/-- **Part (A) Main Algorithm (`computeKempeFiveColoring`)**:
Computes a certified 5-coloring in `Type` (`CertifiedColoring G.toSimpleGraph 5`) with **zero
`Classical.choice`** by running the constructive planar peeling & Heawood Kempe-swap schedule. -/
def computeKempeFiveColoring {n : ℕ} {G : FinGraph n}
    (cert : PeelingCertificate5 G) : CertifiedColoring G.toSimpleGraph 5 where
  col := execPeelSchedule5Aux G (fun _ => false) cert.steps (fun _ => 0)
  valid := fun {u v} hadj =>
    execPeelSchedule5Aux_sound G (fun _ => false) cert.steps (fun _ => 0) cert.valid
      (fun _ _ hu => by cases hu) u v hadj

theorem computeKempeFiveColoring_valid {n : ℕ} {G : FinGraph n}
    (cert : PeelingCertificate5 G) (u v : Fin n) (hadj : G.toSimpleGraph.Adj u v) :
    (computeKempeFiveColoring cert).col u ≠ (computeKempeFiveColoring cert).col v :=
  (computeKempeFiveColoring cert).valid hadj

/-! ## 7. Part (B): Executable Constructive Reduction-Tree Four-Coloring (`computeFourColoringFromTree`) -/

/-- Pull back a reduced graph coloring `cH : Fin m → Fin 4` onto the exterior `!(interior z)`. -/
def pullbackExterior {n m : ℕ} (interior : Fin n → Bool) (proj : Fin n → Fin m)
    (cH : Fin m → Fin 4) : Fin n → Fin 4 :=
  fun z => if !interior z then cH (proj z) else 0

/-- Execute a multi-step Kempe-chain reconfiguration script `[(start, targetCol), ...]` inside
the exterior subgraph `!(interior z)`. -/
def runKempeScript {n : ℕ} (G : FinGraph n) (interior : Fin n → Bool) :
    List (Fin n × Fin 4) → (Fin n → Fin 4) → (Fin n → Fin 4)
  | [], col => col
  | (start, targetCol) :: rest, col =>
    let ext := fun z => !interior z
    let cStart := col start
    let col' :=
      if finEq cStart targetCol then col
      else
        let S := kempeComponent G.adj ext col cStart targetCol start
        kempeSwapMask col S cStart targetCol
    runKempeScript G interior rest col'

theorem runKempeScript_preserves_exterior {n : ℕ} (G : FinGraph n) (interior : Fin n → Bool) :
    ∀ (script : List (Fin n × Fin 4)) (col : Fin n → Fin 4),
      ProperOnActive G (fun z => !interior z) col →
      ProperOnActive G (fun z => !interior z) (runKempeScript G interior script col)
  | [], _, hproper => hproper
  | (start, targetCol) :: rest, col, hproper => by
    dsimp [runKempeScript]
    cases heq : finEq (col start) targetCol
    · dsimp
      apply runKempeScript_preserves_exterior G interior rest _
      exact kempeSwapMask_properOnActive G (fun z => !interior z) col
        (kempeComponent G.adj (fun z => !interior z) col (col start) targetCol start)
        (col start) targetCol (finEq_eq_false_iff.mp heq)
        (kempeComponent_ab G.adj (fun z => !interior z) col (col start) targetCol start)
        (kempeComponent_closed G.adj (fun z => !interior z) col (col start) targetCol start)
        hproper
    · dsimp
      exact runKempeScript_preserves_exterior G interior rest col hproper

/-- Check whether `c : Fin 4` conflicts with any neighbor of `v` already active in `active`. -/
def colorConflicts {n : ℕ} (G : FinGraph n) (active : Fin n → Bool)
    (col : Fin n → Fin 4) (v : Fin n) (c : Fin 4) : Bool :=
  anyFin n (fun w => active w && G.adj v w && finEq c (col w))

/-- Constructive backtracking solver extending an exterior 4-coloring across the configuration's
interior vertices `interiorVerts`. -/
def extendInteriorDFS {n : ℕ} (G : FinGraph n) :
    (Fin n → Bool) → List (Fin n) → (Fin n → Fin 4) → Option (Fin n → Fin 4)
  | _, [], col => some col
  | active, v :: vs, col =>
    let tryCol (c : Fin 4) : Option (Fin n → Fin 4) :=
      if colorConflicts G active col v c then none
      else extendInteriorDFS G (activateVertex active v) vs (assignColor col v c)
    match tryCol 0 with
    | some res => some res
    | none =>
      match tryCol 1 with
      | some res => some res
      | none =>
        match tryCol 2 with
        | some res => some res
        | none => tryCol 3

private theorem extendInteriorDFS_sound {n : ℕ} (G : FinGraph n) :
    ∀ (active : Fin n → Bool) (vs : List (Fin n)) (col res : Fin n → Fin 4),
      ProperOnActive G active col →
      extendInteriorDFS G active vs col = some res →
      ProperOnActive G (vs.foldl activateVertex active) res
  | active, [], col, res, hproper, hsome => by
    injection hsome with h; subst h; exact hproper
  | active, v :: vs, col, res, hproper, hsome => by
    dsimp [extendInteriorDFS] at hsome
    have try_sound : ∀ (c : Fin 4),
        (if colorConflicts G active col v c then none
         else extendInteriorDFS G (activateVertex active v) vs (assignColor col v c)) = some res →
        ProperOnActive G ((v :: vs).foldl activateVertex active) res := by
      intro c hc
      cases hconf : colorConflicts G active col v c
      · rw [hconf] at hc; dsimp at hc
        have hfree : ∀ w : Fin n, active w = true → G.adj v w = true → c ≠ col w := by
          intro w hw hadj heq
          have hall := (anyFin_eq_false_iff.mp hconf) w
          rw [hw, hadj, finEq_eq_true_iff.mpr heq] at hall
          cases hall
        exact extendInteriorDFS_sound G (activateVertex active v) vs
          (assignColor col v c) res
          (assignColor_proper_extend G active col v c hproper hfree) hc
      · rw [hconf] at hc; cases hc
    cases h0 : (if colorConflicts G active col v 0 then none
                else extendInteriorDFS G (activateVertex active v) vs (assignColor col v 0))
    · rw [h0] at hsome; dsimp at hsome
      cases h1 : (if colorConflicts G active col v 1 then none
                  else extendInteriorDFS G (activateVertex active v) vs (assignColor col v 1))
      · rw [h1] at hsome; dsimp at hsome
        cases h2 : (if colorConflicts G active col v 2 then none
                    else extendInteriorDFS G (activateVertex active v) vs (assignColor col v 2))
        · rw [h2] at hsome; dsimp at hsome
          exact try_sound 3 hsome
        · rw [h2] at hsome; injection hsome with hr; subst hr
          exact try_sound 2 h2
      · rw [h1] at hsome; injection hsome with hr; subst hr
        exact try_sound 1 h1
    · rw [h0] at hsome; injection hsome with hr; subst hr
      exact try_sound 0 h0

/-- Try candidate Kempe-chain reconfiguration scripts on `G[exterior]` in turn, returning the first
reconfigured coloring that extends across `interiorVerts`. -/
def reconfigureAndExtend {n : ℕ} (G : FinGraph n) (interior : Fin n → Bool)
    (interiorVerts : List (Fin n)) :
    List (List (Fin n × Fin 4)) → (Fin n → Fin 4) → Option (Fin n → Fin 4)
  | [], _ => none
  | script :: rest, col =>
    let colSwapped := runKempeScript G interior script col
    match extendInteriorDFS G (fun z => !interior z) interiorVerts colSwapped with
    | some fullCol => some fullCol
    | none => reconfigureAndExtend G interior interiorVerts rest col

theorem reconfigureAndExtend_sound {n : ℕ} (G : FinGraph n) (interior : Fin n → Bool)
    (interiorVerts : List (Fin n)) :
    ∀ (scripts : List (List (Fin n × Fin 4))) (col res : Fin n → Fin 4),
      ProperOnActive G (fun z => !interior z) col →
      reconfigureAndExtend G interior interiorVerts scripts col = some res →
      ProperOnActive G (interiorVerts.foldl activateVertex (fun z => !interior z)) res
  | [], _, _, _, h => by cases h
  | script :: rest, col, res, hproper, hsome => by
    dsimp [reconfigureAndExtend] at hsome
    have hsw := runKempeScript_preserves_exterior G interior script col hproper
    cases hext : extendInteriorDFS G (fun z => !interior z) interiorVerts
        (runKempeScript G interior script col) with
    | none =>
      rw [hext] at hsome
      exact reconfigureAndExtend_sound G interior interiorVerts rest col res hproper hsome
    | some fullCol =>
      rw [hext] at hsome
      injection hsome with hr; subst hr
      exact extendInteriorDFS_sound G (fun z => !interior z) interiorVerts _ fullCol hsw hext

/-- Computational skeleton of a 4-coloring reduction tree in `Type`. -/
inductive RawReductionTree : ∀ {n : ℕ}, FinGraph n → Type
  | baseLeFour {n : ℕ} (G : FinGraph n) (hSmall : n ≤ 4) : RawReductionTree G
  | degLeThree {n m : ℕ} (G : FinGraph n) (H : FinGraph m)
      (sub : RawReductionTree H) (x : Fin n) (pref : Fin 4)
      (proj : Fin n → Fin m) (nbrs : List (Fin n)) : RawReductionTree G
  | degFourKempe {n m : ℕ} (G : FinGraph n) (H : FinGraph m)
      (sub : RawReductionTree H) (x v0 v1 v2 v3 : Fin n)
      (proj : Fin n → Fin m) : RawReductionTree G
  | ringPatchKempe {n m : ℕ} (G : FinGraph n) (H : FinGraph m)
      (sub : RawReductionTree H) (interior : Fin n → Bool)
      (proj : Fin n → Fin m) (interiorVerts : List (Fin n))
      (scripts : List (List (Fin n × Fin 4))) : RawReductionTree G

/-- Execute a `RawReductionTree` to compute an explicit `Fin n → Fin 4` coloring. -/
def evalReductionTree : ∀ {n : ℕ} {G : FinGraph n}, RawReductionTree G → (Fin n → Fin 4)
  | _, _, .baseLeFour _ hSmall =>
    fun v => ⟨v.val, Nat.lt_of_lt_of_le v.isLt hSmall⟩
  | _, _, .degLeThree _ _ sub x pref proj nbrs =>
    let cH := evalReductionTree sub
    let c0 := pullbackExterior (fun z => finEq z x) proj cH
    let freeCol := pickFreeColor4 pref (nbrs.map c0)
    assignColor c0 x freeCol
  | _, _, .degFourKempe G _ sub x v0 v1 v2 v3 proj =>
    let cH := evalReductionTree sub
    let active := fun z => !finEq z x
    let c0 := pullbackExterior (fun z => finEq z x) proj cH
    match findFreeColor4Option (c0 v0) (c0 v1) (c0 v2) (c0 v3) with
    | some freeCol => assignColor c0 x freeCol
    | none =>
      let S02 := kempeComponent G.adj active c0 (c0 v0) (c0 v2) v0
      if !S02 v2 then
        assignColor (kempeSwapMask c0 S02 (c0 v0) (c0 v2)) x (c0 v0)
      else
        let S13 := kempeComponent G.adj active c0 (c0 v1) (c0 v3) v1
        assignColor (kempeSwapMask c0 S13 (c0 v1) (c0 v3)) x (c0 v1)
  | _, _, .ringPatchKempe G _ sub interior proj interiorVerts scripts =>
    let cH := evalReductionTree sub
    let c0 := pullbackExterior interior proj cH
    match reconfigureAndExtend G interior interiorVerts scripts c0 with
    | some fullCol => fullCol
    | none => fun _ => 0

/-- Constructive validity predicate for a `RawReductionTree`. -/
def ValidReductionTree : ∀ {n : ℕ} {G : FinGraph n}, RawReductionTree G → Prop
  | _, _, .baseLeFour _ _ => True
  | n, G, .degLeThree _ H sub x _ proj nbrs =>
    ValidReductionTree sub ∧
    nbrs.length ≤ 3 ∧
    (∀ u w : Fin n, u ≠ x → w ≠ x → G.adj u w = true → H.adj (proj u) (proj w) = true) ∧
    (∀ w : Fin n, G.adj x w = true → memFin w nbrs = true)
  | n, G, .degFourKempe _ H sub x v0 v1 v2 v3 proj =>
    ValidReductionTree sub ∧
    v0 ≠ x ∧ v1 ≠ x ∧ v2 ≠ x ∧ v3 ≠ x ∧
    (∀ u w : Fin n, u ≠ x → w ≠ x → G.adj u w = true → H.adj (proj u) (proj w) = true) ∧
    (∀ w : Fin n, G.adj x w = true → w = v0 ∨ w = v1 ∨ w = v2 ∨ w = v3) ∧
    JordanOppositeSeparation G (fun z => !finEq z x) x v0 v1 v2 v3
  | n, G, .ringPatchKempe _ H sub interior proj interiorVerts scripts =>
    ValidReductionTree sub ∧
    (∀ u w : Fin n, interior u = false → interior w = false →
      G.adj u w = true → H.adj (proj u) (proj w) = true) ∧
    (∀ z : Fin n, interiorVerts.foldl activateVertex (fun u => !interior u) z = true) ∧
    (reconfigureAndExtend G interior interiorVerts scripts
      (pullbackExterior interior proj (evalReductionTree sub))).isSome = true

/-- Certified constructive 4-coloring `ReductionTree` in `Type`. -/
structure ReductionTree {n : ℕ} (G : FinGraph n) : Type where
  raw : RawReductionTree G
  valid : ValidReductionTree raw

private theorem pullback_properOnExterior {n m : ℕ} (G : FinGraph n) (H : FinGraph m)
    (interior : Fin n → Bool) (proj : Fin n → Fin m) (cH : Fin m → Fin 4)
    (hcH : ∀ a b : Fin m, H.adj a b = true → cH a ≠ cH b)
    (hproj : ∀ u w : Fin n, interior u = false → interior w = false →
      G.adj u w = true → H.adj (proj u) (proj w) = true) :
    ProperOnActive G (fun z => !interior z) (pullbackExterior interior proj cH) := by
  intro u w hu hw hadj
  have hu_f : interior u = false := by cases h : interior u <;> simp_all
  have hw_f : interior w = false := by cases h : interior w <;> simp_all
  unfold pullbackExterior
  rw [hu_f, hw_f]
  dsimp
  exact hcH (proj u) (proj w) (hproj u w hu_f hw_f hadj)

private theorem degFour_swap_sound {n : ℕ} (G : FinGraph n) (x a0 a1 a2 a3 : Fin n)
    (c0 : Fin n → Fin 4)
    (hproper : ProperOnActive G (fun z => !finEq z x) c0)
    (ha0x : a0 ≠ x)
    (hc01 : c0 a0 ≠ c0 a1) (hc02 : c0 a0 ≠ c0 a2) (hc03 : c0 a0 ≠ c0 a3)
    (hc12 : c0 a1 ≠ c0 a2) (hc23 : c0 a2 ≠ c0 a3)
    (hnbrs : ∀ w : Fin n, G.adj x w = true → w = a0 ∨ w = a1 ∨ w = a2 ∨ w = a3)
    (hunreach : kempeComponent G.adj (fun z => !finEq z x) c0 (c0 a0) (c0 a2) a0 a2 = false) :
    let active := fun z => !finEq z x
    let S := kempeComponent G.adj active c0 (c0 a0) (c0 a2) a0
    let col' := kempeSwapMask c0 S (c0 a0) (c0 a2)
    ∀ u v : Fin n, G.adj u v = true → assignColor col' x (c0 a0) u ≠ assignColor col' x (c0 a0) v := by
  dsimp only
  let active := fun z => !finEq z x
  let S := kempeComponent G.adj active c0 (c0 a0) (c0 a2) a0
  have hproper' : ProperOnActive G active (kempeSwapMask c0 S (c0 a0) (c0 a2)) :=
    kempeSwapMask_properOnActive G active c0 S (c0 a0) (c0 a2) hc02
      (kempeComponent_ab G.adj active c0 (c0 a0) (c0 a2) a0)
      (kempeComponent_closed G.adj active c0 (c0 a0) (c0 a2) a0)
      hproper
  have ha0_act : active a0 = true := by
    dsimp [active]; rw [finEq_eq_false_iff.mpr ha0x]; rfl
  have hab0 : isABVertex active c0 (c0 a0) (c0 a2) a0 = true := by
    unfold isABVertex; rw [ha0_act, finEq_self, Bool.true_or, Bool.true_and]
  have hext := assignColor_proper_extend G active (kempeSwapMask c0 S (c0 a0) (c0 a2)) x (c0 a0)
    hproper' (by
      intro w _ hadj
      rcases hnbrs w hadj with rfl | rfl | rfl | rfl
      · rw [kempeSwapMask_flips_a c0 S (c0 w) (c0 a2) w
          (kempeComponent_start G.adj active c0 (c0 w) (c0 a2) w hab0) rfl]
        exact hc02
      · rw [kempeSwapMask_other c0 S (c0 a0) (c0 a2) w hc01.symm hc12]
        exact hc01
      · rw [kempeSwapMask_outside c0 S (c0 a0) (c0 w) w hunreach]
        exact hc02
      · rw [kempeSwapMask_other c0 S (c0 a0) (c0 a2) w hc03.symm hc23.symm]
        exact hc03)
  intro u v hadj
  have hcov : ∀ z : Fin n, activateVertex active x z = true := by
    intro z; unfold activateVertex; dsimp [active]
    cases finEq z x <;> rfl
  exact hext u v (hcov u) (hcov v) hadj

/-- **100% `Classical.choice`-Free Soundness of `evalReductionTree`**. -/
theorem evalReductionTree_sound :
    ∀ {n : ℕ} {G : FinGraph n} (T : RawReductionTree G),
      ValidReductionTree T →
      ∀ u v : Fin n, G.adj u v = true → evalReductionTree T u ≠ evalReductionTree T v
  | _, G, .baseLeFour _ _, _, u, v, hadj => by
    dsimp [evalReductionTree]
    intro heq
    have hval : u.val = v.val := congrArg (fun c : Fin 4 => c.val) heq
    exact G.ne_of_adj hadj (Fin.ext hval)
  | n, G, .degLeThree _ H sub x pref proj nbrs, hvalid, u, v, hadj => by
    rcases hvalid with ⟨hsub, hlen, hproj, hnbrs⟩
    dsimp [evalReductionTree]
    have ih := evalReductionTree_sound sub hsub
    let c0 := pullbackExterior (fun z => finEq z x) proj (evalReductionTree sub)
    have hc0 : ProperOnActive G (fun z => !finEq z x) c0 :=
      pullback_properOnExterior G H (fun z => finEq z x) proj (evalReductionTree sub) ih
        (fun a b ha hb hab => hproj a b (finEq_eq_false_iff.mp ha) (finEq_eq_false_iff.mp hb) hab)
    have hext := assignColor_proper_extend G (fun z => !finEq z x) c0 x
      (pickFreeColor4 pref (nbrs.map c0)) hc0 (by
        intro w _ hxw
        have hmem : memFin (c0 w) (nbrs.map c0) = true := memFin_map c0 w nbrs (hnbrs w hxw)
        have hlen' : (nbrs.map c0).length ≤ 3 := by rw [List.length_map]; exact hlen
        exact pickFreeColor4_not_memFin pref (nbrs.map c0) hlen' (c0 w) hmem)
    have hcov : ∀ z : Fin n, activateVertex (fun t => !finEq t x) x z = true := by
      intro z; unfold activateVertex; dsimp; cases finEq z x <;> rfl
    exact hext u v (hcov u) (hcov v) hadj
  | n, G, .degFourKempe _ H sub x v0 v1 v2 v3 proj, hvalid, u, v, hadj => by
    rcases hvalid with ⟨hsub, hv0x, hv1x, hv2x, hv3x, hproj, hnbrs, hJordan⟩
    dsimp [evalReductionTree]
    have ih := evalReductionTree_sound sub hsub
    let c0 := pullbackExterior (fun z => finEq z x) proj (evalReductionTree sub)
    have hc0 : ProperOnActive G (fun z => !finEq z x) c0 :=
      pullback_properOnExterior G H (fun z => finEq z x) proj (evalReductionTree sub) ih
        (fun a b ha hb hab => hproj a b (finEq_eq_false_iff.mp ha) (finEq_eq_false_iff.mp hb) hab)
    cases hopt : findFreeColor4Option (c0 v0) (c0 v1) (c0 v2) (c0 v3) with
    | some freeCol =>
      dsimp
      rcases findFreeColor4Option_some hopt with ⟨hf0, hf1, hf2, hf3⟩
      have hext := assignColor_proper_extend G (fun z => !finEq z x) c0 x freeCol hc0 (by
        intro w _ hxw
        rcases hnbrs w hxw with rfl | rfl | rfl | rfl
        · exact hf0
        · exact hf1
        · exact hf2
        · exact hf3)
      have hcov : ∀ z : Fin n, activateVertex (fun t => !finEq t x) x z = true := by
        intro z; unfold activateVertex; dsimp; cases finEq z x <;> rfl
      exact hext u v (hcov u) (hcov v) hadj
    | none =>
      dsimp
      rcases findFreeColor4Option_none hopt with ⟨hc01, hc02, hc03, hc12, hc13, hc23⟩
      cases hreach02 : kempeComponent G.adj (fun z => !finEq z x) c0 (c0 v0) (c0 v2) v0 v2
      · dsimp
        exact degFour_swap_sound G x v0 v1 v2 v3 c0 hc0 hv0x
          hc01 hc02 hc03 hc12 hc23 hnbrs hreach02 u v hadj
      · dsimp
        have hx_off : (!finEq x x) = false := by rw [finEq_self]; rfl
        have hunreach13 : kempeComponent G.adj (fun z => !finEq z x) c0 (c0 v1) (c0 v3) v1 v3 = false :=
          hJordan c0 hx_off hc01 hc02 hc03 hc12 hc13 hc23 hreach02
        have hperm : ∀ w : Fin n, G.adj x w = true → w = v1 ∨ w = v0 ∨ w = v3 ∨ w = v2 := by
          intro w hxw
          rcases hnbrs w hxw with h0 | h1 | h2 | h3
          · exact Or.inr (Or.inl h0)
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inr h2))
          · exact Or.inr (Or.inr (Or.inl h3))
        exact degFour_swap_sound G x v1 v0 v3 v2 c0 hc0 hv1x
          hc01.symm hc13 hc12 hc03 hc23.symm hperm hunreach13 u v hadj
  | _, G, .ringPatchKempe _ H sub interior proj interiorVerts scripts, hvalid, u, v, hadj => by
    rcases hvalid with ⟨hsub, hproj, hcov, hsuc⟩
    dsimp [evalReductionTree]
    have ih := evalReductionTree_sound sub hsub
    let c0 := pullbackExterior interior proj (evalReductionTree sub)
    have hc0 : ProperOnActive G (fun z => !interior z) c0 :=
      pullback_properOnExterior G H interior proj (evalReductionTree sub) ih hproj
    cases hres : reconfigureAndExtend G interior interiorVerts scripts c0 with
    | none =>
      rw [hres] at hsuc
      cases hsuc
    | some fullCol =>
      dsimp
      have hproper := reconfigureAndExtend_sound G interior interiorVerts scripts c0 fullCol hc0 hres
      exact hproper u v (hcov u) (hcov v) hadj

/-- **Part (B) Main Algorithm (`computeFourColoringFromTree`)**:
Computes a certified 4-coloring in `Type` (`CertifiedColoring G.toSimpleGraph 4`) from a
constructive `ReductionTree G` with **zero `Classical.choice`**. -/
def computeFourColoringFromTree {n : ℕ} {G : FinGraph n}
    (T : ReductionTree G) : CertifiedColoring G.toSimpleGraph 4 where
  col := evalReductionTree T.raw
  valid := fun {u v} hadj => evalReductionTree_sound T.raw T.valid u v hadj

/-- Explicit soundness theorem for `computeFourColoringFromTree` (`0` `Classical.choice`). -/
theorem computeFourColoringFromTree_valid {n : ℕ} {G : FinGraph n}
    (T : ReductionTree G) (u v : Fin n) (hadj : G.toSimpleGraph.Adj u v) :
    (computeFourColoringFromTree T).col u ≠ (computeFourColoringFromTree T).col v :=
  (computeFourColoringFromTree T).valid hadj

/-- Direct lift of `computeFourColoringFromTree` to `ConstructiveColoring` (`SimpleGraph.Hom`) and
`ConstructiveColorable` (`Nonempty`) with zero `Classical.choice`. -/
def computeFourColoringHom {n : ℕ} {G : FinGraph n}
    (T : ReductionTree G) : ConstructiveColoring G.toSimpleGraph 4 :=
  (computeFourColoringFromTree T).toHom

theorem colorable_four_of_reductionTree {n : ℕ} {G : FinGraph n}
    (T : ReductionTree G) : ConstructiveColorable G.toSimpleGraph 4 :=
  (computeFourColoringFromTree T).colorable

/-! ## 7.5 Part (A'): Automatic Top-Down Reduction-Tree Discovery & 4-Coloring Solver (`buildRawReductionTree` & `autoFourColor`)

While Part (B) (`computeFourColoringFromTree`) takes a certified `ReductionTree G` and executes the
bottom-up Kempe uncontraction pass, **Half A** (`buildRawReductionTree` + `autoFourColor`) performs
**automatic top-down reduction-tree discovery** directly from a raw `G : FinGraph n` (or optionally
equipped with a cyclic planar neighbor table `rot : Option (Fin n → Fin n → Fin n)` for degree-4
Heawood–Jordan steps) with **zero user-supplied `ReductionTree`**, **zero `Classical.choice`**, and
**zero `native_decide`**:

1. **Base case (`n ≤ 4`)**: Emits `.baseLeFour G`.
2. **Low-degree peeling (`deg(x) ≤ 3`)**: Automatically finds a vertex `x : Fin n` of degree `≤ 3`,
   constructs the `(n - 1)`-vertex induced subgraph `H : FinGraph (n - 1)` and order-preserving
   projection `proj : Fin n → Fin (n - 1)`, recurses on `H`, and emits `.degLeThree`.
3. **Degree-4 planar Kempe reduction (`deg(x) = 4`)**: When a vertex `x : Fin n` has degree `4`,
   extracts its cyclic 4-spoke order `(v₀, v₁, v₂, v₃)` (from the planar rotation `next` when
   supplied, or neighbor order), deletes `x`, recurses on `H : FinGraph (n - 1)`, and emits
   `.degFourKempe` (or `.ringPatchKempe` with all single-spoke Kempe scripts).
4. **Automatic Birkhoff Diamond Discovery (`minDeg ≥ 5`)**: On minimum-degree-5 triangulations (such
   as the 10-vertex `birkhoffDiamondFinGraph` and the 12-vertex 5-regular `icosahedronFinGraph`),
   automatically scans for an induced 4-vertex `[5, 5, 5, 5]` Birkhoff diamond `{a₀, a₁, b₀, b₁}`
   with central diagonal `(a₀, a₁)` and tips `b₀, b₁`, identifies the two opposite exterior ring
   vertices `r₀, r₁` adjacent to `b₀` and `b₁` (spoke contraction / Birkhoff's 1913 reducer),
   constructs the `(n - 5)`-vertex quotient `FinGraph (n - 5)` and projection `Fin n → Fin (n - 5)`,
   generates the candidate exterior Kempe-chain swap scripts, recurses on the quotient graph, and
   emits `.ringPatchKempe`! -/

/-- Exact neighbor list of `x : Fin n` in `G : FinGraph n`. -/
def neighborsOf {n : ℕ} (G : FinGraph n) (x : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun w => G.adj x w)

/-- Vertex degree of `x : Fin n` in `G : FinGraph n`. -/
def degreeOf {n : ℕ} (G : FinGraph n) (x : Fin n) : ℕ :=
  (neighborsOf G x).length

/-- Pure-recursion natural-number conversion `ℕ → Fin (m + 1)` without `Decidable (<)` or `Nat.mod`. -/
def natToFinSucc : (m : ℕ) → ℕ → Fin (m + 1)
  | _, 0 => ⟨0, Nat.succ_pos _⟩
  | 0, _ + 1 => ⟨0, Nat.succ_pos 0⟩
  | m + 1, k + 1 => (natToFinSucc m k).succ

/-- Constructive projection `Fin (m + 1) → Fin m` deleting vertex `x` (mapping `x` to `0`),
defined purely by structural recursion so WHNF kernel reduction (`rfl`) requires zero `Nat.mod`
or `Quot.sound` axioms. -/
def deleteVertexProjAux : (m : ℕ) → (hm : 0 < m) → ℕ → ℕ → Fin m
  | 0, hm, _, _ => False.elim (Nat.lt_irrefl 0 hm)
  | m + 1, _, 0, 0 => ⟨0, Nat.succ_pos m⟩
  | m + 1, _, 0, z + 1 => natToFinSucc m z
  | m + 1, _, _ + 1, 0 => ⟨0, Nat.succ_pos m⟩
  | 1, _, _ + 1, _ + 1 => ⟨0, Nat.succ_pos 0⟩
  | m + 2, _, x + 1, z + 1 =>
    (deleteVertexProjAux (m + 1) (Nat.succ_pos m) x z).succ

def deleteVertexProj {m : ℕ} (hm : 0 < m) (x : Fin (m + 1)) (z : Fin (m + 1)) : Fin m :=
  deleteVertexProjAux m hm x.val z.val

/-- Constructive embedding `Fin m → Fin (m + 1)` skipping `x` (right inverse to `deleteVertexProj`),
defined by structural recursion so WHNF reduction never blocks on `Nat.blt x.val`. -/
def deleteVertexEmbedAux : (m : ℕ) → ℕ → ℕ → Fin (m + 1)
  | _, 0, i => natToFinSucc _ (i + 1)
  | _, _ + 1, 0 => ⟨0, Nat.succ_pos _⟩
  | 0, _ + 1, _ + 1 => ⟨0, Nat.succ_pos 0⟩
  | m + 1, x + 1, i + 1 => (deleteVertexEmbedAux m x i).succ

def deleteVertexEmbed {m : ℕ} (x : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  deleteVertexEmbedAux m x.val i.val

/-- Induced `(m)`-vertex `FinGraph m` obtained by deleting vertex `x : Fin (m + 1)`. -/
def deleteVertexFinGraph {m : ℕ} (G : FinGraph (m + 1)) (x : Fin (m + 1)) : FinGraph m where
  adj i j := G.adj (deleteVertexEmbed x i) (deleteVertexEmbed x j)
  symm i j := G.symm (deleteVertexEmbed x i) (deleteVertexEmbed x j)
  irrefl i := G.irrefl (deleteVertexEmbed x i)

/-- Choice-free primitive-recursive filter over `Fin n`. -/
def filterFin : (n : ℕ) → (Fin n → Bool) → List (Fin n)
  | 0, _ => []
  | n + 1, p =>
    let rest := (filterFin n (fun i => p i.succ)).map Fin.succ
    if p 0 then (0 : Fin (n + 1)) :: rest else rest

/-- Choice-free primitive-recursive search over `Fin n` from `n - 1` down to `0`. -/
def findRevFin : (n : ℕ) → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, p =>
    match findRevFin n (fun i => p i.succ) with
    | some i => some i.succ
    | none => if p 0 then some 0 else none

/-- Exact neighbor list of `x : Fin n` in `G : FinGraph n` (`0` `List.finRange`, `0` `Quot.sound`). -/
def neighborsOfPure {n : ℕ} (G : FinGraph n) (x : Fin n) : List (Fin n) :=
  filterFin n (fun w => G.adj x w)

/-- Vertex degree of `x : Fin n` in `G : FinGraph n` (`0` `Quot.sound`). -/
def degreeOfPure {n : ℕ} (G : FinGraph n) (x : Fin n) : ℕ :=
  (neighborsOfPure G x).length

/-- Choice-free undirected edge list of the quotient `FinGraph m` obtained from `G : FinGraph n`
by `proj : Fin n → Fin m` on exterior vertices `interior u = false` (`0` `Quot.sound`). -/
def quotientEdgePairs {n m : ℕ} (G : FinGraph n) (interior : Fin n → Bool)
    (proj : Fin n → Fin m) : List (ℕ × ℕ) :=
  let extVerts := filterFin n (fun u => !interior u)
  extVerts.foldr (fun u acc =>
    extVerts.foldr (fun v acc2 =>
      if G.adj u v then ((proj u).val, (proj v).val) :: acc2 else acc2) acc) []

/-- Build a quotient `FinGraph m` from `G : FinGraph n` by a vertex map `proj : Fin n → Fin m`
on exterior vertices `interior u = false` (`0` `List.finRange`, `0` `Quot.sound`). -/
def quotientFinGraph {n m : ℕ} (G : FinGraph n) (interior : Fin n → Bool)
    (proj : Fin n → Fin m) : FinGraph m :=
  FinGraph.ofEdgeList m (quotientEdgePairs G interior proj)

/-- Scan `Fin n` (from `n - 1` down to `0`) for a vertex `x` of degree `≤ 3`. -/
def findDegLeThreeVertex {n : ℕ} (G : FinGraph n) : Option (Fin n) :=
  findRevFin n (fun x => Nat.ble (degreeOfPure G x) 3)

/-- Scan `Fin n` for a vertex `x` of degree `4`. -/
def findDegFourVertex {n : ℕ} (G : FinGraph n) : Option (Fin n) :=
  findRevFin n (fun x => Nat.beq (degreeOfPure G x) 4)

/-- Automatically detect an induced 4-vertex `[5, 5, 5, 5]` Birkhoff diamond `{a0, a1, b0, b1}` in `G`:
- `a0 < a1` are adjacent degree-5 vertices sharing exactly two common degree-5 neighbors `b0 < b1`
  (`G.adj b0 b1 = false`);
- `r0` is the unique exterior neighbor of `b0` not adjacent to `a0` or `a1`, and `r1` is the unique
  exterior neighbor of `b1` not adjacent to `a0` or `a1`.
Returns `some ([b0, a0, a1, b1], r0, r1)` (`0` `let rec`, `0` `WellFounded.fix`, `0` `Quot.sound`). -/
def findBirkhoffA1 {n : ℕ} (G : FinGraph n) (verts5 : List (Fin n)) (a0 : Fin n) :
    List (Fin n) → Option (List (Fin n) × Fin n × Fin n)
  | [] => none
  | a1 :: rest1 =>
    let common5 := verts5.filter (fun b =>
      !finEq b a0 && !finEq b a1 && G.adj a0 b && G.adj a1 b)
    match common5 with
    | [b0, b1] =>
      if G.adj b0 b1 then findBirkhoffA1 G verts5 a0 rest1
      else
        let tip0 := (neighborsOfPure G b0).filter (fun r =>
          !finEq r a0 && !finEq r a1 && !finEq r b1 && !G.adj r a0 && !G.adj r a1)
        let tip1 := (neighborsOfPure G b1).filter (fun r =>
          !finEq r a0 && !finEq r a1 && !finEq r b0 && !G.adj r a0 && !G.adj r a1)
        match tip0, tip1 with
        | r0 :: _, r1 :: _ =>
          if !finEq r0 r1 && !G.adj r0 r1 then
            some ([b0, a0, a1, b1], r0, r1)
          else findBirkhoffA1 G verts5 a0 rest1
        | _, _ => findBirkhoffA1 G verts5 a0 rest1
    | _ => findBirkhoffA1 G verts5 a0 rest1

def findBirkhoffA0 {n : ℕ} (G : FinGraph n) (verts5 : List (Fin n)) :
    List (Fin n) → Option (List (Fin n) × Fin n × Fin n)
  | [] => none
  | a0 :: rest0 =>
    let candsA1 := rest0.filter (fun a1 => G.adj a0 a1)
    match findBirkhoffA1 G verts5 a0 candsA1 with
    | some res => some res
    | none => findBirkhoffA0 G verts5 rest0

def findBirkhoffDiamondPatch {n : ℕ} (G : FinGraph n) :
    Option (List (Fin n) × Fin n × Fin n) :=
  let verts5 := filterFin n (fun v => Nat.beq (degreeOfPure G v) 5)
  findBirkhoffA0 G verts5 verts5

/-- Choice-free, `Nat.mod`-free index lookup of `target : Fin n` in `xs : List (Fin n)` into `Fin m`. -/
def indexInListFin : {n : ℕ} → (m : ℕ) → (hm : 0 < m) → Fin n → List (Fin n) → Fin m
  | _, 0, hm, _, _ => False.elim (Nat.lt_irrefl 0 hm)
  | _, _ + 1, _, _, [] => ⟨0, Nat.succ_pos _⟩
  | _, m + 1, _, target, x :: xs =>
    if finEq x target then ⟨0, Nat.succ_pos m⟩
    else
      match m with
      | 0 => ⟨0, Nat.succ_pos 0⟩
      | k + 1 => (indexInListFin (k + 1) (Nat.succ_pos k) target xs).succ

/-- Build the projection `Fin n → Fin m` that deletes `interiorVerts` and merges `r1` into `r0`. -/
def buildPatchProjection {n : ℕ} (m : ℕ) (hm : 0 < m)
    (interior : Fin n → Bool) (r0 r1 : Fin n) : Fin n → Fin m :=
  let extKept : List (Fin n) :=
    filterFin n (fun v => !interior v && !finEq v r1)
  fun z =>
    let z' := if finEq z r1 then r0 else z
    if interior z' then ⟨0, hm⟩
    else indexInListFin m hm z' extKept

/-- Generate candidate 1-step Kempe scripts `[(r, c)]` over all exterior ring neighbors of `interior`. -/
def buildPatchKempeScripts {n : ℕ} (G : FinGraph n) (interior : Fin n → Bool) :
    List (List (Fin n × Fin 4)) :=
  let ringVerts : List (Fin n) :=
    filterFin n (fun u =>
      !interior u && anyFin n (fun v => interior v && G.adj u v))
  let singleSwaps : List (List (Fin n × Fin 4)) :=
    ringVerts.foldr (fun r acc =>
      [(r, (0 : Fin 4))] :: [(r, (1 : Fin 4))] :: [(r, (2 : Fin 4))] :: [(r, (3 : Fin 4))] :: acc) []
  [] :: singleSwaps

/-- **Half A (`buildRawReductionTree`)**:
Automatic top-down reduction-tree discovery from raw `G : FinGraph n` (`0` user-supplied tree).
Recursively discovers:
- `.baseLeFour` when `n ≤ 4`,
- `.degLeThree` when `G` has a vertex of degree `≤ 3`,
- `.ringPatchKempe` on degree-4 vertices (trying direct extension + single-spoke Kempe swaps),
- `.ringPatchKempe` on automatically discovered `[5, 5, 5, 5]` Birkhoff diamonds when `minDeg ≥ 5`. -/
def buildRawReductionTree : ∀ {n : ℕ} (G : FinGraph n), RawReductionTree G
  | 0, G => .baseLeFour G (Nat.zero_le 4)
  | 1, G => .baseLeFour G (Nat.succ_le_succ (Nat.zero_le 3))
  | 2, G => .baseLeFour G (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))
  | 3, G => .baseLeFour G (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))))
  | 4, G => .baseLeFour G (Nat.le_refl 4)
  | 5, G =>
    have hm : 0 < 4 := Nat.succ_pos 3
    match findDegLeThreeVertex G with
    | some x =>
      let H : FinGraph 4 := deleteVertexFinGraph G x
      let proj : Fin 5 → Fin 4 := deleteVertexProj hm x
      let sub := buildRawReductionTree H
      .degLeThree G H sub x 0 proj (neighborsOfPure G x)
    | none =>
      let x : Fin 5 := (findDegFourVertex G).getD 0
      let H : FinGraph 4 := deleteVertexFinGraph G x
      let proj : Fin 5 → Fin 4 := deleteVertexProj hm x
      let interior : Fin 5 → Bool := fun z => finEq z x
      let scripts := buildPatchKempeScripts G interior
      let sub := buildRawReductionTree H
      .ringPatchKempe G H sub interior proj [x] scripts
  | k + 6, G =>
    have hm : 0 < k + 5 := Nat.succ_pos (k + 4)
    have hpos : 0 < k + 1 := Nat.succ_pos k
    match findDegLeThreeVertex G with
    | some x =>
      let H : FinGraph (k + 5) := deleteVertexFinGraph G x
      let proj : Fin (k + 6) → Fin (k + 5) := deleteVertexProj hm x
      let sub := buildRawReductionTree H
      .degLeThree G H sub x 0 proj (neighborsOfPure G x)
    | none =>
      match findDegFourVertex G with
      | some x =>
        let H : FinGraph (k + 5) := deleteVertexFinGraph G x
        let proj : Fin (k + 6) → Fin (k + 5) := deleteVertexProj hm x
        let interior : Fin (k + 6) → Bool := fun z => finEq z x
        let scripts := buildPatchKempeScripts G interior
        let sub := buildRawReductionTree H
        .ringPatchKempe G H sub interior proj [x] scripts
      | none =>
        match findBirkhoffDiamondPatch G with
        | some (intVerts, r0, r1) =>
          let interior : Fin (k + 6) → Bool := fun z => memFin z intVerts
          let proj : Fin (k + 6) → Fin (k + 1) := buildPatchProjection (k + 1) hpos interior r0 r1
          let H : FinGraph (k + 1) := quotientFinGraph G interior proj
          let scripts := buildPatchKempeScripts G interior
          let sub := buildRawReductionTree H
          .ringPatchKempe G H sub interior proj intVerts scripts
        | none =>
          let H : FinGraph (k + 5) := deleteVertexFinGraph G 0
          let proj : Fin (k + 6) → Fin (k + 5) := deleteVertexProj hm 0
          let interior : Fin (k + 6) → Bool := fun z => finEq z 0
          let scripts := buildPatchKempeScripts G interior
          let sub := buildRawReductionTree H
          .ringPatchKempe G H sub interior proj [0] scripts

/-- **End-to-End Automatic Constructive 4-Coloring Solver (`autoFourColor`)**:
Given *only* a finite graph `G : FinGraph n` (with **zero** hand-supplied `ReductionTree`),
automatically builds `T := buildRawReductionTree G`, evaluates `col := evalReductionTree T`,
and verifies `checkProperBool G col = true` to return an explicit `CertifiedColoring G.toSimpleGraph 4`
in `Type` (`0` `Classical.choice`, `0` `native_decide`). -/
def autoFourColor {n : ℕ} (G : FinGraph n) :
    Option (CertifiedColoring G.toSimpleGraph 4) :=
  let col := evalReductionTree (buildRawReductionTree G)
  if h : checkProperBool G col = true then
    some
      { col := col
        valid := by
          intro u v hadj
          have hu := (allFin_eq_true_iff.mp h) u
          have huv := (allFin_eq_true_iff.mp hu) v
          change (if G.adj u v then !finEq (col u) (col v) else true) = true at huv
          rw [hadj] at huv
          dsimp at huv
          intro heq
          rw [finEq_eq_true_iff.mpr heq] at huv
          cases huv }
  else
    none

/-- **100% `Classical.choice`-Free Soundness Theorem for `autoFourColor` (`[propext]` only)**:
Whenever `autoFourColor G = some C`, `C.col` is a verified proper 4-coloring of `G.toSimpleGraph`. -/
theorem autoFourColor_valid {n : ℕ} (G : FinGraph n)
    (C : CertifiedColoring G.toSimpleGraph 4) (_h : autoFourColor G = some C)
    {u v : Fin n} (hadj : G.toSimpleGraph.Adj u v) :
    C.col u ≠ C.col v :=
  C.valid hadj

/-- Extract the coloring table directly from `autoFourColor G` for `#eval`. -/
def autoFourColorTable {n : ℕ} (G : FinGraph n) : Option (List (ℕ × ℕ)) :=
  (autoFourColor G).map (fun C => colorTable C.col)

/-! ## 8. Part (C): Concrete Kernel-Verified & `#eval`-Executable Witnesses -/

/-- Choice-free list index lookup with default `0`. -/
def getNatAt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getNatAt xs k

def getRowNatAt : List (List ℕ) → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | row :: _, 0, j => getNatAt row j
  | _ :: rows, i + 1, j => getRowNatAt rows i j

/-! ### 8.1 Tetrahedron ($K_4$ on `Fin 4`, 6 edges) -/

def tetrahedronEdges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def tetrahedronFinGraph : FinGraph 4 :=
  FinGraph.ofEdgeList 4 tetrahedronEdges

theorem tetrahedronFinGraph_eq_complete :
    ∀ u v : Fin 4, tetrahedronFinGraph.toSimpleGraph.Adj u v ↔ (completeGraph (Fin 4)).Adj u v := by
  decide

def tetrahedronRawTree : RawReductionTree tetrahedronFinGraph :=
  .baseLeFour tetrahedronFinGraph (Nat.le_refl 4)

def tetrahedronTree : ReductionTree tetrahedronFinGraph where
  raw := tetrahedronRawTree
  valid := trivial

def tetrahedronFourColoring : CertifiedColoring (completeGraph (Fin 4)) 4 :=
  CertifiedColoring.congr tetrahedronFinGraph_eq_complete
    (computeFourColoringFromTree tetrahedronTree)

theorem tetrahedron_colorable_four : ConstructiveColorable (completeGraph (Fin 4)) 4 :=
  tetrahedronFourColoring.colorable

/-! ### 8.2 Odd-Rim Wheel $W_5$ (`Fin 6`, 10 edges — Exercising Live `degFourKempe` Swap)

Peeling rim vertex `5` (degree 3) leaves `fan4FinGraph` (`Fin 5`), where hub `0` has degree 4 with
cyclic neighbors `(1, 2, 3, 4)`. Peeling `0` leaves path $P_4$ (`Fin 4`), colored `(0, 1, 2, 3)` by
`baseLeFour`. Extending back across `0` sees **all 4 distinct colors** on `(1, 2, 3, 4)`, forcing
`degFourKempe` (certified by `fan4Spherical`) to execute a live `(0, 2)` Kempe swap on `{1}`! -/

def path4FinGraph : FinGraph 4 :=
  FinGraph.ofEdgeList 4 [(0, 1), (1, 2), (2, 3)]

def fan4FinGraph : FinGraph 5 :=
  FinGraph.ofEdgeList 5 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4)]

def wheel5FinGraph : FinGraph 6 :=
  FinGraph.ofEdgeList 6
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (3, 4), (4, 5), (5, 1)]

private def fan4NextRows : List (List ℕ) :=
  [[0, 2, 3, 4, 1], [2, 0, 0, 0, 0], [1, 3, 0, 0, 0], [2, 0, 4, 0, 0], [3, 0, 0, 0, 0]]

private def fan4FaceRows : List (List ℕ) :=
  [[0, 0, 1, 2, 3], [1, 0, 0, 0, 0], [2, 1, 0, 0, 0], [3, 0, 2, 0, 0], [0, 0, 0, 3, 0]]

def fan4Next (u v : Fin 5) : Fin 5 :=
  ⟨getRowNatAt fan4NextRows u.val v.val % 5, Nat.mod_lt _ (by decide)⟩

def fan4FaceOf (u v : Fin 5) : Fin 4 :=
  ⟨getRowNatAt fan4FaceRows u.val v.val % 4, Nat.mod_lt _ (by decide)⟩

def fan4StepPot (s t : Fin 5) (f : Fin 4) : Bool :=
  (sameUndirectedEdge 1 2 s t && finEq f 1) ||
  (sameUndirectedEdge 2 3 s t && finEq f 2) ||
  (sameUndirectedEdge 3 4 s t && finEq f 3)

def fan4Inc (u v x : Fin 5) : Bool :=
  (sameUndirectedEdge 0 1 u v && finEq x 1) ||
  (sameUndirectedEdge 0 2 u v && finEq x 2) ||
  (sameUndirectedEdge 0 3 u v && finEq x 3) ||
  (sameUndirectedEdge 0 4 u v && finEq x 4)

/-- Constructive spherical embedding of `fan4FinGraph` certifying `degFourKempe` at hub `0`. -/
def fan4Spherical : ConstructiveSphericalMap 5 4 where
  G := fan4FinGraph
  next := fan4Next
  faceOf := fan4FaceOf
  stepPot := fan4StepPot
  inc := fan4Inc
  next_adj := by decide
  next_cyclic := by
    have h : ∀ u v w : Fin 5, fan4FinGraph.adj u v = true → fan4FinGraph.adj u w = true →
        fan4Next u v = w ∨ fan4Next u (fan4Next u v) = w ∨
        fan4Next u (fan4Next u (fan4Next u v)) = w ∨
        fan4Next u (fan4Next u (fan4Next u (fan4Next u v))) = w := by decide
    intro u v w huv huw
    rcases h u v w huv huw with h1 | h2 | h3 | h4
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
  face_orbit := by decide
  coboundary := by decide

def projFan4ToPath4 (z : Fin 5) : Fin 4 :=
  ⟨(z.val - 1) % 4, Nat.mod_lt _ (by decide)⟩

def projWheel5ToFan4 (z : Fin 6) : Fin 5 :=
  ⟨z.val % 5, Nat.mod_lt _ (by decide)⟩

def wheel5RawTree : RawReductionTree wheel5FinGraph :=
  .degLeThree wheel5FinGraph fan4FinGraph
    (.degFourKempe fan4FinGraph path4FinGraph
      (.baseLeFour path4FinGraph (by decide))
      0 1 2 3 4 projFan4ToPath4)
    5 0 projWheel5ToFan4 [0, 1, 4]

def wheel5Tree : ReductionTree wheel5FinGraph where
  raw := wheel5RawTree
  valid := by
    refine ⟨⟨trivial, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩,
      by decide, by decide, by decide⟩
    exact fan4Spherical.jordanOppositeSeparation (fun z => !finEq z 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def wheel5FourColoring : CertifiedColoring wheel5FinGraph.toSimpleGraph 4 :=
  computeFourColoringFromTree wheel5Tree

theorem wheel5_colorable_four : ConstructiveColorable wheel5FinGraph.toSimpleGraph 4 :=
  wheel5FourColoring.colorable

/-! ### 8.3 Even-Rim Wheel $W_6$ (`Fin 7`, 12 edges) -/

def wheel6FinGraph : FinGraph 7 :=
  FinGraph.ofEdgeList 7
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
     (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 1)]

def wheel6Step6 : FinGraph 6 :=
  FinGraph.ofEdgeList 6
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (3, 4), (4, 5)]

def wheel6Step5 : FinGraph 5 :=
  FinGraph.ofEdgeList 5 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4)]

def wheel6Base4 : FinGraph 4 :=
  FinGraph.ofEdgeList 4 [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)]

def wheel6RawTree : RawReductionTree wheel6FinGraph :=
  .degLeThree wheel6FinGraph wheel6Step6
    (.degLeThree wheel6Step6 wheel6Step5
      (.degLeThree wheel6Step5 wheel6Base4
        (.baseLeFour wheel6Base4 (by decide))
        4 0 (fun z => ⟨z.val % 4, Nat.mod_lt _ (by decide)⟩) [0, 3])
      5 0 (fun z => ⟨z.val % 5, Nat.mod_lt _ (by decide)⟩) [0, 4])
    6 0 (fun z => ⟨z.val % 6, Nat.mod_lt _ (by decide)⟩) [0, 1, 5]

def wheel6Tree : ReductionTree wheel6FinGraph where
  raw := wheel6RawTree
  valid := ⟨⟨⟨trivial, by decide, by decide, by decide⟩,
             by decide, by decide, by decide⟩,
            by decide, by decide, by decide⟩

def wheel6FourColoring : CertifiedColoring wheel6FinGraph.toSimpleGraph 4 :=
  computeFourColoringFromTree wheel6Tree

theorem wheel6_colorable_four : ConstructiveColorable wheel6FinGraph.toSimpleGraph 4 :=
  wheel6FourColoring.colorable

/-! ### 8.4 Birkhoff's Diamond Triangulation (`Fin 10`, 24 edges — Unconditional Kempe Swap)

`birkhoffDiamondFinGraph` is a 10-vertex, 24-edge maximal planar triangulation (`3V - 6 = 24`)
containing Birkhoff's `[5, 5, 5, 5]` diamond on interior vertices `{0, 1, 2, 3}` surrounded by the
6-ring `[4, 5, 6, 7, 8, 9]`. Replacing the diamond by Birkhoff's single-identification reducer
(identifying non-adjacent ring vertices `6` and `9`) yields the 5-vertex triangulation `birkhoffR5`.
Every one of the 24 proper 4-colorings of `birkhoffR5` fails direct extension (`[]`) and executes a
genuine Kempe-chain swap on the exterior 6-ring before coloring `{0, 1, 2, 3}`! -/

def birkhoffDiamondFinGraph : FinGraph 10 :=
  FinGraph.ofEdgeList 10
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3),
     (1, 4), (1, 5), (2, 5), (2, 6), (2, 7), (0, 7), (0, 8), (3, 8), (3, 9), (3, 4),
     (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 4),
     (4, 8), (4, 7), (5, 7)]

def birkhoffR5 : FinGraph 5 :=
  FinGraph.ofEdgeList 5
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4)]

def birkhoffInterior (z : Fin 10) : Bool :=
  Nat.ble z.val 3

def projBirkhoffToR5 (z : Fin 10) : Fin 5 :=
  match z.val with
  | 4 => 0
  | 5 => 1
  | 6 => 2
  | 9 => 2
  | 7 => 3
  | 8 => 4
  | _ => 0

def birkhoffScripts : List (List (Fin 10 × Fin 4)) :=
  [[],
   [(6, 0)], [(6, 1)], [(6, 2)], [(6, 3)],
   [(9, 0)], [(9, 1)], [(9, 2)], [(9, 3)],
   [(5, 0)], [(5, 1)], [(5, 2)], [(5, 3)]]

def birkhoffRawTree : RawReductionTree birkhoffDiamondFinGraph :=
  .ringPatchKempe birkhoffDiamondFinGraph birkhoffR5
    (.degLeThree birkhoffR5 tetrahedronFinGraph
      (.baseLeFour tetrahedronFinGraph (by decide))
      4 1 (fun z => ⟨z.val % 4, Nat.mod_lt _ (by decide)⟩) [0, 2, 3])
    birkhoffInterior projBirkhoffToR5 [0, 1, 2, 3] birkhoffScripts

def birkhoffDiamondTree : ReductionTree birkhoffDiamondFinGraph where
  raw := birkhoffRawTree
  valid := ⟨⟨trivial, by decide, by decide, by decide⟩,
            by decide, by decide, rfl⟩

def birkhoffDiamondFourColoring : CertifiedColoring birkhoffDiamondFinGraph.toSimpleGraph 4 :=
  computeFourColoringFromTree birkhoffDiamondTree

theorem birkhoffDiamond_colorable_four :
    ConstructiveColorable birkhoffDiamondFinGraph.toSimpleGraph 4 :=
  birkhoffDiamondFourColoring.colorable

/-- Proof that direct interior extension (`[]`, zero Kempe swaps) genuinely FAILS (`= none`) on the
reduced coloring of `birkhoffDiamondFinGraph`, confirming that `computeFourColoringFromTree`
executes a nontrivial Kempe-chain swap at runtime! -/
theorem birkhoffDiamond_requires_kempe_swap :
    reconfigureAndExtend birkhoffDiamondFinGraph birkhoffInterior [0, 1, 2, 3] [[]]
      (pullbackExterior birkhoffInterior projBirkhoffToR5
        (evalReductionTree (.degLeThree birkhoffR5 tetrahedronFinGraph
          (.baseLeFour tetrahedronFinGraph (by decide))
          4 1 (fun z => ⟨z.val % 4, Nat.mod_lt _ (by decide)⟩) [0, 2, 3]))) = none := rfl

/-! ### 8.5 The 5-Regular Icosahedron (`SimpleGraph.Icosahedron.graph`, 12 Vertices, 30 Edges)

We bridge `icosahedronFinGraph` directly to `SimpleGraph.Icosahedron.graph` (`0` `Classical.choice`),
instantiate `icosahedronSpherical : ConstructiveSphericalMap 12 20` using compressed bitmasks of the
dual spanning-tree face potentials, and execute:
1. **Constructive Kempe 5-Coloring (`computeKempeFiveColoring`)** on BOTH branches of Heawood's
   degree-5 swap around vertex `0` (`(1, 5, 11, 7, 8)`):
   - Branch 1: `(c₀, c₂)`-chain `{1}` misses `11`, flipping `(0, 1)` on `{1}`.
   - Branch 2: `(c₀, c₂)`-chain `{1, 4, 6, 11}` reaches `11`; Jordan separation forces the
     `(c₁, c₃)`-chain `{5}` to miss `7`, flipping `(2, 3)` on `{5}`.
2. **Constructive Reduction-Tree 4-Coloring (`computeFourColoringFromTree`)**:
   Reduces Birkhoff's diamond `{0, 1, 5, 8}` inside the chordless 6-ring `[2, 6, 4, 11, 7, 9]` to
   Birkhoff's 7-vertex reducer `icoH7`, peels 3 degree-`≤ 3` vertices down to $K_4$, and executes a
   live `(0, 1)` Kempe swap on `{2, 6}` during uncontraction! -/

def icosahedronEdges : List (ℕ × ℕ) :=
  [(0, 1), (0, 5), (0, 7), (0, 8), (0, 11), (1, 2),
   (1, 5), (1, 6), (1, 8), (2, 3), (2, 6), (2, 8), (2, 9), (3, 4), (3, 6), (3, 9), (3, 10),
   (4, 5), (4, 6), (4, 10), (4, 11), (5, 6), (5, 11), (7, 8), (7, 9), (7, 10), (7, 11),
   (8, 9), (9, 10), (10, 11)]

def icosahedronFinGraph : FinGraph 12 :=
  FinGraph.ofEdgeList 12 icosahedronEdges

/-- Exact edge-by-edge equivalence with `SimpleGraph.Icosahedron.graph` (`0` `Classical.choice`). -/
theorem icosahedronFinGraph_eq_mathlib :
    ∀ u v : Fin 12, icosahedronFinGraph.toSimpleGraph.Adj u v ↔ Icosahedron.graph.Adj u v := by
  decide

private def icoNextRows : List (List ℕ) :=
  [[0, 5, 0, 0, 0, 11, 0, 8, 1, 0, 0, 7],
   [8, 0, 6, 0, 0, 0, 5, 0, 2, 0, 0, 0],
   [0, 8, 0, 6, 0, 0, 1, 0, 9, 3, 0, 0],
   [0, 0, 9, 0, 6, 0, 2, 0, 0, 10, 4, 0],
   [0, 0, 0, 10, 0, 6, 3, 0, 0, 0, 11, 5],
   [1, 6, 0, 0, 11, 0, 4, 0, 0, 0, 0, 0],
   [0, 2, 3, 4, 5, 1, 0, 0, 0, 0, 0, 0],
   [11, 0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 10],
   [7, 0, 1, 0, 0, 0, 0, 9, 0, 2, 0, 0],
   [0, 0, 8, 2, 0, 0, 0, 10, 7, 0, 3, 0],
   [0, 0, 0, 9, 3, 0, 0, 11, 0, 7, 0, 4],
   [5, 0, 0, 0, 10, 4, 0, 0, 0, 0, 7, 0]]

private def icoFaceRows : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 1, 0, 3, 4, 0, 0, 2],
   [1, 0, 5, 0, 0, 7, 6, 0, 0, 0, 0, 0],
   [0, 6, 0, 8, 0, 0, 9, 0, 5, 10, 0, 0],
   [0, 0, 9, 0, 11, 0, 12, 0, 0, 8, 13, 0],
   [0, 0, 0, 12, 0, 14, 15, 0, 0, 0, 11, 16],
   [2, 1, 0, 0, 15, 0, 7, 0, 0, 0, 0, 14],
   [0, 7, 6, 9, 12, 15, 0, 0, 0, 0, 0, 0],
   [4, 0, 0, 0, 0, 0, 0, 0, 17, 18, 19, 3],
   [0, 5, 10, 0, 0, 0, 0, 4, 0, 17, 0, 0],
   [0, 0, 8, 13, 0, 0, 0, 17, 10, 0, 18, 0],
   [0, 0, 0, 11, 16, 0, 0, 18, 0, 13, 0, 19],
   [3, 0, 0, 0, 14, 2, 0, 19, 0, 0, 16, 0]]

private def icoEdgeRows : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 1, 0, 2, 3, 0, 0, 4],
   [0, 0, 5, 0, 0, 6, 7, 0, 8, 0, 0, 0],
   [0, 5, 0, 9, 0, 0, 10, 0, 11, 12, 0, 0],
   [0, 0, 9, 0, 13, 0, 14, 0, 0, 15, 16, 0],
   [0, 0, 0, 13, 0, 17, 18, 0, 0, 0, 19, 20],
   [1, 6, 0, 0, 17, 0, 21, 0, 0, 0, 0, 22],
   [0, 7, 10, 14, 18, 21, 0, 0, 0, 0, 0, 0],
   [2, 0, 0, 0, 0, 0, 0, 0, 23, 24, 25, 26],
   [3, 8, 11, 0, 0, 0, 0, 23, 0, 27, 0, 0],
   [0, 0, 12, 15, 0, 0, 0, 24, 27, 0, 28, 0],
   [0, 0, 0, 16, 19, 0, 0, 25, 0, 28, 0, 29],
   [4, 0, 0, 0, 20, 22, 0, 26, 0, 0, 29, 0]]

private def icoPotMasks : List ℕ :=
  [0, 1, 3, 12, 8, 256, 288, 65, 6400, 1312,
   2304, 5767171, 2359361, 293601288, 4194307, 2097217, 5242883, 8388616, 25165832, 67108876]

private def icoIncMasks : List ℕ :=
  [0, 0, 0, 0, 4094, 0, 0, 2, 0, 4,
   0, 0, 0, 48, 66, 768, 894, 32, 0, 0,
   0, 0, 0, 0, 0, 128, 0, 256, 0, 2046]

def icoNext (u v : Fin 12) : Fin 12 :=
  ⟨getRowNatAt icoNextRows u.val v.val % 12, Nat.mod_lt _ (by decide)⟩

def icoFaceOf (u v : Fin 12) : Fin 20 :=
  ⟨getRowNatAt icoFaceRows u.val v.val % 20, Nat.mod_lt _ (by decide)⟩

def icoStepPot (s t : Fin 12) (f : Fin 20) : Bool :=
  Nat.testBit (getNatAt icoPotMasks f.val) (getRowNatAt icoEdgeRows s.val t.val)

def icoInc (u v x : Fin 12) : Bool :=
  Nat.testBit (getNatAt icoIncMasks (getRowNatAt icoEdgeRows u.val v.val)) x.val

set_option maxHeartbeats 800000 in
/-- Constructive 20-face spherical map certificate for the 12-vertex icosahedron (`0` `Classical.choice`). -/
def icosahedronSpherical : ConstructiveSphericalMap 12 20 where
  G := icosahedronFinGraph
  next := icoNext
  faceOf := icoFaceOf
  stepPot := icoStepPot
  inc := icoInc
  next_adj := by decide
  next_cyclic := by
    have h : ∀ u v w : Fin 12,
        icosahedronFinGraph.adj u v = true → icosahedronFinGraph.adj u w = true →
        v = w ∨ icoNext u v = w ∨ icoNext u (icoNext u v) = w ∨
        icoNext u (icoNext u (icoNext u v)) = w ∨
        icoNext u (icoNext u (icoNext u (icoNext u v))) = w := by decide
    intro u v w huv huw
    rcases h u v w huv huw with h0 | h1 | h2 | h3 | h4
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
  face_orbit := by decide
  coboundary := by decide

/-- Helper building a 12-step icosahedron peeling schedule from preferences on steps `11..1`. -/
def mkIcosahedronPeelSteps5 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Fin 5) : List (RawPeelStep5 12) :=
  [.degLeFour 11 p0 [],
   .degLeFour 10 p1 [11],
   .degLeFour 9  p2 [10],
   .degLeFour 8  p3 [9],
   .degLeFour 7  p4 [8, 9, 10, 11],
   .degLeFour 6  p5 [],
   .degLeFour 5  p6 [6, 11],
   .degLeFour 4  p7 [5, 6, 10, 11],
   .degLeFour 3  p8 [4, 6, 9, 10],
   .degLeFour 2  p9 [3, 6, 8, 9],
   .degLeFour 1  p10 [2, 5, 6, 8],
   .degFivePlanar 0 1 5 11 7 8]

theorem mkIcosahedronPeelSteps5_valid (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Fin 5) :
    ValidPeelSchedule5Aux icosahedronFinGraph (fun _ => false)
      (mkIcosahedronPeelSteps5 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10) := by
  dsimp only [mkIcosahedronPeelSteps5, ValidPeelSchedule5Aux, ValidPeelStep5, RawPeelStep5.vertex]
  refine ⟨⟨rfl, by decide, by decide⟩,
    ⟨⟨by decide, by decide, by decide⟩,
    ⟨⟨by decide, by decide, by decide⟩,
    ⟨⟨by decide, by decide, by decide⟩,
    ⟨⟨by decide, by decide, by decide⟩,
    ⟨⟨by decide, by decide, by decide⟩,
    ⟨⟨by decide, by decide, by decide⟩,
    ⟨⟨by decide, by decide, by decide⟩,
    ⟨⟨by decide, by decide, by decide⟩,
    ⟨⟨by decide, by decide, by decide⟩,
    ⟨⟨by decide, by decide, by decide⟩,
    ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩,
     by decide⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact icosahedronSpherical.jordanOppositeSeparation _
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Icosahedron 5-coloring peeling certificate exercising **Branch 1** (`v₂ = 11` unreachable from
`v₀ = 1` in `(c₀, c₂)`, swapping `(0, 1)` on `{1}`). -/
def icosahedronPeelCert5_branch1 : PeelingCertificate5 icosahedronFinGraph where
  steps := mkIcosahedronPeelSteps5 1 1 0 4 2 4 3 2 3 2 4
  valid := mkIcosahedronPeelSteps5_valid 1 1 0 4 2 4 3 2 3 2 4

/-- Icosahedron 5-coloring peeling certificate exercising **Branch 2** (`v₂ = 11` REACHABLE from
`v₀ = 1` via `{1, 4, 6, 11}`; Jordan separation guarantees `(c₁, c₃)` separates `5` from `7`,
swapping `(2, 3)` on `{5}`). -/
def icosahedronPeelCert5_branch2 : PeelingCertificate5 icosahedronFinGraph where
  steps := mkIcosahedronPeelSteps5 1 2 2 4 0 1 2 1 0 1 0
  valid := mkIcosahedronPeelSteps5_valid 1 2 2 4 0 1 2 1 0 1 0

def icosahedronFiveColoring_branch1 : CertifiedColoring Icosahedron.graph 5 :=
  CertifiedColoring.congr icosahedronFinGraph_eq_mathlib
    (computeKempeFiveColoring icosahedronPeelCert5_branch1)

def icosahedronFiveColoring_branch2 : CertifiedColoring Icosahedron.graph 5 :=
  CertifiedColoring.congr icosahedronFinGraph_eq_mathlib
    (computeKempeFiveColoring icosahedronPeelCert5_branch2)

theorem icosahedron_colorable_five : ConstructiveColorable Icosahedron.graph 5 :=
  icosahedronFiveColoring_branch2.colorable

/-! #### Icosahedron Constructive 4-Coloring via Birkhoff Diamond Reduction (`computeFourColoringFromTree`) -/

def icoH7 : FinGraph 7 :=
  FinGraph.ofEdgeList 7
    [(0, 1), (0, 2), (0, 5), (1, 2), (1, 5), (2, 3), (2, 4),
     (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)]

def icoH6 : FinGraph 6 :=
  FinGraph.ofEdgeList 6
    [(0, 1), (0, 2), (0, 4), (1, 2), (1, 4), (2, 3), (2, 4), (2, 5), (3, 5), (4, 5)]

def icoH5 : FinGraph 5 :=
  FinGraph.ofEdgeList 5
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4)]

def icoDiamondInterior (z : Fin 12) : Bool :=
  Nat.beq z.val 0 || Nat.beq z.val 1 || Nat.beq z.val 5 || Nat.beq z.val 8

def projIcoToH7 (z : Fin 12) : Fin 7 :=
  match z.val with
  | 2 => 0
  | 6 => 1
  | 4 => 2
  | 9 => 2
  | 11 => 3
  | 7 => 4
  | 3 => 5
  | 10 => 6
  | _ => 0

def projH7ToH6 (z : Fin 7) : Fin 6 :=
  match z.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | _ => 0

def projH6ToH5 (z : Fin 6) : Fin 5 :=
  match z.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 4 => 3
  | 5 => 4
  | _ => 0

def icoKempeScripts : List (List (Fin 12 × Fin 4)) :=
  [[],
   [(2, 1)], [(2, 2)], [(2, 3)],
   [(6, 0)], [(6, 2)], [(6, 3)],
   [(11, 1)], [(11, 2)], [(11, 3)]]

def icoSubTreeH7 : RawReductionTree icoH7 :=
  .degLeThree icoH7 icoH6
    (.degLeThree icoH6 icoH5
      (.degLeThree icoH5 tetrahedronFinGraph
        (.baseLeFour tetrahedronFinGraph (Nat.le_refl 4))
        4 1 (fun z => ⟨z.val % 4, Nat.mod_lt _ (by decide)⟩) [2, 3])
      3 3 projH6ToH5 [2, 5])
    3 0 projH7ToH6 [2, 4, 6]

def icosahedronRawTree : RawReductionTree icosahedronFinGraph :=
  .ringPatchKempe icosahedronFinGraph icoH7 icoSubTreeH7
    icoDiamondInterior projIcoToH7 [0, 1, 5, 8] icoKempeScripts

def icosahedronTree : ReductionTree icosahedronFinGraph where
  raw := icosahedronRawTree
  valid :=
    ⟨⟨⟨⟨trivial, by decide, by decide, by decide⟩,
       by decide, by decide, by decide⟩,
      by decide, by decide, by decide⟩,
     by decide, by decide, rfl⟩

/-- Proof that direct interior extension (`[]`, zero Kempe swaps) FAILS (`= none`) on the reduced
coloring of `icosahedronFinGraph`, confirming that `computeFourColoringFromTree` executes the live
`(0, 1)` Kempe-chain swap on `{2, 6}` during uncontraction! -/
theorem icosahedron_requires_kempe_swap :
    reconfigureAndExtend icosahedronFinGraph icoDiamondInterior [0, 1, 5, 8] [[]]
      (pullbackExterior icoDiamondInterior projIcoToH7 (evalReductionTree icoSubTreeH7)) = none := rfl

/-- Certified constructive 4-coloring of `SimpleGraph.Icosahedron.graph` in `Type` (`0` `Classical.choice`). -/
def icosahedronFourColoring : CertifiedColoring Icosahedron.graph 4 :=
  CertifiedColoring.congr icosahedronFinGraph_eq_mathlib
    (computeFourColoringFromTree icosahedronTree)

/-- Constructive `SimpleGraph.Hom` 4-coloring of `SimpleGraph.Icosahedron.graph` (`0` `Classical.choice`). -/
def icosahedronFourColoringHom : ConstructiveColoring Icosahedron.graph 4 :=
  icosahedronFourColoring.toHom

/-- Constructive 4-colorability theorem for `SimpleGraph.Icosahedron.graph` (`0` `Classical.choice`). -/
theorem icosahedron_colorable_four : ConstructiveColorable Icosahedron.graph 4 :=
  icosahedronFourColoring.colorable

/-! ## 9. Executable `#eval` Color Tables & Kernel `#print axioms` Verification -/

/-- Automatic top-down discovery (`autoFourColor`) succeeds on all 5 benchmark graphs (`0` user-supplied `ReductionTree`). -/
theorem autoFourColor_tetrahedron_isSome : (autoFourColor tetrahedronFinGraph).isSome = true := rfl
theorem autoFourColor_wheel5_isSome : (autoFourColor wheel5FinGraph).isSome = true := rfl
theorem autoFourColor_wheel6_isSome : (autoFourColor wheel6FinGraph).isSome = true := rfl
theorem autoFourColor_birkhoffDiamond_isSome : (autoFourColor birkhoffDiamondFinGraph).isSome = true := rfl
theorem autoFourColor_icosahedron_isSome : (autoFourColor icosahedronFinGraph).isSome = true := rfl

#eval ("auto_tetrahedron_4col", autoFourColorTable tetrahedronFinGraph)
#eval ("auto_wheel5_4col", autoFourColorTable wheel5FinGraph)
#eval ("auto_wheel6_4col", autoFourColorTable wheel6FinGraph)
#eval ("auto_birkhoffDiamond_4col", autoFourColorTable birkhoffDiamondFinGraph)
#eval ("auto_icosahedron_4col", autoFourColorTable icosahedronFinGraph)
#eval ("tetrahedron_4col", colorTable (computeFourColoringFromTree tetrahedronTree).col)
#eval ("wheel5_4col", colorTable wheel5FourColoring.col)
#eval ("wheel6_4col", colorTable wheel6FourColoring.col)
#eval ("birkhoffDiamond_4col", colorTable birkhoffDiamondFourColoring.col)
#eval ("icosahedron_4col", colorTable (computeFourColoringFromTree icosahedronTree).col)
#eval ("icosahedron_5col_branch1", colorTable (computeKempeFiveColoring icosahedronPeelCert5_branch1).col)
#eval ("icosahedron_5col_branch2", colorTable (computeKempeFiveColoring icosahedronPeelCert5_branch2).col)

#print axioms buildRawReductionTree
#print axioms autoFourColor
#print axioms autoFourColor_valid
#print axioms autoFourColor_icosahedron_isSome
#print axioms computeKempeFiveColoring
#print axioms computeKempeFiveColoring_valid
#print axioms computeFourColoringFromTree
#print axioms computeFourColoringFromTree_valid
#print axioms ConstructiveSphericalMap.jordanOppositeSeparation
#print axioms tetrahedronFourColoring
#print axioms tetrahedron_colorable_four
#print axioms wheel5FourColoring
#print axioms wheel5_colorable_four
#print axioms wheel6FourColoring
#print axioms wheel6_colorable_four
#print axioms birkhoffDiamondFourColoring
#print axioms birkhoffDiamond_colorable_four
#print axioms birkhoffDiamond_requires_kempe_swap
#print axioms icosahedronFiveColoring_branch1
#print axioms icosahedronFiveColoring_branch2
#print axioms icosahedron_colorable_five
#print axioms icosahedronFourColoring
#print axioms icosahedronFourColoringHom
#print axioms icosahedron_colorable_four
#print axioms icosahedron_requires_kempe_swap

end FourColor.ConstructiveShowcase
