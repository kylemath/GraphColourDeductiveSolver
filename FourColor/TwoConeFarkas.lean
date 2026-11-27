import PlanarSpanFarkas

/-!
# TwoConeFarkas: Sharp Two-Cone Planar Catalan Cone Theorem & Static Zero-Round Farkas Reducibility

This standalone, pure-kernel module establishes the **Two-Cone & Three-Cone Farkas Reducibility**
framework for planar 4-colouring, proving from first principles:

1. **Whole-Graph Kempe Component-Flip Invariance (`thetaGraph_flip_proper`, `thetaGraph_flip_eq`)**:
   For any graph `G` on `Fin n`, proper 4-colouring `c : Fin n → Fin 4`, and Klein-four edge
   difference `θ ∈ {1, 2, 3}`, toggling `x ↦ x ^^^ θ` on any union of connected components of
   `thetaGraph G c θ` preserves properness **and** leaves the spanning subgraph `thetaGraph G c θ`
   100% invariant (`thetaGraph G c' θ = thetaGraph G c θ`).

2. **Exact Bijective Catalan Cone Decomposition (`exteriorCountVec_eq_sum_kempeCubes`,
   `exteriorCountVec_mem_three_catalan_cones`)**:
   For **every** spherical map `M : SphericalMap n` with boundary ring face `R : RingFace M r ρ`
   (`2 ≤ r`) and each `θ ∈ {1, 2, 3}`, the involutive `(ℤ₂)^K` action on boundary-arc `θ`-regions
   (disjoint from `ρ 0`) partitions `V_4`-normalized proper 4-colourings of `M.graph` into exact
   Catalan `θ`-cubes (`KempeCube r θ` from `DCheck.ncm`). Consequently, on `V_4`-quotiented ring
   colourings (`κ 0 = 0`), `exteriorCountVec M.graph ρ 4` simultaneously lies in the intersection
   of non-negative integer Catalan cones:
   ```
   X ∈ Cone_ℕ(K₁) ∩ Cone_ℕ(K₂)   (and symmetrically ∩ Cone_ℕ(K₃))
   ```

3. **Sharp Static Two-Cone Farkas Reducibility (`relative_two_cone_farkas_of_basin`, `w₃ ≡ 0`)**:
   With **zero iterative Kempe rounds**, every 2-cone Kempe basin `InTwoConeBasin r S0 k` (`θ ∈ {1, 2}`)
   compiles in closed form via `twoConeBasinFarkasWeight` into two integer Catalan-cone weights
   `(w₁, w₂)` (`w₃ ≡ 0`, `w₁ + w₂ = -1` outside `S0`), closing **all 633 RSST configurations**
   (`249 D + 384 C`) via `colorable_of_two_cone_basin`. Both basins are the one predicate
   `InAllowedBasin hi` (`hi = 2` allows `θ ∈ {1, 2}`, `hi = 3` allows `θ ∈ {1, 2, 3}`).
   With `m = hi` pairings, `N = 4^r` and `B = (m + 1) N`, a colouring that enters at round `ℓ`
   gets weight `-(m - 1) B^(k - ℓ) - 1` on its winning pairing and `B^(k - ℓ)` on the others.

4. **Pure-Kernel Static Certificates (`by decide +kernel`) & End-to-End Reducibility for
   Birkhoff's Diamond (`cf_0`, `r = 6`) and the Unique 7-Ring (`cf_1`, `r = 7`)**:
   Whereas both `cf_0` and `cf_1` admit 1D ghost vectors obstructing single-subspace nullspace
   certificates (`PlanarSpanFarkas`), both admit exact small-integer static Catalan-cone Farkas
   certificates `(w₁, w₂, -(w₁ + w₂))` verified inside Lean 4's C++ kernel.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero macros.

-/

namespace FourColor.TwoConeFarkas

open SimpleGraph SimpleGraph.SphericalMap
open FourColor.PlanarSpanFarkas
open scoped BigOperators

/-! ## 1. Klein-Four Bitwise Arithmetic & Whole-Graph `thetaGraph` Invariance -/

/-- Klein-four XOR action of `θ : ℕ` on `Fin 4`. -/
def xorFin4 (a : Fin 4) (θ : ℕ) : Fin 4 :=
  ⟨(a.val ^^^ θ) % 4, Nat.mod_lt _ (by decide)⟩

/-- Global `V_4` colour shift `a ↦ a ^^^ b` on `Fin 4`. -/
def v4Shift (b a : Fin 4) : Fin 4 :=
  xorFin4 a b.val

theorem xorFin4_val {a : Fin 4} {θ : ℕ} (hθ : θ < 4) :
    (xorFin4 a θ).val = a.val ^^^ θ := by
  simp [xorFin4, Nat.mod_eq_of_lt (DCheck.R2.xor_lt4 a.val θ a.isLt hθ)]

theorem xorFin4_invol (a : Fin 4) {θ : ℕ} (hθ : θ < 4) :
    xorFin4 (xorFin4 a θ) θ = a := by
  apply Fin.ext
  rw [xorFin4_val hθ, xorFin4_val hθ, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem xorFin4_injective {θ : ℕ} (hθ : θ < 4) :
    Function.Injective (fun a : Fin 4 => xorFin4 a θ) := by
  intro a b hab
  have h := congrArg (fun x => xorFin4 x θ) hab
  rwa [xorFin4_invol a hθ, xorFin4_invol b hθ] at h

theorem xorFin4_ne_self (a : Fin 4) {θ : ℕ} (hθ1 : 1 ≤ θ) (hθ3 : θ ≤ 3) :
    xorFin4 a θ ≠ a := by
  have hcheck : ∀ x : Fin 4, ∀ t, t < 4 → 1 ≤ t → x.val ^^^ t ≠ x.val := by decide
  intro heq
  have hv := congrArg Fin.val heq
  rw [xorFin4_val (by omega)] at hv
  exact hcheck a θ (by omega) hθ1 hv

theorem v4Shift_self (a : Fin 4) : v4Shift a a = 0 := by
  apply Fin.ext
  rw [v4Shift, xorFin4_val a.isLt, Nat.xor_self]
  rfl

theorem v4Shift_injective (b : Fin 4) : Function.Injective (v4Shift b) :=
  xorFin4_injective b.isLt

private theorem xor4_edge_props :
    ∀ a : Fin 4, ∀ b : Fin 4, ∀ θ, θ < 4 →
      ((a.val ^^^ θ) ^^^ (b.val ^^^ θ) = a.val ^^^ b.val) ∧
      (a ≠ b → (a.val ^^^ θ) ^^^ b.val ≠ θ) ∧
      (a ≠ b → a.val ^^^ (b.val ^^^ θ) ≠ θ) := by
  decide

private theorem xor4_double_cond :
    ∀ a : Fin 4, ∀ θ, θ < 4 → ∀ b1 b2 : Bool,
      (if b2 then xorFin4 (if b1 then xorFin4 a θ else a) θ
       else (if b1 then xorFin4 a θ else a)) =
      (if bne b1 b2 then xorFin4 a θ else a) := by
  decide

private theorem trans_xor_inv :
    ∀ a b : Fin 4, ∀ θ, θ < 4 → ∀ f1 f2 : Bool,
      (let a' := (if f1 then xorFin4 a θ else a).val
       let b' := (if f2 then xorFin4 b θ else b).val
       (!Nat.beq (a' ^^^ b') 0 && !Nat.beq (a' ^^^ b') θ) =
       (!Nat.beq (a.val ^^^ b.val) 0 && !Nat.beq (a.val ^^^ b.val) θ)) := by
  decide

private theorem trans_diff_proper_after_flip :
    ∀ a b : Fin 4, ∀ θ, θ < 4 →
      (!Nat.beq (a.val ^^^ b.val) 0 && !Nat.beq (a.val ^^^ b.val) θ) = true →
      ∀ f1 f2 : Bool,
        (if f1 then xorFin4 a θ else a) ≠ (if f2 then xorFin4 b θ else b) := by
  decide

/-- Whole-graph `θ`-Kempe subgraph of `G`: edges whose endpoint colours have bitwise XOR `θ`. -/
def thetaGraph {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 4) (θ : ℕ) :
    SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ (c u).val ^^^ (c v).val = θ
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Nat.xor_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem thetaGraph_le {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 4) (θ : ℕ) :
    thetaGraph G c θ ≤ G :=
  fun _ _ h => h.1

/-- A Boolean vertex subset `S : Fin n → Bool` is closed under `thetaGraph`-components if
`S` is constant across every edge of `thetaGraph G c θ`. -/
def ThetaCompClosed {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 4) (θ : ℕ)
    (S : Fin n → Bool) : Prop :=
  ∀ u v : Fin n, (thetaGraph G c θ).Adj u v → S u = S v

/-- Vertex-wise Kempe flip of `c` by `θ` on `S`. -/
def flipOnSet {n : ℕ} (c : Fin n → Fin 4) (θ : ℕ) (S : Fin n → Bool) (v : Fin n) : Fin 4 :=
  if S v then xorFin4 (c v) θ else c v

/-- **Kempe Component-Flip Properness**: Toggling `x ↦ x ^^^ θ` on any union of connected
components of `thetaGraph G c θ` preserves properness of `c` on `G`. -/
theorem thetaGraph_flip_proper {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Fin 4}
    {θ : ℕ} (hθ : θ < 4) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {S : Fin n → Bool} (hS : ThetaCompClosed G c θ S) :
    ∀ u v, G.Adj u v → flipOnSet c θ S u ≠ flipOnSet c θ S v := by
  intro u v huv heq
  unfold flipOnSet at heq
  cases hSu : S u <;> cases hSv : S v <;>
    simp only [hSu, hSv, Bool.false_eq_true, ↓reduceIte] at heq
  · exact hc u v huv heq
  · have hxor : (c u).val ^^^ (c v).val = θ := by
      have hchk : ∀ a b : Fin 4, ∀ t, t < 4 → a = xorFin4 b t → a.val ^^^ b.val = t := by decide
      exact hchk (c u) (c v) θ hθ heq
    have hEq := hS u v ⟨huv, hxor⟩
    rw [hSu, hSv] at hEq
    cases hEq
  · have hxor : (c u).val ^^^ (c v).val = θ := by
      have hchk : ∀ a b : Fin 4, ∀ t, t < 4 → xorFin4 a t = b → a.val ^^^ b.val = t := by decide
      exact hchk (c u) (c v) θ hθ heq
    have hEq := hS u v ⟨huv, hxor⟩
    rw [hSu, hSv] at hEq
    cases hEq
  · exact hc u v huv (xorFin4_injective hθ heq)

/-- **Exact `thetaGraph` Invariance**: Toggling `x ↦ x ^^^ θ` on any union of connected components
of `thetaGraph G c θ` leaves the entire `θ`-subgraph `thetaGraph G c θ` 100% unchanged. -/
theorem thetaGraph_flip_eq {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Fin 4}
    {θ : ℕ} (hθ : θ < 4) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {S : Fin n → Bool} (hS : ThetaCompClosed G c θ S) :
    thetaGraph G (flipOnSet c θ S) θ = thetaGraph G c θ := by
  ext u v
  simp only [thetaGraph]
  constructor
  · rintro ⟨huv, hxor⟩
    refine ⟨huv, ?_⟩
    have hne := hc u v huv
    have hp := xor4_edge_props (c u) (c v) θ hθ
    unfold flipOnSet at hxor
    cases hSu : S u <;> cases hSv : S v <;>
      simp only [hSu, hSv, Bool.false_eq_true, ↓reduceIte] at hxor
    · exact hxor
    · rw [xorFin4_val hθ] at hxor
      exact absurd hxor (hp.2.2 hne)
    · rw [xorFin4_val hθ] at hxor
      exact absurd hxor (hp.2.1 hne)
    · rw [xorFin4_val hθ, xorFin4_val hθ, hp.1] at hxor
      exact hxor
  · rintro ⟨huv, hxor⟩
    refine ⟨huv, ?_⟩
    have hSuv := hS u v ⟨huv, hxor⟩
    have hp := xor4_edge_props (c u) (c v) θ hθ
    unfold flipOnSet
    rw [hSuv]
    cases S v
    · exact hxor
    · simp only [↓reduceIte, xorFin4_val hθ, hp.1]
      exact hxor

/-! ## 2. Catalan `θ`-Cubes on `V_4`-Quotiented Proper Ring Colourings (`KempeCube r θ`) -/

/-- Reads bit `g - 1` of mask `s` for positive region labels `g > 0`, and `false` for `g = 0`. -/
def regBit (s g : ℕ) : Bool :=
  !Nat.beq g 0 && s.testBit (g - 1)

/-- Relative region flip bit: toggles region `g` relative to the root region `g0` of `ρ 0`,
guaranteeing `selRegB g0 s g0 = false` so `κ 0 = 0` is preserved identically. -/
def selRegB (g0 s g : ℕ) : Bool :=
  bne (regBit s g) (regBit s g0)

@[simp] theorem selRegB_self (g0 s : ℕ) : selRegB g0 s g0 = false := by
  unfold selRegB; simp

@[simp] theorem regBit_zero (g : ℕ) : regBit 0 g = false := by
  unfold regBit; simp

@[simp] theorem regBit_at_zero (s : ℕ) : regBit s 0 = false := rfl

@[simp] theorem selRegB_zero (g0 g : ℕ) : selRegB g0 0 g = false := by
  unfold selRegB; simp

theorem regBit_xor (s1 s2 g : ℕ) :
    regBit (s1 ^^^ s2) g = bne (regBit s1 g) (regBit s2 g) := by
  unfold regBit
  cases Nat.beq g 0 <;> simp [Nat.testBit_xor]

theorem selRegB_xor (g0 s1 s2 g : ℕ) :
    selRegB g0 (s1 ^^^ s2) g = bne (selRegB g0 s1 g) (selRegB g0 s2 g) := by
  unfold selRegB
  rw [regBit_xor, regBit_xor]
  cases regBit s1 g <;> cases regBit s2 g <;> cases regBit s1 g0 <;> cases regBit s2 g0 <;> rfl

/-- List of `θ`-transition positions along a ring colouring `col : List (Fin 4)`. -/
def listTransitions (r θ : ℕ) (col : List (Fin 4)) : List ℕ :=
  (List.range r).filter fun v =>
    let x := (col.getD v 0).val ^^^ (col.getD ((v + 1) % r) 0).val
    !Nat.beq x 0 && !Nat.beq x θ

/-- Arc index of ring position `v` relative to transition list `T`. -/
def listArcOf (T : List ℕ) (v : ℕ) : ℕ :=
  ((T.filter (· < v)).length + T.length - 1) % T.length

/-- List-level `s`-th corner of the Catalan `θ`-cube determined by `(col, T, lab)`. -/
def listCubeCorner (r θ : ℕ) (col : List (Fin 4)) (T : List ℕ) (lab : List ℕ) (s : ℕ) :
    List (Fin 4) :=
  if Nat.beq T.length 0 then
    col
  else
    let g0 := lab.getD (listArcOf T 0) 0
    (List.range r).map fun v =>
      let gv := lab.getD (listArcOf T v) 0
      if selRegB g0 s gv then xorFin4 (col.getD v 0) θ else col.getD v 0

/-- Function-level `s`-th corner of the Catalan `θ`-cube determined by `(κ, M_cat)`. -/
def cubeCorner {r : ℕ} (κ : Fin r → Fin 4) (θ : ℕ) (M_cat : List (ℕ × ℕ)) (s : ℕ) :
    Fin r → Fin 4 :=
  let T := listTransitions r θ (List.ofFn κ)
  if Nat.beq T.length 0 then
    κ
  else
    let lab := (DCheck.arcRegions T.length M_cat).toList
    let g0 := lab.getD (listArcOf T 0) 0
    fun i =>
      let gi := lab.getD (listArcOf T i.val) 0
      if selRegB g0 s gi then xorFin4 (κ i) θ else κ i

/-- A proper ring colouring normalized at position `0` (`V_4` orbit representative). -/
def V4ProperRingCol (r : ℕ) (κ : Fin r → Fin 4) : Prop :=
  ProperRingColoring r 4 κ ∧ ∀ h : 0 < r, κ ⟨0, h⟩ = 0

section CubeProperties
attribute [local instance] Classical.propDecidable

private theorem nat_beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true :=
  Nat.beq_eq.mpr h

private theorem nat_beq_of_true {a b : ℕ} (h : Nat.beq a b = true) : a = b :=
  Nat.beq_eq.mp h

private theorem nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.beq_eq.mp hb) h

private theorem getD_eq_getElem_local {α : Type} (xs : List α) (dflt : α) {i : ℕ}
    (hi : i < xs.length) : xs.getD i dflt = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ tl ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [List.length_cons] at hi
      exact ih (by omega)

private theorem getD_ofFn {α : Type} {r : ℕ} (f : Fin r → α) (dflt : α) {v : ℕ} (hv : v < r) :
    (List.ofFn f).getD v dflt = f ⟨v, hv⟩ := by
  rw [getD_eq_getElem_local _ dflt (by rw [List.length_ofFn]; exact hv), List.getElem_ofFn]

/-- Periodic `ℕ → ℕ` colour sequence induced by `κ : Fin r → Fin 4`. -/
def ringNatSeq {r : ℕ} (κ : Fin r → Fin 4) (t : ℕ) : ℕ :=
  if h : 0 < r then (κ ⟨t % r, Nat.mod_lt _ h⟩).val else 0

theorem ringNatSeq_lt {r : ℕ} (κ : Fin r → Fin 4) (t : ℕ) : ringNatSeq κ t < 4 := by
  unfold ringNatSeq
  split_ifs with h
  · exact (κ _).isLt
  · decide

theorem ringNatSeq_eq_val {r : ℕ} (κ : Fin r → Fin 4) {v : ℕ} (hv : v < r) :
    ringNatSeq κ v = (κ ⟨v, hv⟩).val := by
  have hr : 0 < r := by omega
  unfold ringNatSeq
  rw [dite_eq_left hr]
  congr 2
  exact Fin.ext (Nat.mod_eq_of_lt hv)

/-- Identification of `listTransitions` with `DCheck.R2.TL`. -/
theorem listTransitions_ofFn_eq_TL {r θ : ℕ} (κ : Fin r → Fin 4) :
    listTransitions r θ (List.ofFn κ) = DCheck.R2.TL r θ (ringNatSeq κ) := by
  unfold listTransitions DCheck.R2.TL
  apply List.filter_congr
  intro v hv
  have hvr : v < r := List.mem_range.mp hv
  have hv1 : (v + 1) % r < r := Nat.mod_lt _ (by omega)
  rw [getD_ofFn κ 0 hvr, getD_ofFn κ 0 hv1]
  unfold DCheck.R2.tPred
  rw [DCheck.R2.col_code _ (ringNatSeq_lt κ) r v hvr,
    DCheck.R2.col_code _ (ringNatSeq_lt κ) r ((v + 1) % r) hv1,
    ringNatSeq_eq_val κ hvr, ringNatSeq_eq_val κ hv1]
  have hb : ∀ x t : ℕ, (!Nat.beq x 0 && !Nat.beq x t) = (x != 0 && x != t) := by
    intro x t
    by_cases h0 : x = 0 <;> by_cases ht : x = t <;>
      simp [h0, ht, nat_beq_false]
  exact hb _ _

/-- Identification of `listArcOf` with `DCheck.arcOf`. -/
theorem listArcOf_eq_arcOf {r θ : ℕ} (f : ℕ → ℕ) (v : ℕ) :
    listArcOf (DCheck.R2.TL r θ f) v =
      DCheck.arcOf (DCheck.transitions r (DCheck.R2.code f r) θ) v := by
  rw [DCheck.R2.arcOf_eq]
  unfold listArcOf DCheck.R2.cntL
  rw [List.countP_eq_length_filter]

/-- `listTransitions` is invariant under arbitrary vertex-wise `θ`-flips. -/
theorem listTransitions_flip_eq {r θ : ℕ} (hθ : θ < 4) (κ : Fin r → Fin 4) (flips : Fin r → Bool) :
    listTransitions r θ (List.ofFn (fun i => if flips i then xorFin4 (κ i) θ else κ i)) =
      listTransitions r θ (List.ofFn κ) := by
  unfold listTransitions
  apply List.filter_congr
  intro v hv
  have hvr : v < r := List.mem_range.mp hv
  have hv1 : (v + 1) % r < r := Nat.mod_lt _ (by omega)
  rw [getD_ofFn _ 0 hvr, getD_ofFn _ 0 hv1, getD_ofFn κ 0 hvr, getD_ofFn κ 0 hv1]
  exact trans_xor_inv (κ ⟨v, hvr⟩) (κ ⟨(v + 1) % r, hv1⟩) θ hθ (flips ⟨v, hvr⟩) (flips ⟨(v + 1) % r, hv1⟩)

theorem listTransitions_cubeCorner {r θ : ℕ} (hθ : θ < 4) (κ : Fin r → Fin 4)
    (M_cat : List (ℕ × ℕ)) (s : ℕ) :
    listTransitions r θ (List.ofFn (cubeCorner κ θ M_cat s)) =
      listTransitions r θ (List.ofFn κ) := by
  unfold cubeCorner
  dsimp only
  split_ifs with h0
  · rfl
  · exact listTransitions_flip_eq hθ κ _

theorem ofFn_cubeCorner_eq_listCubeCorner {r θ : ℕ} (κ : Fin r → Fin 4)
    (M_cat : List (ℕ × ℕ)) (s : ℕ) :
    List.ofFn (cubeCorner κ θ M_cat s) =
      let T := listTransitions r θ (List.ofFn κ)
      listCubeCorner r θ (List.ofFn κ) T (DCheck.arcRegions T.length M_cat).toList s := by
  unfold cubeCorner listCubeCorner
  dsimp only
  split_ifs with h0
  · rfl
  · apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi1
      rw [List.getElem_ofFn, List.getElem_map, List.getElem_range, getD_ofFn κ 0 hi1]

@[simp] theorem cubeCorner_zero {r : ℕ} (κ : Fin r → Fin 4) (θ : ℕ) (M_cat : List (ℕ × ℕ)) :
    cubeCorner κ θ M_cat 0 = κ := by
  funext i
  unfold cubeCorner
  dsimp only
  split_ifs <;> simp

private theorem cubeCorner_apply {r : ℕ} (κ : Fin r → Fin 4) (θ : ℕ) (M_cat : List (ℕ × ℕ))
    (s : ℕ) (i : Fin r) :
    cubeCorner κ θ M_cat s i =
      let T := listTransitions r θ (List.ofFn κ)
      if Nat.beq T.length 0 then κ i
      else
        let lab := (DCheck.arcRegions T.length M_cat).toList
        if selRegB (lab.getD (listArcOf T 0) 0) s (lab.getD (listArcOf T i.val) 0) then
          xorFin4 (κ i) θ
        else κ i := by
  unfold cubeCorner
  dsimp only
  by_cases h0 : Nat.beq (listTransitions r θ (List.ofFn κ)).length 0 = true
  · simp only [h0, ↓reduceIte]
  · have hf0 : Nat.beq (listTransitions r θ (List.ofFn κ)).length 0 = false :=
      Bool.eq_false_iff.mpr h0
    simp only [hf0, Bool.false_eq_true, ↓reduceIte]

theorem cubeCorner_cubeCorner {r θ : ℕ} (hθ : θ < 4) (κ : Fin r → Fin 4)
    (M_cat : List (ℕ × ℕ)) (s1 s2 : ℕ) :
    cubeCorner (cubeCorner κ θ M_cat s1) θ M_cat s2 =
      cubeCorner κ θ M_cat (s1 ^^^ s2) := by
  have hT := listTransitions_cubeCorner hθ κ M_cat s1
  funext i
  rw [cubeCorner_apply (cubeCorner κ θ M_cat s1) θ M_cat s2 i,
    cubeCorner_apply κ θ M_cat (s1 ^^^ s2) i]
  dsimp only
  rw [hT]
  rw [cubeCorner_apply κ θ M_cat s1 i]
  dsimp only
  by_cases h0 : Nat.beq (listTransitions r θ (List.ofFn κ)).length 0 = true
  · simp only [h0, ↓reduceIte]
  · have hf0 : Nat.beq (listTransitions r θ (List.ofFn κ)).length 0 = false :=
      Bool.eq_false_iff.mpr h0
    simp only [hf0, Bool.false_eq_true, ↓reduceIte, selRegB_xor]
    exact xor4_double_cond (κ i) θ hθ _ _

theorem cubeCorner_at_zero {r : ℕ} (κ : Fin r → Fin 4) (θ : ℕ) (M_cat : List (ℕ × ℕ))
    (s : ℕ) (hr0 : 0 < r) :
    cubeCorner κ θ M_cat s ⟨0, hr0⟩ = κ ⟨0, hr0⟩ := by
  unfold cubeCorner
  dsimp only
  split_ifs <;> simp

theorem cubeCorner_proper {r θ : ℕ} (hθ : θ < 4) {κ : Fin r → Fin 4}
    (hprop : ProperRingColoring r 4 κ) (M_cat : List (ℕ × ℕ)) (s : ℕ) :
    ProperRingColoring r 4 (cubeCorner κ θ M_cat s) := by
  intro i
  unfold cubeCorner
  dsimp only
  split_ifs with h0
  · exact hprop i
  · have hpos_r : 0 < r := Fin.pos i
    set T := listTransitions r θ (List.ofFn κ) with hTdef
    have hTlen : T.length ≠ 0 := fun h => h0 (nat_beq_true h)
    let i' : Fin r := ⟨(i.val + 1) % r, Nat.mod_lt _ hpos_r⟩
    dsimp only
    by_cases hmem : i.val ∈ T
    · have hfilt : (!Nat.beq ((κ i).val ^^^ (κ i').val) 0 &&
          !Nat.beq ((κ i).val ^^^ (κ i').val) θ) = true := by
        rw [hTdef] at hmem
        unfold listTransitions at hmem
        rw [List.mem_filter] at hmem
        have h2 := hmem.2
        rwa [getD_ofFn κ 0 i.isLt, getD_ofFn κ 0 i'.isLt] at h2
      exact trans_diff_proper_after_flip (κ i) (κ i') θ hθ hfilt _ _
    · have harc : listArcOf T i.val = listArcOf T i'.val := by
        rw [hTdef, listTransitions_ofFn_eq_TL κ] at hmem hTlen ⊢
        let L := DCheck.R2.TL r θ (ringNatSeq κ)
        have hnd := DCheck.R2.TL_nodup r θ (ringNatSeq κ)
        have hsucc := DCheck.R2.cntL_succ L hnd i.val
        dsimp only [L] at hsucc
        simp only [hmem, ↓reduceIte, Nat.add_zero] at hsucc
        unfold listArcOf
        have hcnt_eq : ∀ w, (L.filter (· < w)).length = DCheck.R2.cntL L w := by
          intro w; unfold DCheck.R2.cntL; rw [List.countP_eq_length_filter]
        rw [hcnt_eq, hcnt_eq]
        by_cases hi1 : i.val + 1 < r
        · have hmod : i'.val = i.val + 1 := Nat.mod_eq_of_lt hi1
          rw [hmod, hsucc]
        · have hi_last : i.val + 1 = r := by omega
          have hmod0 : i'.val = 0 := by show (i.val + 1) % r = 0; rw [hi_last, Nat.mod_self]
          have hcnt_r : DCheck.R2.cntL (DCheck.R2.TL r θ (ringNatSeq κ)) i.val =
              (DCheck.R2.TL r θ (ringNatSeq κ)).length := by
            rw [hi_last, DCheck.R2.cntL_TL_r] at hsucc
            exact hsucc.symm
          have hcnt_0 : DCheck.R2.cntL (DCheck.R2.TL r θ (ringNatSeq κ)) 0 = 0 := by
            simp [DCheck.R2.cntL]
          dsimp only [L]
          rw [hmod0, hcnt_r, hcnt_0]
          rw [show (DCheck.R2.TL r θ (ringNatSeq κ)).length +
              (DCheck.R2.TL r θ (ringNatSeq κ)).length - 1 =
              ((DCheck.R2.TL r θ (ringNatSeq κ)).length - 1) +
              (DCheck.R2.TL r θ (ringNatSeq κ)).length by omega,
            Nat.add_mod_right,
            show 0 + (DCheck.R2.TL r θ (ringNatSeq κ)).length - 1 =
              (DCheck.R2.TL r θ (ringNatSeq κ)).length - 1 by omega]
      change (if selRegB _ s ((DCheck.arcRegions T.length M_cat).toList.getD (listArcOf T i.val) 0)
          then xorFin4 (κ i) θ else κ i) ≠
        (if selRegB _ s ((DCheck.arcRegions T.length M_cat).toList.getD (listArcOf T i'.val) 0)
          then xorFin4 (κ i') θ else κ i')
      rw [harc]
      cases selRegB _ s _
      · exact hprop i
      · intro heq
        exact hprop i (xorFin4_injective hθ heq)

theorem cubeCorner_v4Proper {r θ : ℕ} (hθ : θ < 4) {κ : Fin r → Fin 4}
    (hκ : V4ProperRingCol r κ) (M_cat : List (ℕ × ℕ)) (s : ℕ) :
    V4ProperRingCol r (cubeCorner κ θ M_cat s) :=
  ⟨cubeCorner_proper hθ hκ.1 M_cat s, fun h0 => (cubeCorner_at_zero κ θ M_cat s h0).trans (hκ.2 h0)⟩

/-! ### Face-Representative Distinctness & Injectivity of `cubeCorner` -/

private theorem faceReps_mem_lt (M_cat : List (ℕ × ℕ)) :
    ∀ m x, x ∈ DCheck.faceReps M_cat m → x < m
  | 0, _, hx => by simp [DCheck.faceReps] at hx
  | k + 1, x, hx => by
    simp only [DCheck.faceReps] at hx
    split at hx
    · exact Nat.lt_succ_of_lt (faceReps_mem_lt M_cat k x hx)
    · rcases List.mem_append.mp hx with h1 | h2
      · exact Nat.lt_succ_of_lt (faceReps_mem_lt M_cat k x h1)
      · simp only [List.mem_singleton] at h2
        omega

private theorem faceReps_pairwise_diff (M_cat : List (ℕ × ℕ)) :
    ∀ m, (DCheck.faceReps M_cat m).Pairwise (fun a b => DCheck.sameFaceArcB M_cat a b = false)
  | 0 => by simp [DCheck.faceReps]
  | k + 1 => by
    simp only [DCheck.faceReps]
    split
    · exact faceReps_pairwise_diff M_cat k
    · rename_i hnone
      rw [List.pairwise_append]
      refine ⟨faceReps_pairwise_diff M_cat k, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      have hbk : b = k := List.mem_singleton.mp hb
      rw [hbk]
      cases hb_eq : DCheck.sameFaceArcB M_cat a k with
      | false => rfl
      | true =>
        exfalso
        exact hnone (List.any_eq_true.mpr ⟨a, ha, hb_eq⟩)

private theorem sameFaceArcB_refl_local (M_cat : List (ℕ × ℕ)) (j : ℕ) :
    DCheck.sameFaceArcB M_cat j j = true := by
  rw [DCheck.R1.sameFaceB_iff]
  exact fun _ _ _ => Iff.rfl

private theorem faceIdx_getElem_of_pairwise (M_cat : List (ℕ × ℕ)) :
    ∀ (rs : List ℕ), rs.Pairwise (fun a b => DCheck.sameFaceArcB M_cat a b = false) →
      ∀ (g : ℕ) (hg : g < rs.length), DCheck.faceIdx M_cat rs[g] rs = g
  | [], _, g, hg => by simp at hg
  | r :: tl, hpw, g, hg => by
    rw [List.pairwise_cons] at hpw
    cases g with
    | zero =>
      simp [DCheck.faceIdx, sameFaceArcB_refl_local]
    | succ g' =>
      simp only [List.length_cons] at hg
      have hg' : g' < tl.length := by omega
      have hmem : tl[g'] ∈ tl := List.getElem_mem hg'
      have hfalse : DCheck.sameFaceArcB M_cat r tl[g'] = false := hpw.1 _ hmem
      simp [DCheck.faceIdx, hfalse, faceIdx_getElem_of_pairwise M_cat tl hpw.2 g' hg']

private theorem faceReps_pos_succ (M_cat : List (ℕ × ℕ)) :
    ∀ k, 1 ≤ (DCheck.faceReps M_cat (k + 1)).length
  | 0 => by simp [DCheck.faceReps]
  | k + 1 => by
    have ih := faceReps_pos_succ M_cat k
    rw [DCheck.faceReps]
    split
    · exact ih
    · rw [List.length_append, List.length_singleton]; omega

private theorem faceReps_nonempty_of_pos (M_cat : List (ℕ × ℕ)) {m : ℕ} (hm : 0 < m) :
    1 ≤ (DCheck.faceReps M_cat m).length := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact faceReps_pos_succ M_cat k

private theorem arcRegions_toList_getD (m : ℕ) (M_cat : List (ℕ × ℕ)) {j : ℕ} (hj : j < m) :
    (DCheck.arcRegions m M_cat).toList.getD j 0 = DCheck.faceIdx M_cat j (DCheck.faceReps M_cat m) := by
  have hlen : (DCheck.arcRegions m M_cat).toList.length = m := by
    simp [DCheck.arcRegions]
  rw [getD_eq_getElem_local _ 0 (by omega)]
  simp [DCheck.arcRegions]

private theorem selRegB_zero_right_eq {g0 s1 s2 : ℕ}
    (h : selRegB g0 s1 0 = selRegB g0 s2 0) : regBit s1 g0 = regBit s2 g0 := by
  unfold selRegB at h
  rw [regBit_at_zero, regBit_at_zero] at h
  generalize regBit s1 g0 = y1, regBit s2 g0 = y2 at h
  cases y1 <;> cases y2 <;> first | rfl | cases h

private theorem testBit_eq_of_selRegB_succ {g0 s1 s2 b : ℕ}
    (hg0 : regBit s1 g0 = regBit s2 g0)
    (hb : selRegB g0 s1 (b + 1) = selRegB g0 s2 (b + 1)) :
    s1.testBit b = s2.testBit b := by
  unfold selRegB at hb
  rw [hg0] at hb
  have hrb : regBit s1 (b + 1) = regBit s2 (b + 1) := by
    generalize regBit s1 (b + 1) = x1, regBit s2 (b + 1) = x2, regBit s2 g0 = y at hb
    cases x1 <;> cases x2 <;> cases y <;> first | rfl | cases hb
  unfold regBit at hrb
  rw [nat_beq_false (by omega)] at hrb
  simpa using hrb

/-- **Injectivity of Catalan Cube Corners (`cubeCorner_injective`)**:
For any `κ : Fin r → Fin 4`, `1 ≤ θ ≤ 3`, and `M_cat : List (ℕ × ℕ)`, the `2^K` masks
`s < 2^K` (`K = (faceReps M_cat T.length).length - 1`) yield pairwise distinct boundary colourings. -/
theorem cubeCorner_injective {r θ : ℕ} (hθ1 : 1 ≤ θ) (hθ3 : θ ≤ 3)
    (κ : Fin r → Fin 4) (M_cat : List (ℕ × ℕ)) :
    let T := listTransitions r θ (List.ofFn κ)
    let K := (DCheck.faceReps M_cat T.length).length - 1
    ∀ s1 s2 : ℕ, s1 < 2 ^ K → s2 < 2 ^ K →
      cubeCorner κ θ M_cat s1 = cubeCorner κ θ M_cat s2 → s1 = s2 := by
  intro T K s1 s2 hs1 hs2 heq
  by_cases hT0 : T.length = 0
  · have hK0 : K = 0 := by simp [K, hT0, DCheck.faceReps]
    rw [hK0] at hs1 hs2
    omega
  · have hTL : T = DCheck.R2.TL r θ (ringNatSeq κ) := listTransitions_ofFn_eq_TL κ
    have hn : (DCheck.R2.TL r θ (ringNatSeq κ)).length ≠ 0 := hTL ▸ hT0
    let rs := DCheck.faceReps M_cat T.length
    have hrs_pos : 1 ≤ (DCheck.faceReps M_cat T.length).length := faceReps_nonempty_of_pos M_cat (by omega)
    have hrs_len : rs.length = K + 1 := by
      change (DCheck.faceReps M_cat T.length).length =
        (DCheck.faceReps M_cat T.length).length - 1 + 1
      omega
    let g0 := (DCheck.arcRegions T.length M_cat).toList.getD (listArcOf T 0) 0
    have hsel_eq : ∀ g, g < K + 1 → selRegB g0 s1 g = selRegB g0 s2 g := by
      intro g hg
      have hg_rs : g < rs.length := by omega
      let j := rs[g]'hg_rs
      have hj_lt : j < T.length := faceReps_mem_lt M_cat T.length j (List.getElem_mem hg_rs)
      have hj_TL : j < (DCheck.R2.TL r θ (ringNatSeq κ)).length := hTL ▸ hj_lt
      let vg := DCheck.R2.rep r θ (ringNatSeq κ) j
      have hvg_lt : vg < r := (DCheck.R2.rep_spec r θ (ringNatSeq κ) hn j).1
      have harc_vg : listArcOf T vg = j := by
        rw [hTL, listArcOf_eq_arcOf]
        exact DCheck.R2.arcOf_rep r θ (ringNatSeq κ) hn j hj_TL
      have hlab_j : (DCheck.arcRegions T.length M_cat).toList.getD j 0 = g := by
        rw [arcRegions_toList_getD T.length M_cat hj_lt]
        exact faceIdx_getElem_of_pairwise M_cat rs (faceReps_pairwise_diff M_cat T.length) g hg_rs
      have hval := congrFun heq ⟨vg, hvg_lt⟩
      unfold cubeCorner at hval
      dsimp only at hval
      have hf0 : Nat.beq (listTransitions r θ (List.ofFn κ)).length 0 = false :=
        nat_beq_false hT0
      change (if Nat.beq T.length 0 then κ else fun i =>
        let gi := (DCheck.arcRegions T.length M_cat).toList.getD (listArcOf T i.val) 0
        if selRegB g0 s1 gi then xorFin4 (κ i) θ else κ i) ⟨vg, hvg_lt⟩ =
        (if Nat.beq T.length 0 then κ else fun i =>
        let gi := (DCheck.arcRegions T.length M_cat).toList.getD (listArcOf T i.val) 0
        if selRegB g0 s2 gi then xorFin4 (κ i) θ else κ i) ⟨vg, hvg_lt⟩ at hval
      rw [nat_beq_false hT0] at hval
      simp only [Bool.false_eq_true, ↓reduceIte] at hval
      rw [harc_vg, hlab_j] at hval
      have hne := xorFin4_ne_self (κ ⟨vg, hvg_lt⟩) hθ1 hθ3
      cases hb1 : selRegB g0 s1 g <;> cases hb2 : selRegB g0 s2 g <;>
        simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hval
      · rfl
      · exact absurd hval.symm hne
      · exact absurd hval hne
      · rfl
    have hg0_bit : regBit s1 g0 = regBit s2 g0 :=
      selRegB_zero_right_eq (hsel_eq 0 (by omega))
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < K
    · exact testBit_eq_of_selRegB_succ hg0_bit (hsel_eq (b + 1) (by omega))
    · rw [DCheck.S1.testBit_ge_of_lt_pow hs1 (by omega),
        DCheck.S1.testBit_ge_of_lt_pow hs2 (by omega)]

/-- Finite set of `2^K` distinct corners of the Catalan `θ`-cube `(κ, M_cat)`. -/
def cubeCornerFinset {r : ℕ} (κ : Fin r → Fin 4) (θ : ℕ) (M_cat : List (ℕ × ℕ)) :
    Finset (Fin r → Fin 4) :=
  let T := listTransitions r θ (List.ofFn κ)
  let K := (DCheck.faceReps M_cat T.length).length - 1
  (Finset.range (2 ^ K)).image (fun s => cubeCorner κ θ M_cat s)

/-- Predicate characterizing Catalan `θ`-cubes on `V_4`-quotiented proper ring colourings. -/
def IsKempeCube (r θ : ℕ) (S : Finset (Fin r → Fin 4)) : Prop :=
  ∃ κ : Fin r → Fin 4, V4ProperRingCol r κ ∧
    let T := listTransitions r θ (List.ofFn κ)
    ∃ M_cat ∈ DCheck.ncm T.length (List.range T.length),
      S = cubeCornerFinset κ θ M_cat

/-- Type of Catalan `θ`-cubes on `V_4`-quotiented proper `r`-ring colourings. -/
def KempeCube (r θ : ℕ) : Type :=
  { S : Finset (Fin r → Fin 4) // IsKempeCube r θ S }

noncomputable instance instFintypeKempeCube (r θ : ℕ) : Fintype (KempeCube r θ) :=
  Subtype.fintype _

/-- Underlying finite set of corners of `Q : KempeCube r θ`. -/
def KempeCube.corners {r θ : ℕ} (Q : KempeCube r θ) : Finset (Fin r → Fin 4) :=
  Q.val

/-- `{0, 1}`-indicator column vector of a Catalan `θ`-cube `Q`. -/
noncomputable def cubeMult {r θ : ℕ} (Q : KempeCube r θ) (κ : Fin r → Fin 4) : ℕ :=
  if κ ∈ Q.corners then 1 else 0

theorem mem_cubeCornerFinset_self {r : ℕ} (κ : Fin r → Fin 4) (θ : ℕ) (M_cat : List (ℕ × ℕ)) :
    κ ∈ cubeCornerFinset κ θ M_cat := by
  unfold cubeCornerFinset
  dsimp only
  rw [Finset.mem_image]
  exact ⟨0, Finset.mem_range.mpr (Nat.two_pow_pos _), cubeCorner_zero κ θ M_cat⟩

theorem kempeCube_nonempty {r θ : ℕ} (Q : KempeCube r θ) : Q.corners.Nonempty := by
  obtain ⟨κ, _, M_cat, _, hS⟩ := Q.property
  exact ⟨κ, by rw [KempeCube.corners, hS]; exact mem_cubeCornerFinset_self κ θ M_cat⟩

theorem mem_kempeCube_v4Proper {r θ : ℕ} (hθ : θ < 4) (Q : KempeCube r θ)
    {κ : Fin r → Fin 4} (hmem : κ ∈ Q.corners) :
    V4ProperRingCol r κ := by
  obtain ⟨κ₀, hκ₀, M_cat, _, hS⟩ := Q.property
  rw [KempeCube.corners, hS] at hmem
  unfold cubeCornerFinset at hmem
  dsimp only at hmem
  rw [Finset.mem_image] at hmem
  obtain ⟨s, _, rfl⟩ := hmem
  exact cubeCorner_v4Proper hθ hκ₀ M_cat s

/-- Orbit invariance of `cubeCornerFinset`: shifting the base corner by `s < 2^K` yields the
exact same `Finset` of `2^K` corners. -/
theorem cubeCornerFinset_shift {r θ : ℕ} (hθ : θ < 4) (κ : Fin r → Fin 4)
    (M_cat : List (ℕ × ℕ)) {s : ℕ}
    (hs : s < 2 ^ ((DCheck.faceReps M_cat (listTransitions r θ (List.ofFn κ)).length).length - 1)) :
    cubeCornerFinset (cubeCorner κ θ M_cat s) θ M_cat = cubeCornerFinset κ θ M_cat := by
  have hT := listTransitions_cubeCorner hθ κ M_cat s
  ext κ'
  unfold cubeCornerFinset
  dsimp only
  rw [hT, Finset.mem_image, Finset.mem_image]
  set K := (DCheck.faceReps M_cat (listTransitions r θ (List.ofFn κ)).length).length - 1
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    refine ⟨s ^^^ t, Finset.mem_range.mpr (Nat.xor_lt_two_pow hs ht), ?_⟩
    exact (cubeCorner_cubeCorner hθ κ M_cat s t).symm
  · rintro ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    refine ⟨s ^^^ t, Finset.mem_range.mpr (Nat.xor_lt_two_pow hs ht), ?_⟩
    rw [cubeCorner_cubeCorner hθ κ M_cat s (s ^^^ t), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- Exact sum over `cubeCornerFinset` equals the un-deduplicated sum over `s ∈ Finset.range (2^K)`. -/
theorem sum_cubeCornerFinset_eq_sum_range {r θ : ℕ} (hθ1 : 1 ≤ θ) (hθ3 : θ ≤ 3)
    (κ : Fin r → Fin 4) (M_cat : List (ℕ × ℕ)) (f : (Fin r → Fin 4) → ℤ) :
    ∑ x ∈ cubeCornerFinset κ θ M_cat, f x =
      let T := listTransitions r θ (List.ofFn κ)
      let K := (DCheck.faceReps M_cat T.length).length - 1
      ∑ s ∈ Finset.range (2 ^ K), f (cubeCorner κ θ M_cat s) := by
  unfold cubeCornerFinset
  dsimp only
  rw [Finset.sum_image]
  intro s1 hs1 s2 hs2 heq
  exact cubeCorner_injective hθ1 hθ3 κ M_cat s1 s2
    (Finset.mem_range.mp hs1) (Finset.mem_range.mp hs2) heq

/-! ## 3. Exact Bijective Three-Cone Catalan Decomposition on `SphericalMap` -/

/-- Abstract planar `θ`-non-crossing boundary walk on `M : SphericalMap n` (satisfied by both
injective `RingFace`s and general folded/pinched `FaceWalk`s around an isolated off-walk hole). -/
structure ThetaRing {n : ℕ} (M : SphericalMap n) (r : ℕ) (ρ : ℕ → Fin n) : Prop where
  pos : 0 < r
  per : ∀ t, ρ (t + r) = ρ t
  adj : ∀ t, M.Adj (ρ t) (ρ (t + 1))
  nc : ∀ (c : Fin n → Fin 4), (∀ u v, M.Adj u v → c u ≠ c v) →
    ∀ {θ : ℕ}, θ < 4 → ∀ {i j k l : ℕ}, i < j → j < k → k < l → l < r →
      (thetaGraph M.graph c θ).Reachable (ρ i) (ρ k) →
      (thetaGraph M.graph c θ).Reachable (ρ j) (ρ l) →
      (thetaGraph M.graph c θ).Reachable (ρ i) (ρ j)

theorem ThetaRing.fin_adj {n r : ℕ} {M : SphericalMap n} {ρ : ℕ → Fin n}
    (TR : ThetaRing M r ρ) (i : Fin r) :
    M.Adj (ρ i.val) (ρ ((i.val + 1) % r)) := by
  by_cases h : i.val + 1 < r
  · rw [Nat.mod_eq_of_lt h]; exact TR.adj i.val
  · have heq : i.val + 1 = r := by omega
    have hmod : (i.val + 1) % r = 0 := by rw [heq, Nat.mod_self]
    have hper : ρ (i.val + 1) = ρ 0 := by rw [heq]; simpa using TR.per 0
    rw [hmod, ← hper]
    exact TR.adj i.val

/-- Every vertex-injective `RingFace` satisfies `ThetaRing`. -/
theorem ringFace_toThetaRing {n r : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (R : RingFace M r ρ) : ThetaRing M r ρ where
  pos := R.pos
  per := R.per
  adj := R.adj
  nc := fun c _ θ _ i j k l hij hjk hkl hlr hik hjl => by
    have hnc := subgraph_rep_nonCrossing M R (thetaGraph M.graph c θ)
      (thetaGraph_le M.graph c θ)
      ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, by omega⟩ ⟨l, hlr⟩ hij hjk hkl
      ((repOfSubgraph_eq_iff (thetaGraph M.graph c θ) (fun s : Fin r => ρ s.val) _ _).mpr hik)
      ((repOfSubgraph_eq_iff (thetaGraph M.graph c θ) (fun s : Fin r => ρ s.val) _ _).mpr hjl)
    exact (repOfSubgraph_eq_iff (thetaGraph M.graph c θ) (fun s : Fin r => ρ s.val) _ _).mp hnc

/-- Every `FaceWalk` (including folded and pinched 3rd-ring boundaries) around an isolated
off-walk vertex `h` satisfies `ThetaRing` via `FaceWalk.ringTNC`. -/
theorem faceWalk_toThetaRing_of_isolated {n r : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (W : FaceWalk M r ρ) {h : Fin n} (hoff : ∀ t, ρ t ≠ h)
    (hiso : ∀ u v, M.Adj u v → u ≠ h ∧ v ≠ h) : ThetaRing M r ρ where
  pos := W.pos
  per := W.per
  adj := W.adj
  nc := fun c hc θ hθ i j k l hij hjk hkl hlr hik hjl => by
    have heq_graph : thetaGraph M.graph c θ =
        SimpleGraph.SphericalMap.thetaGraph M.graph h c θ := by
      ext u v
      simp only [thetaGraph, SimpleGraph.SphericalMap.thetaGraph]
      exact ⟨fun ⟨huv, hx⟩ => ⟨huv, (hiso u v huv).1, (hiso u v huv).2, hx⟩,
             fun ⟨huv, _, _, hx⟩ => ⟨huv, hx⟩⟩
    have rtnc := FaceWalk.ringTNC r W h hoff
    rw [heq_graph] at hik hjl ⊢
    exact rtnc.tnc (fun _ _ huv _ _ => hc _ _ huv) hθ hij hjk hkl hlr hik hjl

/-- Every configuration occurrence `ConfigOccW` induces a `ThetaRing` on the deleted map `G`. -/
theorem configOccW_toThetaRing {n r m : ℕ} {T G : SphericalMap n} {ρ : ℕ → Fin n}
    {ι : Fin m → Fin n} {intAdj : Fin m → Fin m → Bool} {ringAdj : Fin m → ℕ → Bool}
    (O : ConfigOccW T G r m ρ ι intAdj ringAdj) : ThetaRing G r ρ :=
  faceWalk_toThetaRing_of_isolated G O.ring O.ring_ne_hole
    (fun u v huv => ⟨((O.hG u v).1 huv).2.1 _, ((O.hG u v).1 huv).2.2 _⟩)

private theorem thetaGraph_cls_walk {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Fin 4}
    {θ : ℕ} (hθ : θ < 4) :
    ∀ {u v : Fin n}, (thetaGraph G c θ).Walk u v → DCheck.R2.cls θ (c u).val = DCheck.R2.cls θ (c v).val
  | _, _, .nil => rfl
  | _, _, .cons e q => by
    rw [← thetaGraph_cls_walk hθ q, xor_back _ _ _ e.2, cls_xor _ _ hθ (c _).isLt]

/-- **Planar Catalan Matching Theorem on Any `ThetaRing` (Simple, Folded, or Pinched)**:
For any `SphericalMap` with `ThetaRing M r ρ`, proper 4-colouring `c`, and `1 ≤ θ ≤ 3`,
there exists a Catalan chord matching `M_cat ∈ ncm T.length (List.range T.length)` whose induced
region labels `arcRegions` assign equal labels to every pair of `thetaGraph`-linked ring positions. -/
theorem exists_catalan_matching_of_thetaRing {n r : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (TR : ThetaRing M r ρ) (c : Fin n → Fin 4) (hc : ∀ u v, M.Adj u v → c u ≠ c v)
    {θ : ℕ} (hθ1 : 1 ≤ θ) (hθ3 : θ ≤ 3) :
    let H := thetaGraph M.graph c θ
    let T := listTransitions r θ (List.ofFn (fun i : Fin r => c (ρ i.val)))
    ∃ M_cat ∈ DCheck.ncm T.length (List.range T.length),
      ∀ t t', t < r → t' < r → H.Reachable (ρ t) (ρ t') → T.length ≠ 0 →
        (DCheck.arcRegions T.length M_cat).toList.getD (listArcOf T t) 0 =
        (DCheck.arcRegions T.length M_cat).toList.getD (listArcOf T t') 0 := by
  intro H T
  by_cases hT0 : T.length = 0
  · refine ⟨[], ?_, fun _ _ _ _ _ hne => absurd hT0 hne⟩
    rw [hT0]; simp [DCheck.ncm]
  · have hθ : θ < 4 := by omega
    let κ : Fin r → Fin 4 := fun i => c (ρ i.val)
    let f := ringNatSeq κ
    have hf : ∀ t, f t < 4 := ringNatSeq_lt κ
    have hTL : T = DCheck.R2.TL r θ f := listTransitions_ofFn_eq_TL κ
    have hn : (DCheck.R2.TL r θ f).length ≠ 0 := hTL ▸ hT0
    let E : ℕ → ℕ → Prop := fun t t' => H.Reachable (ρ t) (ρ t')
    have hE : Equivalence E :=
      ⟨fun _ => Reachable.refl _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    have hstep : ∀ v, v < r → DCheck.R2.tPred r (DCheck.R2.code f r) θ v = false → E v ((v + 1) % r) := by
      intro v hv htp
      have hwrap : ρ ((v + 1) % r) = ρ (v + 1) := by
        by_cases h : v + 1 < r
        · rw [Nat.mod_eq_of_lt h]
        · rw [show v + 1 = r by omega, Nat.mod_self, show r = 0 + r by omega, TR.per 0]
      unfold DCheck.R2.tPred at htp
      have hv1 : (v + 1) % r < r := Nat.mod_lt _ TR.pos
      rw [DCheck.R2.col_code f hf r v hv, DCheck.R2.col_code f hf r _ hv1] at htp
      dsimp only [f] at htp
      rw [ringNatSeq_eq_val κ hv, ringNatSeq_eq_val κ hv1] at htp
      simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at htp
      have hne : c (ρ v) ≠ c (ρ (v + 1)) := hc _ _ (TR.adj v)
      show H.Reachable (ρ v) (ρ ((v + 1) % r))
      rw [hwrap]
      rcases htp with hx0 | hxθ
      · exfalso
        apply hne
        apply Fin.ext
        have heq_val : (κ ⟨v, hv⟩).val = (κ ⟨(v + 1) % r, hv1⟩).val := by
          have := congrArg (· ^^^ (κ ⟨(v + 1) % r, hv1⟩).val) hx0
          simpa [Nat.xor_assoc] using this
        dsimp only [κ] at heq_val
        rwa [hwrap] at heq_val
      · refine SimpleGraph.Adj.reachable ⟨TR.adj v, ?_⟩
        dsimp only [κ] at hxθ
        rwa [hwrap] at hxθ
    have hEcls : ∀ u w, u < r → w < r → E u w → DCheck.R2.cls θ (f u) = DCheck.R2.cls θ (f w) := by
      intro u w hu hw ⟨W⟩
      dsimp only [f]
      rw [ringNatSeq_eq_val κ hu, ringNatSeq_eq_val κ hw]
      dsimp only [κ]
      exact thetaGraph_cls_walk hθ W
    have hNC : ∀ i j k l, i < j → j < k → k < l → l < r → E i k → E j l → E i j :=
      fun i j k l hij hjk hkl hlr hik hjl => TR.nc c hc hθ hij hjk hkl hlr hik hjl
    set n2 := (DCheck.R2.TL r θ f).length with hn2
    have heven := DCheck.R2.TL_even r θ f hf hθ1 hθ3 TR.pos
    obtain ⟨p, hp⟩ : ∃ p, n2 = 2 * p := ⟨n2 / 2, by omega⟩
    set ch := DCheck.R2.chainLab r θ f E hE with hch
    have hNCL : DCheck.S3.NCLabel (2 * p) ch := by
      intro a b x d hab hbx hxd hd hax hbd
      rw [hch, DCheck.R2.chainLab_eq_iff] at hax hbd ⊢
      by_cases hdl : d + 1 < n2
      · exact hNC _ _ _ _ (DCheck.R2.rep_lt_rep r θ f hn a b hab (by omega))
          (DCheck.R2.rep_lt_rep r θ f hn b x hbx (by omega))
          (DCheck.R2.rep_lt_rep r θ f hn x d hxd hdl)
          (DCheck.R2.rep_spec r θ f hn d).1 hax hbd
      · have hd' : d = n2 - 1 := by omega
        subst hd'
        have h := hNC _ _ _ _ (DCheck.R2.rep_last_lt r θ f hn a (by omega))
          (DCheck.R2.rep_lt_rep r θ f hn a b hab (by omega))
          (DCheck.R2.rep_lt_rep r θ f hn b x hbx (by omega))
          (DCheck.R2.rep_spec r θ f hn x).1 (hE.symm hbd) hax
        exact hE.trans (hE.symm h) (hE.symm hbd)
    have hPar : DCheck.S3.ParityLabel (2 * p) ch := by
      intro j j' hj hj' hjj
      rw [hch, DCheck.R2.chainLab_eq_iff] at hjj
      have hcl := hEcls _ _ (DCheck.R2.rep_spec r θ f hn j).1 (DCheck.R2.rep_spec r θ f hn j').1 hjj
      have pj := DCheck.R2.cls_parity r θ f hf hθ1 hθ3 _ (DCheck.R2.rep_spec r θ f hn j).1
      have pj' := DCheck.R2.cls_parity r θ f hf hθ1 hθ3 _ (DCheck.R2.rep_spec r θ f hn j').1
      rw [(DCheck.R2.rep_spec r θ f hn j).2] at pj
      rw [(DCheck.R2.rep_spec r θ f hn j').2] at pj'
      have m1 : ((j + 1) % n2) % 2 = (j + 1) % 2 := by
        by_cases h : j + 1 < n2
        · rw [Nat.mod_eq_of_lt h]
        · rw [show j + 1 = n2 by omega, Nat.mod_self]; omega
      have m2 : ((j' + 1) % n2) % 2 = (j' + 1) % 2 := by
        by_cases h : j' + 1 < n2
        · rw [Nat.mod_eq_of_lt h]
        · rw [show j' + 1 = n2 by omega, Nat.mod_self]; omega
      rw [m1] at pj; rw [m2] at pj'
      rw [hcl] at pj
      have := pj.symm.trans pj'
      omega
    obtain ⟨μ, hμ, hsame⟩ := DCheck.S3.nc_matching p ch hNCL hPar
    obtain ⟨M_cat, hM_cat, hpairs, hcov⟩ := DCheck.R1.ncm_complete μ (2 * p) hμ.2 (2 * p)
      (List.range (2 * p)) (by simp) List.pairwise_lt_range
      (fun x hx => List.mem_range.mp hx)
      (fun x hx => by
        have := hμ.1 x (List.mem_range.mp hx)
        exact ⟨List.mem_range.mpr this.1, this.2⟩)
    have hTlen_eq : T.length = 2 * p := by rw [hTL, ← hn2, hp]
    refine ⟨M_cat, by rwa [hTlen_eq], ?_⟩
    intro t t' ht ht' htt _
    have ha : listArcOf T t < 2 * p := by
      unfold listArcOf; rw [hTlen_eq]; exact Nat.mod_lt _ (by omega)
    have ha' : listArcOf T t' < 2 * p := by
      unfold listArcOf; rw [hTlen_eq]; exact Nat.mod_lt _ (by omega)
    have e1 := DCheck.R2.conn_rep r θ f E hE hstep hn t ht
    have e2 := DCheck.R2.conn_rep r θ f E hE hstep hn t' ht'
    have hcc : ch (listArcOf T t) = ch (listArcOf T t') := by
      rw [hTL, listArcOf_eq_arcOf, listArcOf_eq_arcOf, hch, DCheck.R2.chainLab_eq_iff]
      exact hE.trans (hE.symm e1) (hE.trans htt e2)
    have hsf := hsame _ _ ha ha' hcc
    have heq_arr := (DCheck.R1.arcRegions_eq_iff_sameFaceB (2 * p) M_cat _ _ ha ha').mpr
      ((DCheck.R1.sameFace_iff (2 * p) μ hμ M_cat hpairs hcov _ _).mp hsf)
    rw [hTlen_eq]
    have hget : ∀ j, j < 2 * p → (DCheck.arcRegions (2 * p) M_cat).toList.getD j 0 =
        (DCheck.arcRegions (2 * p) M_cat)[j]! := by
      intro j hj
      have hsz : j < (DCheck.arcRegions (2 * p) M_cat).size := by simp [DCheck.arcRegions, hj]
      rw [getD_eq_getElem_local _ 0 (by simpa using hsz), getElem!_pos _ j hsz, Array.getElem_toList]
    rw [hget _ ha, hget _ ha', heq_arr]

/-- **Planar Catalan Matching Theorem (`RingFace` Specialization)**: -/
theorem exists_catalan_matching_of_thetaGraph {n r : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (R : RingFace M r ρ) (c : Fin n → Fin 4) (hc : ∀ u v, M.Adj u v → c u ≠ c v)
    {θ : ℕ} (hθ1 : 1 ≤ θ) (hθ3 : θ ≤ 3) :
    let H := thetaGraph M.graph c θ
    let T := listTransitions r θ (List.ofFn (fun i : Fin r => c (ρ i.val)))
    ∃ M_cat ∈ DCheck.ncm T.length (List.range T.length),
      ∀ t t', t < r → t' < r → H.Reachable (ρ t) (ρ t') → T.length ≠ 0 →
        (DCheck.arcRegions T.length M_cat).toList.getD (listArcOf T t) 0 =
        (DCheck.arcRegions T.length M_cat).toList.getD (listArcOf T t') 0 :=
  exists_catalan_matching_of_thetaRing M (ringFace_toThetaRing M R) c hc hθ1 hθ3

/-- Canonical Catalan matching chosen purely as a function of `(ρ, H, T)` so it is 100% invariant
across every Kempe flip orbit. -/
noncomputable def canonMatTR {n : ℕ} (r : ℕ) (ρ : ℕ → Fin n)
    (H : SimpleGraph (Fin n)) (T : List ℕ) : List (ℕ × ℕ) :=
  if h : ∃ M_cat ∈ DCheck.ncm T.length (List.range T.length),
      ∀ t t', t < r → t' < r → H.Reachable (ρ t) (ρ t') → T.length ≠ 0 →
        (DCheck.arcRegions T.length M_cat).toList.getD (listArcOf T t) 0 =
        (DCheck.arcRegions T.length M_cat).toList.getD (listArcOf T t') 0
  then Classical.choose h
  else []

noncomputable def canonMat {n r : ℕ} {M : SphericalMap n} {ρ : ℕ → Fin n}
    (_R : RingFace M r ρ) (H : SimpleGraph (Fin n)) (T : List ℕ) : List (ℕ × ℕ) :=
  canonMatTR r ρ H T

private theorem decide_eq_bool_local {p : Prop} [Decidable p] {b : Bool} :
    decide p = b ↔ (p ↔ b = true) := by
  cases b <;> simp

/-- **THE THREE-CONE CATALAN DECOMPOSITION THEOREM ON ANY `ThetaRing`**:
For every `SphericalMap` with `ThetaRing M r ρ` (`2 ≤ r`) and every `θ ∈ {1, 2, 3}`,
there exists an exact non-negative integer coefficient vector `α : KempeCube r θ → ℕ` such that
for all `V_4`-quotiented ring colourings (`κ 0 = 0`):
`exteriorCountVec M.graph ρ 4 κ = ∑ Q : KempeCube r θ, α Q * cubeMult Q κ`. -/
theorem exteriorCountVec_eq_sum_kempeCubes_thetaRing {n r : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (TR : ThetaRing M r ρ) (_hr : 2 ≤ r) {θ : ℕ} (hθ1 : 1 ≤ θ) (hθ3 : θ ≤ 3) :
    ∃ α : KempeCube r θ → ℕ,
      ∀ κ : Fin r → Fin 4, κ ⟨0, TR.pos⟩ = 0 →
        exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ =
          ∑ Q : KempeCube r θ, (α Q : ℤ) * (cubeMult Q κ : ℤ) := by
  have hθ : θ < 4 := by omega
  let Valid := { c : Fin n → Fin 4 // (∀ u v, M.Adj u v → c u ≠ c v) ∧ c (ρ 0) = 0 }
  let bd (c : Valid) : Fin r → Fin 4 := fun i => c.val (ρ i.val)
  have hbd_v4 (c : Valid) : V4ProperRingCol r (bd c) :=
    ⟨fun i => c.property.1 _ _ (TR.fin_adj i), fun _ => c.property.2⟩
  let HOf (c : Valid) : SimpleGraph (Fin n) := thetaGraph M.graph c.val θ
  let TOf (c : Valid) : List ℕ := listTransitions r θ (List.ofFn (bd c))
  let MOf (c : Valid) : List (ℕ × ℕ) := canonMatTR r ρ (HOf c) (TOf c)
  have hMOf_spec (c : Valid) :
      MOf c ∈ DCheck.ncm (TOf c).length (List.range (TOf c).length) ∧
      (∀ t t', t < r → t' < r → (HOf c).Reachable (ρ t) (ρ t') → (TOf c).length ≠ 0 →
        (DCheck.arcRegions (TOf c).length (MOf c)).toList.getD (listArcOf (TOf c) t) 0 =
        (DCheck.arcRegions (TOf c).length (MOf c)).toList.getD (listArcOf (TOf c) t') 0) := by
    have hex := exists_catalan_matching_of_thetaRing M TR c.val c.property.1 hθ1 hθ3
    dsimp only [MOf, canonMatTR]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  let KOf (c : Valid) : ℕ := (DCheck.faceReps (MOf c) (TOf c).length).length - 1
  let cubeOf (c : Valid) : KempeCube r θ :=
    ⟨cubeCornerFinset (bd c) θ (MOf c), ⟨bd c, hbd_v4 c, MOf c, (hMOf_spec c).1, rfl⟩⟩
  let selVert (c : Valid) (s : ℕ) (v : Fin n) : Bool :=
    !Nat.beq (TOf c).length 0 &&
    decide (∃ t < r,
      selRegB ((DCheck.arcRegions (TOf c).length (MOf c)).toList.getD (listArcOf (TOf c) 0) 0) s
        ((DCheck.arcRegions (TOf c).length (MOf c)).toList.getD (listArcOf (TOf c) t) 0) = true ∧
      (HOf c).Reachable (ρ t) v)
  have hsel_closed (c : Valid) (s : ℕ) : ThetaCompClosed M.graph c.val θ (selVert c s) := by
    intro u v huv
    dsimp only [selVert]
    congr 1
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨t, ht, hreg, hru⟩
      exact ⟨t, ht, hreg, hru.trans (SimpleGraph.Adj.reachable huv)⟩
    · rintro ⟨t, ht, hreg, hrv⟩
      exact ⟨t, ht, hreg, hrv.trans (SimpleGraph.Adj.reachable huv.symm)⟩
  have hsel_ring (c : Valid) (s : ℕ) {t : ℕ} (ht : t < r) :
      selVert c s (ρ t) =
        (!Nat.beq (TOf c).length 0 &&
          selRegB ((DCheck.arcRegions (TOf c).length (MOf c)).toList.getD (listArcOf (TOf c) 0) 0) s
            ((DCheck.arcRegions (TOf c).length (MOf c)).toList.getD (listArcOf (TOf c) t) 0)) := by
    dsimp only [selVert]
    by_cases hT0 : (TOf c).length = 0
    · rw [nat_beq_true hT0]; simp
    · rw [nat_beq_false hT0]
      simp only [Bool.not_false, Bool.true_and]
      rw [decide_eq_bool_local]
      constructor
      · rintro ⟨t', ht', hreg, hreach⟩
        have heq_lab := (hMOf_spec c).2 t' t ht' ht hreach hT0
        rwa [← heq_lab]
      · intro hreg
        exact ⟨t, ht, hreg, Reachable.refl _⟩
  let act (c : Valid) (s : ℕ) : Valid :=
    ⟨flipOnSet c.val θ (selVert c s),
     ⟨thetaGraph_flip_proper hθ c.property.1 (hsel_closed c s), by
        unfold flipOnSet
        rw [hsel_ring c s TR.pos, selRegB_self, Bool.and_false]
        exact c.property.2⟩⟩
  have hact_bd (c : Valid) (s : ℕ) : bd (act c s) = cubeCorner (bd c) θ (MOf c) s := by
    funext i
    show flipOnSet c.val θ (selVert c s) (ρ i.val) = _
    unfold flipOnSet cubeCorner
    rw [hsel_ring c s i.isLt]
    dsimp only [TOf]
    by_cases h0 : Nat.beq (listTransitions r θ (List.ofFn (bd c))).length 0 = true
    · simp only [h0, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
    · have hf : Nat.beq (listTransitions r θ (List.ofFn (bd c))).length 0 = false :=
        Bool.eq_false_iff.mpr h0
      simp only [hf, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]; rfl
  have hact_H (c : Valid) (s : ℕ) : HOf (act c s) = HOf c :=
    thetaGraph_flip_eq hθ c.property.1 (hsel_closed c s)
  have hact_T (c : Valid) (s : ℕ) : TOf (act c s) = TOf c := by
    dsimp only [TOf]
    rw [hact_bd c s]
    exact listTransitions_cubeCorner hθ (bd c) (MOf c) s
  have hact_M (c : Valid) (s : ℕ) : MOf (act c s) = MOf c := by
    dsimp only [MOf]
    rw [hact_H c s, hact_T c s]
  have hact_K (c : Valid) (s : ℕ) : KOf (act c s) = KOf c := by
    dsimp only [KOf]
    rw [hact_M c s, hact_T c s]
  have hact_cube (c : Valid) {s : ℕ} (hs : s < 2 ^ KOf c) : cubeOf (act c s) = cubeOf c := by
    apply Subtype.ext
    show cubeCornerFinset (bd (act c s)) θ (MOf (act c s)) = cubeCornerFinset (bd c) θ (MOf c)
    rw [hact_bd c s, hact_M c s]
    exact cubeCornerFinset_shift hθ (bd c) (MOf c) hs
  have hact_zero (c : Valid) : act c 0 = c := by
    apply Subtype.ext
    funext v
    show flipOnSet c.val θ (selVert c 0) v = c.val v
    unfold flipOnSet
    have h0 : selVert c 0 v = false := by
      dsimp only [selVert]
      simp
    rw [h0]; rfl
  have hact_act (c : Valid) (s1 s2 : ℕ) : act (act c s1) s2 = act c (s1 ^^^ s2) := by
    apply Subtype.ext
    funext v
    show flipOnSet (flipOnSet c.val θ (selVert c s1)) θ (selVert (act c s1) s2) v =
      flipOnSet c.val θ (selVert c (s1 ^^^ s2)) v
    unfold flipOnSet
    have hsel2_eq : selVert (act c s1) s2 v =
        (!Nat.beq (TOf c).length 0 &&
          decide (∃ t < r,
            selRegB ((DCheck.arcRegions (TOf c).length (MOf c)).toList.getD (listArcOf (TOf c) 0) 0) s2
              ((DCheck.arcRegions (TOf c).length (MOf c)).toList.getD (listArcOf (TOf c) t) 0) = true ∧
            (HOf c).Reachable (ρ t) v)) := by
      dsimp only [selVert]
      rw [hact_T c s1, hact_M c s1, hact_H c s1]
    simp only [hsel2_eq]
    by_cases hT0 : (TOf c).length = 0
    · simp [selVert, nat_beq_true hT0]
    · by_cases hreach : ∃ t₀ < r, (HOf c).Reachable (ρ t₀) v
      · obtain ⟨t₀, ht₀, hrt₀⟩ := hreach
        have hcollapse : ∀ u : ℕ,
            (!Nat.beq (TOf c).length 0 &&
              decide (∃ t < r,
                selRegB ((DCheck.arcRegions (TOf c).length (MOf c)).toList.getD (listArcOf (TOf c) 0) 0) u
                  ((DCheck.arcRegions (TOf c).length (MOf c)).toList.getD (listArcOf (TOf c) t) 0) = true ∧
                (HOf c).Reachable (ρ t) v)) =
            selRegB ((DCheck.arcRegions (TOf c).length (MOf c)).toList.getD (listArcOf (TOf c) 0) 0) u
              ((DCheck.arcRegions (TOf c).length (MOf c)).toList.getD (listArcOf (TOf c) t₀) 0) := by
          intro u
          rw [nat_beq_false hT0, Bool.not_false, Bool.true_and, decide_eq_bool_local]
          constructor
          · rintro ⟨t, ht, hreg, hrt⟩
            have heq_lab := (hMOf_spec c).2 t t₀ ht ht₀ (hrt.trans hrt₀.symm) hT0
            rwa [← heq_lab]
          · intro hreg
            exact ⟨t₀, ht₀, hreg, hrt₀⟩
        dsimp only [selVert]
        simp only [hcollapse s2, hcollapse s1, hcollapse (s1 ^^^ s2)]
        rw [selRegB_xor]
        exact xor4_double_cond (c.val v) θ hθ _ _
      · have hnone : ∀ u : ℕ,
            (!Nat.beq (TOf c).length 0 &&
              decide (∃ t < r,
                selRegB ((DCheck.arcRegions (TOf c).length (MOf c)).toList.getD (listArcOf (TOf c) 0) 0) u
                  ((DCheck.arcRegions (TOf c).length (MOf c)).toList.getD (listArcOf (TOf c) t) 0) = true ∧
                (HOf c).Reachable (ρ t) v)) = false := by
          intro u
          rw [Bool.and_eq_false_iff]; right; rw [decide_eq_false_iff_not]
          rintro ⟨t, ht, _, hrt⟩
          exact hreach ⟨t, ht, hrt⟩
        dsimp only [selVert]
        simp only [hnone s2, hnone s1, hnone (s1 ^^^ s2), Bool.false_eq_true, ↓reduceIte]
  let κRef (Q : KempeCube r θ) : Fin r → Fin 4 := Classical.choose (kempeCube_nonempty Q)
  have hκRef_mem (Q : KempeCube r θ) : κRef Q ∈ Q.corners := Classical.choose_spec (kempeCube_nonempty Q)
  let α (Q : KempeCube r θ) : ℕ :=
    (Finset.univ.filter (fun c : Valid => cubeOf c = Q ∧ bd c = κRef Q)).card
  have hsubfiber_card : ∀ (Q : KempeCube r θ) (κ : Fin r → Fin 4), κ ∈ Q.corners →
      (Finset.univ.filter (fun c : Valid => cubeOf c = Q ∧ bd c = κ)).card = α Q := by
    intro Q κ hκ_in
    let FibA := { c : Valid // cubeOf c = Q ∧ bd c = κ }
    let FibB := { c : Valid // cubeOf c = Q ∧ bd c = κRef Q }
    dsimp only [α]
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    have hex_mask : ∀ (c : Valid) (target : Fin r → Fin 4),
        cubeOf c = Q → target ∈ Q.corners →
          ∃ s, s < 2 ^ KOf c ∧ cubeCorner (bd c) θ (MOf c) s = target := by
      intro c target hcQ ht
      have hval : Q.corners = cubeCornerFinset (bd c) θ (MOf c) := by
        rw [← hcQ]; rfl
      rw [hval] at ht
      unfold cubeCornerFinset at ht
      dsimp only at ht
      rw [Finset.mem_image] at ht
      obtain ⟨s, hs, hs_eq⟩ := ht
      exact ⟨s, Finset.mem_range.mp hs, hs_eq⟩
    let eqv : FibA ≃ FibB :=
      { toFun := fun ⟨c, hcQ, hbd⟩ =>
          let h := hex_mask c (κRef Q) hcQ (hκRef_mem Q)
          let s := Classical.choose h
          have hs := Classical.choose_spec h
          ⟨act c s, ⟨(hact_cube c hs.1).trans hcQ, (hact_bd c s).trans hs.2⟩⟩
        invFun := fun ⟨c', hcQ', hbd'⟩ =>
          let h := hex_mask c' κ hcQ' hκ_in
          let s := Classical.choose h
          have hs := Classical.choose_spec h
          ⟨act c' s, ⟨(hact_cube c' hs.1).trans hcQ', (hact_bd c' s).trans hs.2⟩⟩
        left_inv := fun ⟨c, hcQ, hbd⟩ => by
          apply Subtype.ext
          dsimp only
          set h1 := hex_mask c (κRef Q) hcQ (hκRef_mem Q)
          set s1 := Classical.choose h1
          obtain ⟨hs1_lt, hs1_eq⟩ := Classical.choose_spec h1
          set c' := act c s1
          set h2 := hex_mask c' κ ((hact_cube c hs1_lt).trans hcQ) hκ_in
          set s2 := Classical.choose h2
          obtain ⟨hs2_lt, hs2_eq⟩ := Classical.choose_spec h2
          have hs1_back : cubeCorner (bd c') θ (MOf c') s1 = κ := by
            rw [hact_bd c s1, hact_M c s1, cubeCorner_cubeCorner hθ, Nat.xor_self,
              cubeCorner_zero, hbd]
          have hs1_lt' : s1 < 2 ^ KOf c' := by rwa [hact_K c s1]
          have hs_eq : s2 = s1 :=
            cubeCorner_injective hθ1 hθ3 (bd c') (MOf c') s2 s1 hs2_lt hs1_lt'
              (hs2_eq.trans hs1_back.symm)
          rw [hs_eq, hact_act c s1 s1, Nat.xor_self, hact_zero c]
        right_inv := fun ⟨c', hcQ', hbd'⟩ => by
          apply Subtype.ext
          dsimp only
          set h1 := hex_mask c' κ hcQ' hκ_in
          set s1 := Classical.choose h1
          obtain ⟨hs1_lt, hs1_eq⟩ := Classical.choose_spec h1
          set c := act c' s1
          set h2 := hex_mask c (κRef Q) ((hact_cube c' hs1_lt).trans hcQ') (hκRef_mem Q)
          set s2 := Classical.choose h2
          obtain ⟨hs2_lt, hs2_eq⟩ := Classical.choose_spec h2
          have hs1_back : cubeCorner (bd c) θ (MOf c) s1 = κRef Q := by
            rw [hact_bd c' s1, hact_M c' s1, cubeCorner_cubeCorner hθ, Nat.xor_self,
              cubeCorner_zero, hbd']
          have hs1_lt' : s1 < 2 ^ KOf c := by rwa [hact_K c' s1]
          have hs_eq : s2 = s1 :=
            cubeCorner_injective hθ1 hθ3 (bd c) (MOf c) s2 s1 hs2_lt hs1_lt'
              (hs2_eq.trans hs1_back.symm)
          rw [hs_eq, hact_act c' s1 s1, Nat.xor_self, hact_zero c'] }
    exact Fintype.card_congr eqv
  refine ⟨α, fun κ hκ0 => ?_⟩
  have hext_eq_valid :
      exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ =
        ((Finset.univ.filter (fun c : Valid => bd c = κ)).card : ℤ) := by
    unfold exteriorCountVec
    congr 1
    let RawFib := { c : Fin n → Fin 4 //
      (∀ u v, M.Adj u v → c u ≠ c v) ∧ (∀ i : Fin r, c (ρ i.val) = κ i) }
    let ValFib := { c : Valid // bd c = κ }
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun ⟨c, hc, hbd⟩ => ⟨⟨c, hc, (hbd ⟨0, TR.pos⟩).trans hκ0⟩, funext hbd⟩
        invFun := fun ⟨⟨c, hc, _⟩, hbd⟩ => ⟨c, hc, fun i => congrFun hbd i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hext_eq_valid]
  have hpart :
      (Finset.univ.filter (fun c : Valid => bd c = κ)).card =
        ∑ Q : KempeCube r θ, (Finset.univ.filter (fun c : Valid => cubeOf c = Q ∧ bd c = κ)).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := cubeOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro Q _
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  rw [hpart, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro Q _
  unfold cubeMult
  by_cases hmem : κ ∈ Q.corners
  · rw [ite_eq_left hmem, Nat.cast_one, mul_one, hsubfiber_card Q κ hmem]
  · rw [ite_eq_right hmem, Nat.cast_zero, mul_zero]
    suffices hempty : Finset.univ.filter (fun c : Valid => cubeOf c = Q ∧ bd c = κ) = ∅ by
      rw [hempty]; simp
    rw [Finset.filter_eq_empty_iff]
    intro c _ ⟨hcQ, hbd⟩
    apply hmem
    rw [← hbd, ← hcQ]
    exact mem_cubeCornerFinset_self (bd c) θ (MOf c)

/-- **THE THREE-CONE CATALAN DECOMPOSITION THEOREM (`RingFace` Specialization)**: -/
theorem exteriorCountVec_eq_sum_kempeCubes {n r : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (R : RingFace M r ρ) (hr : 2 ≤ r) {θ : ℕ} (hθ1 : 1 ≤ θ) (hθ3 : θ ≤ 3) :
    ∃ α : KempeCube r θ → ℕ,
      ∀ κ : Fin r → Fin 4, κ ⟨0, R.pos⟩ = 0 →
        exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ =
          ∑ Q : KempeCube r θ, (α Q : ℤ) * (cubeMult Q κ : ℤ) :=
  exteriorCountVec_eq_sum_kempeCubes_thetaRing M (ringFace_toThetaRing M R) hr hθ1 hθ3

/-- **THE THREE-CONE PLANAR CATALAN CONE THEOREM (`Cone_ℕ(K₁) ∩ Cone_ℕ(K₂) ∩ Cone_ℕ(K₃)`)**:
For every spherical map `M : SphericalMap n` with boundary ring face `R : RingFace M r ρ` (`2 ≤ r`),
the `V_4`-quotiented boundary colouring-count vector simultaneously decomposes as a non-negative
integer linear combination of Catalan `1`-cubes, Catalan `2`-cubes, and Catalan `3`-cubes. -/
theorem exteriorCountVec_mem_three_catalan_cones {n r : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (R : RingFace M r ρ) (hr : 2 ≤ r) :
    (∃ α₁ : KempeCube r 1 → ℕ, ∀ κ : Fin r → Fin 4, κ ⟨0, R.pos⟩ = 0 →
      exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ =
        ∑ Q : KempeCube r 1, (α₁ Q : ℤ) * (cubeMult Q κ : ℤ)) ∧
    (∃ α₂ : KempeCube r 2 → ℕ, ∀ κ : Fin r → Fin 4, κ ⟨0, R.pos⟩ = 0 →
      exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ =
        ∑ Q : KempeCube r 2, (α₂ Q : ℤ) * (cubeMult Q κ : ℤ)) ∧
    (∃ α₃ : KempeCube r 3 → ℕ, ∀ κ : Fin r → Fin 4, κ ⟨0, R.pos⟩ = 0 →
      exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ =
        ∑ Q : KempeCube r 3, (α₃ Q : ℤ) * (cubeMult Q κ : ℤ)) :=
  ⟨exteriorCountVec_eq_sum_kempeCubes M R hr (by decide) (by decide),
   exteriorCountVec_eq_sum_kempeCubes M R hr (by decide) (by decide),
   exteriorCountVec_eq_sum_kempeCubes M R hr (by decide) (by decide)⟩

/-- Total mass positivity on `V_4`-quotiented ring colourings whenever `M.graph` is 4-colourable. -/
theorem v4_exteriorCountVec_sum_pos {n r : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (R : RingFace M r ρ)
    (hcol : ∃ c : Fin n → Fin 4, ∀ u v, M.Adj u v → c u ≠ c v) :
    0 < ∑ κ ∈ Finset.univ.filter (fun κ : Fin r → Fin 4 => κ ⟨0, R.pos⟩ = 0),
      exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ := by
  obtain ⟨c₀, hc₀⟩ := hcol
  let c₁ : Fin n → Fin 4 := fun v => v4Shift (c₀ (ρ 0)) (c₀ v)
  have hc₁_prop : ∀ u v, M.Adj u v → c₁ u ≠ c₁ v :=
    fun u v huv heq => hc₀ u v huv (v4Shift_injective _ heq)
  let κ₁ : Fin r → Fin 4 := fun i => c₁ (ρ i.val)
  have hκ₁_0 : κ₁ ⟨0, R.pos⟩ = 0 := v4Shift_self (c₀ (ρ 0))
  have hκ₁_pos : 0 < exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ₁ := by
    unfold exteriorCountVec
    have hmem : c₁ ∈ Finset.univ.filter (fun c : Fin n → Fin 4 =>
        (∀ u v, M.Adj u v → c u ≠ c v) ∧ (∀ i : Fin r, c (ρ i.val) = κ₁ i)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hc₁_prop, fun _ => rfl⟩
    exact Int.natCast_pos.mpr (Finset.card_pos.mpr ⟨c₁, hmem⟩)
  exact Finset.sum_pos'
    (fun κ _ => exteriorCountVec_nonneg _ _ _ _)
    ⟨κ₁, Finset.mem_filter.mpr ⟨Finset.mem_univ κ₁, hκ₁_0⟩, hκ₁_pos⟩

/-! ## 4. General Static Three-Cone Farkas Reducibility Theorem (Zero Iterative Rounds) -/

private theorem single_cone_dot_pos {n r θ : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (R : RingFace M r ρ) (hr : 2 ≤ r) (hθ1 : 1 ≤ θ) (hθ3 : θ ≤ 3)
    (S0 : (Fin r → Fin 4) → Prop)
    (hnone : ∀ c : Fin n → Fin 4, (∀ u v, M.Adj u v → c u ≠ c v) →
      ¬ S0 (fun i : Fin r => c (ρ i.val)))
    (w : (Fin r → Fin 4) → ℤ)
    (hcube : ∀ Q : KempeCube r θ, (∀ κ ∈ Q.corners, ¬ S0 κ) → 0 < ∑ κ ∈ Q.corners, w κ)
    (κ₁ : Fin r → Fin 4) (hκ₁_0 : κ₁ ⟨0, R.pos⟩ = 0)
    (hκ₁_pos : 0 < exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ₁) :
    0 < ∑ κ ∈ Finset.univ.filter (fun κ : Fin r → Fin 4 => κ ⟨0, R.pos⟩ = 0),
      w κ * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ := by
  have hθ : θ < 4 := by omega
  let V4Set := Finset.univ.filter (fun κ : Fin r → Fin 4 => κ ⟨0, R.pos⟩ = 0)
  obtain ⟨α, hα⟩ := exteriorCountVec_eq_sum_kempeCubes M R hr hθ1 hθ3
  have hswap :
      ∑ κ ∈ V4Set, w κ * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ =
        ∑ Q : KempeCube r θ, (α Q : ℤ) * ∑ κ ∈ Q.corners, w κ := by
    calc
      ∑ κ ∈ V4Set, w κ * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ
          = ∑ κ ∈ V4Set, w κ * ∑ Q : KempeCube r θ, (α Q : ℤ) * (cubeMult Q κ : ℤ) := by
            apply Finset.sum_congr rfl
            intro κ hκ
            rw [hα κ (Finset.mem_filter.mp hκ).2]
      _ = ∑ κ ∈ V4Set, ∑ Q : KempeCube r θ, (α Q : ℤ) * (w κ * (cubeMult Q κ : ℤ)) := by
            apply Finset.sum_congr rfl
            intro κ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro Q _; ring
      _ = ∑ Q : KempeCube r θ, ∑ κ ∈ V4Set, (α Q : ℤ) * (w κ * (cubeMult Q κ : ℤ)) :=
            Finset.sum_comm
      _ = ∑ Q : KempeCube r θ, (α Q : ℤ) * ∑ κ ∈ V4Set, w κ * (cubeMult Q κ : ℤ) := by
            apply Finset.sum_congr rfl
            intro Q _; rw [← Finset.mul_sum]
      _ = ∑ Q : KempeCube r θ, (α Q : ℤ) * ∑ κ ∈ Q.corners, w κ := by
            apply Finset.sum_congr rfl
            intro Q _
            congr 1
            have hsub : Q.corners ⊆ V4Set := by
              intro κ hκ
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ κ, (mem_kempeCube_v4Proper hθ Q hκ).2 R.pos⟩
            calc
              ∑ κ ∈ V4Set, w κ * (cubeMult Q κ : ℤ)
                  = ∑ κ ∈ Q.corners, w κ * (cubeMult Q κ : ℤ) := by
                    symm
                    apply Finset.sum_subset hsub
                    intro κ _ hnot
                    unfold cubeMult
                    rw [ite_eq_right hnot, Nat.cast_zero, mul_zero]
              _ = ∑ κ ∈ Q.corners, w κ := by
                    apply Finset.sum_congr rfl
                    intro κ hκ
                    unfold cubeMult
                    rw [ite_eq_left hκ, Nat.cast_one, mul_one]
  rw [hswap]
  -- Whenever `α Q > 0`, every corner of `Q` has `exteriorCountVec > 0`, hence avoids `S0`!
  have hsurv_of_pos : ∀ Q : KempeCube r θ, 0 < α Q → ∀ κ ∈ Q.corners, ¬ S0 κ := by
    intro Q hα_pos κ hκ_mem
    have hκ0 : κ ⟨0, R.pos⟩ = 0 := (mem_kempeCube_v4Proper hθ Q hκ_mem).2 R.pos
    have hX_pos : 0 < exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ := by
      rw [hα κ hκ0]
      refine Finset.sum_pos' (fun Q' _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        ⟨Q, Finset.mem_univ Q, ?_⟩
      unfold cubeMult
      rw [ite_eq_left hκ_mem, Nat.cast_one, mul_one]
      exact Int.natCast_pos.mpr hα_pos
    unfold exteriorCountVec at hX_pos
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (Int.natCast_pos.mp hX_pos)
    obtain ⟨hc_prop, hc_bd⟩ := (Finset.mem_filter.mp hc).2
    have heq_bd : (fun i : Fin r => c (ρ i.val)) = κ := funext hc_bd
    exact heq_bd ▸ hnone c hc_prop
  -- Witness `Q₀` with `0 < α Q₀`
  have hex_Q : ∃ Q₀ : KempeCube r θ, 0 < α Q₀ := by
    by_contra hall0
    push Not at hall0
    rw [hα κ₁ hκ₁_0] at hκ₁_pos
    have hzero : (∑ Q : KempeCube r θ, (α Q : ℤ) * (cubeMult Q κ₁ : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro Q _
      have hQ0 : α Q = 0 := Nat.le_zero.mp (hall0 Q)
      rw [hQ0]; simp
    omega
  obtain ⟨Q₀, hQ₀⟩ := hex_Q
  refine Finset.sum_pos' ?_ ⟨Q₀, Finset.mem_univ Q₀, ?_⟩
  · intro Q _
    by_cases hpos : 0 < α Q
    · exact mul_nonneg (Int.natCast_nonneg _) (le_of_lt (hcube Q (hsurv_of_pos Q hpos)))
    · have h0 : α Q = 0 := by omega
      rw [h0]; simp
  · exact mul_pos (Int.natCast_pos.mpr hQ₀) (hcube Q₀ (hsurv_of_pos Q₀ hQ₀))

/-- **GENERAL STATIC THREE-CONE FARKAS REDUCIBILITY THEOREM (Zero Iterative Rounds)**:
Let `M : SphericalMap n` have boundary ring face `R : RingFace M r ρ` (`2 ≤ r`), and let `S0`
be any target predicate on ring colourings. Suppose integer weight vectors `(w₁, w₂, w₃)` satisfy:
1. **Pointwise Non-Positive Sum Outside `S0`**: `w₁ κ + w₂ κ + w₃ κ ≤ 0` on every `V_4`-quotiented
   proper ring colouring `κ ∉ S0`, and
2. **Strict Positivity on Surviving Catalan Cubes**: For each `θ ∈ {1, 2, 3}`, `∑_{κ ∈ Q} w_θ κ > 0`
   for every Catalan `θ`-cube `Q` whose corners all avoid `S0`.

Then **every** 4-colourable `M` admits a proper 4-colouring whose boundary lies in `S0`. -/
theorem three_cone_farkas_reducible {n r : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (R : RingFace M r ρ) (hr : 2 ≤ r)
    (S0 : (Fin r → Fin 4) → Prop)
    (w₁ w₂ w₃ : (Fin r → Fin 4) → ℤ)
    (hsum_nonpos : ∀ κ : Fin r → Fin 4,
      ProperRingColoring r 4 κ → κ ⟨0, R.pos⟩ = 0 → ¬ S0 κ →
        w₁ κ + w₂ κ + w₃ κ ≤ 0)
    (hcube₁ : ∀ Q : KempeCube r 1, (∀ κ ∈ Q.corners, ¬ S0 κ) → 0 < ∑ κ ∈ Q.corners, w₁ κ)
    (hcube₂ : ∀ Q : KempeCube r 2, (∀ κ ∈ Q.corners, ¬ S0 κ) → 0 < ∑ κ ∈ Q.corners, w₂ κ)
    (hcube₃ : ∀ Q : KempeCube r 3, (∀ κ ∈ Q.corners, ¬ S0 κ) → 0 < ∑ κ ∈ Q.corners, w₃ κ)
    (hcol : ∃ c : Fin n → Fin 4, ∀ u v, M.Adj u v → c u ≠ c v) :
    ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧ S0 (fun i : Fin r => c (ρ i.val)) := by
  by_contra hnone
  push Not at hnone
  obtain ⟨c₀, hc₀⟩ := hcol
  let c₁ : Fin n → Fin 4 := fun v => v4Shift (c₀ (ρ 0)) (c₀ v)
  have hc₁ : ∀ u v, M.Adj u v → c₁ u ≠ c₁ v :=
    fun u v huv heq => hc₀ u v huv (v4Shift_injective _ heq)
  let κ₁ : Fin r → Fin 4 := fun i => c₁ (ρ i.val)
  have hκ₁_0 : κ₁ ⟨0, R.pos⟩ = 0 := v4Shift_self (c₀ (ρ 0))
  have hκ₁_pos : 0 < exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ₁ := by
    unfold exteriorCountVec
    have hmem : c₁ ∈ Finset.univ.filter (fun c : Fin n → Fin 4 =>
        (∀ u v, M.Adj u v → c u ≠ c v) ∧ (∀ i : Fin r, c (ρ i.val) = κ₁ i)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hc₁, fun _ => rfl⟩
    exact Int.natCast_pos.mpr (Finset.card_pos.mpr ⟨c₁, hmem⟩)
  let V4Set := Finset.univ.filter (fun κ : Fin r → Fin 4 => κ ⟨0, R.pos⟩ = 0)
  have hd1 := single_cone_dot_pos M R hr (by decide) (by decide) S0 hnone w₁ hcube₁ κ₁ hκ₁_0 hκ₁_pos
  have hd2 := single_cone_dot_pos M R hr (by decide) (by decide) S0 hnone w₂ hcube₂ κ₁ hκ₁_0 hκ₁_pos
  have hd3 := single_cone_dot_pos M R hr (by decide) (by decide) S0 hnone w₃ hcube₃ κ₁ hκ₁_0 hκ₁_pos
  have htot_pos :
      0 < ∑ κ ∈ V4Set,
        (w₁ κ + w₂ κ + w₃ κ) * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ := by
    have hadd :
        (∑ κ ∈ V4Set, (w₁ κ + w₂ κ + w₃ κ) * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ) =
        (∑ κ ∈ V4Set, w₁ κ * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ) +
        (∑ κ ∈ V4Set, w₂ κ * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ) +
        (∑ κ ∈ V4Set, w₃ κ * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro κ _; ring
    dsimp only [V4Set] at hadd ⊢
    omega
  have htot_nonpos :
      ∑ κ ∈ V4Set,
        (w₁ κ + w₂ κ + w₃ κ) * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ ≤ 0 := by
    apply Finset.sum_nonpos
    intro κ hκ
    have hκ0 : κ ⟨0, R.pos⟩ = 0 := (Finset.mem_filter.mp hκ).2
    by_cases hκ_prop : ProperRingColoring r 4 κ
    · by_cases hS : S0 κ
      · have hx0 : exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ = 0 := by
          unfold exteriorCountVec
          suffices hempty : Finset.univ.filter (fun c : Fin n → Fin 4 =>
              (∀ u v, M.Adj u v → c u ≠ c v) ∧ (∀ i : Fin r, c (ρ i.val) = κ i)) = ∅ by
            rw [hempty]; simp
          rw [Finset.filter_eq_empty_iff]
          intro c _ ⟨hc, hbd⟩
          exact hnone c hc ((funext hbd).symm ▸ hS)
        rw [hx0, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg
          (hsum_nonpos κ hκ_prop hκ0 hS) (exteriorCountVec_nonneg _ _ _ _)
    · have hx0 := exteriorCountVec_eq_zero_of_not_proper M.graph (fun i : Fin r => ρ i.val) 4
        (fun i => ringFace_fin_adj R i) hκ_prop
      rw [hx0, mul_zero]
  omega

end CubeProperties

/-! ## 5. Executable Pure-Kernel Checker (`ColTrie`) & Soundness Bridge -/

/-- Single extension step for `V_4`-quotiented proper 4-colourings (`col[0] = 0`). -/
def stepV4Col4 (pref : List (Fin 4)) : List (List (Fin 4)) :=
  let k := pref.length
  if Nat.beq k 0 then
    [[0]]
  else
    (([0, 1, 2, 3] : List (Fin 4)).filter fun c =>
      !Nat.beq c.val (pref.getD (k - 1) 0).val).map (fun c => pref ++ [c])

/-- Enumerates all `V_4`-quotiented proper 4-colourings of the `r`-ring
(`183` for `r = 6`, `546` for `r = 7`). -/
def genV4RingCols4 (r : ℕ) : List (List (Fin 4)) :=
  (extendSteps stepV4Col4 r).filter fun col =>
    Nat.ble r 1 || !Nat.beq (col.getD (r - 1) 0).val (col.getD 0 0).val

/-- 4-ary radix trie indexed by `List (Fin 4)` for `O(r)` in-kernel certificate lookup. -/
inductive ColTrie (α : Type)
  | empty
  | leaf (val : α)
  | node (b0 b1 b2 b3 : ColTrie α)

/-- `O(r)` lookup in `ColTrie`. -/
def ColTrie.lookup {α : Type} (dflt : α) : ColTrie α → List (Fin 4) → α
  | .empty, _ => dflt
  | .leaf v, [] => v
  | .leaf _, _ :: _ => dflt
  | .node _ _ _ _, [] => dflt
  | .node b0 b1 b2 b3, c :: cs =>
    if Nat.beq c.val 0 then lookup dflt b0 cs
    else if Nat.beq c.val 1 then lookup dflt b1 cs
    else if Nat.beq c.val 2 then lookup dflt b2 cs
    else lookup dflt b3 cs

/-- Inserts `(key, v)` into `ColTrie`. -/
def ColTrie.insert {α : Type} : ColTrie α → List (Fin 4) → α → ColTrie α
  | _, [], v => .leaf v
  | t, c :: cs, v =>
    match t with
    | .node b0 b1 b2 b3 =>
      if Nat.beq c.val 0 then .node (insert b0 cs v) b1 b2 b3
      else if Nat.beq c.val 1 then .node b0 (insert b1 cs v) b2 b3
      else if Nat.beq c.val 2 then .node b0 b1 (insert b2 cs v) b3
      else .node b0 b1 b2 (insert b3 cs v)
    | _ =>
      if Nat.beq c.val 0 then .node (insert .empty cs v) .empty .empty .empty
      else if Nat.beq c.val 1 then .node .empty (insert .empty cs v) .empty .empty
      else if Nat.beq c.val 2 then .node .empty .empty (insert .empty cs v) .empty
      else .node .empty .empty .empty (insert .empty cs v)

/-- Populates the `(inS0, w1, w2, -(w1 + w2))` trie across `cols`. -/
def buildCertTrieAux (m : ℕ) (ra ia : List (List ℕ)) :
    List (List (Fin 4)) → List ℤ → List ℤ →
      ColTrie (Bool × ℤ × ℤ × ℤ) → ColTrie (Bool × ℤ × ℤ × ℤ)
  | c :: cs, u1 :: u1s, u2 :: u2s, acc =>
    let inS0 := extendsPatchList m ra ia c
    buildCertTrieAux m ra ia cs u1s u2s (acc.insert c (inS0, u1, u2, -(u1 + u2)))
  | _, _, _, acc => acc

/-- Precomputes `(arcRegions, K)` pairs for all `0 ≤ p ≤ maxP`. -/
def precomputeMatchings (maxP : ℕ) : List (List (List ℕ × ℕ)) :=
  (List.range (maxP + 1)).map fun p =>
    (DCheck.ncm (2 * p) (List.range (2 * p))).map fun M_cat =>
      let K := (DCheck.faceReps M_cat (2 * p)).length - 1
      ((DCheck.arcRegions (2 * p) M_cat).toList, K)

/-- Pure constructor-level strict positivity check on `ℤ`. -/
def intPosB : ℤ → Bool
  | .ofNat (_ + 1) => true
  | _ => false

/-- Checks every surviving Catalan `θ`-cube (`θ ∈ {1, 2, 3}`) against `trie`. -/
def checkThreeConeAll (r : ℕ) (cols : List (List (Fin 4)))
    (mt : List (List (List ℕ × ℕ))) (trie : ColTrie (Bool × ℤ × ℤ × ℤ)) : Bool :=
  cols.all fun c =>
    ([1, 2, 3] : List ℕ).all fun θ =>
      let T := listTransitions r θ c
      let p := T.length / 2
      let mList := mt.getD p []
      mList.all fun (lab, K) =>
        let masks := List.range (2 ^ K)
        (masks.any fun s =>
          (trie.lookup (false, 0, 0, 0) (listCubeCorner r θ c T lab s)).1) ||
        intPosB ((masks.map fun s =>
          let (_, v1, v2, v3) := trie.lookup (false, 0, 0, 0) (listCubeCorner r θ c T lab s)
          if Nat.beq θ 1 then v1 else if Nat.beq θ 2 then v2 else v3).sum)

/-- **Executable Static Three-Cone Farkas Certificate Checker**:
Given `(r, m, ra, ia)` and two integer weight lists `w1, w2` over `genV4RingCols4 r`
(implicitly setting `w3 := -(w1 + w2)` so `w1 + w2 + w3 = 0` everywhere), verifies that
for every `θ ∈ {1, 2, 3}` and every Catalan `θ`-cube whose corners all fail `extendsPatchList`,
the cube sum of `w_θ` is strictly positive (`> 0`). -/
def checkThreeConeFarkasCert (r m : ℕ) (ra ia : List (List ℕ)) (w1 w2 : List ℤ) : Bool :=
  let cols := genV4RingCols4 r
  Nat.beq w1.length cols.length &&
  Nat.beq w2.length cols.length &&
  checkThreeConeAll r cols (precomputeMatchings (r / 2))
    (buildCertTrieAux m ra ia cols w1 w2 ColTrie.empty)

section ThreeConeSoundnessBridge
attribute [local instance] Classical.propDecidable

private theorem take_succ_ofFn_local {α : Type} {r : ℕ} (f : Fin r → α) {k : ℕ} (hk : k + 1 ≤ r) :
    (List.ofFn f).take (k + 1) = (List.ofFn f).take k ++ [f ⟨k, hk⟩] := by
  have hk_lt : k < (List.ofFn f).length := by rw [List.length_ofFn]; omega
  rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some, List.getElem_ofFn]

private theorem getD_take_ofFn_local {α : Type} (dflt : α) {r : ℕ} (f : Fin r → α)
    {k : ℕ} (hk : k ≤ r) {i : ℕ} (hi : i < k) :
    ((List.ofFn f).take k).getD i dflt = f ⟨i, Nat.lt_of_lt_of_le hi hk⟩ := by
  have hlen : i < ((List.ofFn f).take k).length := by
    rw [List.length_take, List.length_ofFn]; omega
  rw [getD_eq_getElem_local _ dflt hlen, List.getElem_take, List.getElem_ofFn]

/-- Completeness of `genV4RingCols4`: every `V_4`-quotiented proper `r`-ring colouring (`2 ≤ r`)
appears in `genV4RingCols4 r`. -/
theorem ofFn_mem_genV4RingCols4 {r : ℕ} (hr : 2 ≤ r) {κ : Fin r → Fin 4}
    (hκ : V4ProperRingCol r κ) :
    List.ofFn κ ∈ genV4RingCols4 r := by
  have hstep : ∀ k (hk : k ≤ r), (List.ofFn κ).take k ∈ extendSteps stepV4Col4 k := by
    intro k
    induction k with
    | zero => intro _; simp [extendSteps]
    | succ k ih =>
      intro hk
      rw [take_succ_ofFn_local κ hk]
      simp only [extendSteps, List.mem_flatMap]
      refine ⟨(List.ofFn κ).take k, ih (by omega), ?_⟩
      unfold stepV4Col4
      have hlen : ((List.ofFn κ).take k).length = k := by
        rw [List.length_take, List.length_ofFn]; omega
      rw [hlen]
      by_cases hk0 : k = 0
      · subst hk0
        simp [hκ.2 hk]
      · rw [ite_eq_right (by rw [nat_beq_false hk0]; decide)]
        rw [List.mem_map]
        refine ⟨κ ⟨k, hk⟩, ?_, rfl⟩
        rw [List.mem_filter]
        have hfin4 : ∀ x : Fin 4, x ∈ ([0, 1, 2, 3] : List (Fin 4)) := by decide
        refine ⟨hfin4 _, ?_⟩
        rw [getD_take_ofFn_local 0 κ (by omega) (by omega : k - 1 < k), Bool.not_eq_true']
        apply nat_beq_false
        intro heq
        have hadj := hκ.1 ⟨k - 1, by omega⟩
        have hmod : (k - 1 + 1) % r = k := by
          rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk]
        exact hadj (Fin.ext (by simpa [hmod] using heq.symm))
  have hfull : List.ofFn κ ∈ extendSteps stepV4Col4 r := by
    have h := hstep r le_rfl
    rwa [List.take_of_length_le (by rw [List.length_ofFn])] at h
  unfold genV4RingCols4
  rw [List.mem_filter]
  refine ⟨hfull, Bool.or_inr ?_⟩
  rw [getD_ofFn κ 0 (by omega), getD_ofFn κ 0 (by omega), Bool.not_eq_true']
  apply nat_beq_false
  intro heq
  have hlast := hκ.1 ⟨r - 1, by omega⟩
  have hmod : (r - 1 + 1) % r = 0 := by
    rw [show r - 1 + 1 = r by omega, Nat.mod_self]
  exact hlast (Fin.ext (by simpa [hmod] using heq))

/-- Structural invariant on `ColTrie`: every leaf has `v3 = -(v1 + v2)`. -/
def ColTrie.SumZero : ColTrie (Bool × ℤ × ℤ × ℤ) → Prop
  | .empty => True
  | .leaf (_, v1, v2, v3) => v3 = -(v1 + v2)
  | .node b0 b1 b2 b3 => SumZero b0 ∧ SumZero b1 ∧ SumZero b2 ∧ SumZero b3

private theorem colTrie_insert_sumZero {t : ColTrie (Bool × ℤ × ℤ × ℤ)} (ht : t.SumZero)
    (key : List (Fin 4)) (b : Bool) (u1 u2 : ℤ) :
    (t.insert key (b, u1, u2, -(u1 + u2))).SumZero := by
  induction key generalizing t with
  | nil => rfl
  | cons c cs ih =>
    cases t with
    | empty =>
      unfold ColTrie.insert
      split_ifs <;> exact ⟨by first | exact ih trivial | trivial,
        by first | exact ih trivial | trivial,
        by first | exact ih trivial | trivial,
        by first | exact ih trivial | trivial⟩
    | leaf _ =>
      unfold ColTrie.insert
      split_ifs <;> exact ⟨by first | exact ih trivial | trivial,
        by first | exact ih trivial | trivial,
        by first | exact ih trivial | trivial,
        by first | exact ih trivial | trivial⟩
    | node b0 b1 b2 b3 =>
      obtain ⟨h0, h1, h2, h3⟩ := ht
      unfold ColTrie.insert
      split_ifs
      · exact ⟨ih h0, h1, h2, h3⟩
      · exact ⟨h0, ih h1, h2, h3⟩
      · exact ⟨h0, h1, ih h2, h3⟩
      · exact ⟨h0, h1, h2, ih h3⟩

private theorem colTrie_lookup_sumZero {t : ColTrie (Bool × ℤ × ℤ × ℤ)} (ht : t.SumZero)
    (key : List (Fin 4)) :
    let (_, v1, v2, v3) := t.lookup (false, 0, 0, 0) key
    v3 = -(v1 + v2) := by
  induction key generalizing t with
  | nil =>
    cases t with
    | empty => simp [ColTrie.lookup]
    | leaf v => exact ht
    | node _ _ _ _ => simp [ColTrie.lookup]
  | cons c cs ih =>
    cases t with
    | empty => simp [ColTrie.lookup]
    | leaf _ => simp [ColTrie.lookup]
    | node b0 b1 b2 b3 =>
      obtain ⟨h0, h1, h2, h3⟩ := ht
      unfold ColTrie.lookup
      split_ifs
      · exact ih h0
      · exact ih h1
      · exact ih h2
      · exact ih h3

/-- Structural soundness invariant on `ColTrie`: any leaf with `.1 = true` at path `pref`
satisfies `extendsPatchList m ra ia pref = true`. -/
def ColTrie.SoundS0 (m : ℕ) (ra ia : List (List ℕ)) :
    List (Fin 4) → ColTrie (Bool × ℤ × ℤ × ℤ) → Prop
  | _, .empty => True
  | pref, .leaf (b, _, _, _) => b = true → extendsPatchList m ra ia pref = true
  | pref, .node b0 b1 b2 b3 =>
    SoundS0 m ra ia (pref ++ [0]) b0 ∧
    SoundS0 m ra ia (pref ++ [1]) b1 ∧
    SoundS0 m ra ia (pref ++ [2]) b2 ∧
    SoundS0 m ra ia (pref ++ [3]) b3

private theorem fin4_val_cases (c : Fin 4) :
    (Nat.beq c.val 0 = true ∧ c = 0) ∨
    (Nat.beq c.val 0 = false ∧ Nat.beq c.val 1 = true ∧ c = 1) ∨
    (Nat.beq c.val 0 = false ∧ Nat.beq c.val 1 = false ∧ Nat.beq c.val 2 = true ∧ c = 2) ∨
    (Nat.beq c.val 0 = false ∧ Nat.beq c.val 1 = false ∧ Nat.beq c.val 2 = false ∧ c = 3) := by
  revert c; decide

private theorem colTrie_insert_soundS0 {m : ℕ} {ra ia : List (List ℕ)}
    (key : List (Fin 4)) :
    ∀ (pref : List (Fin 4)) (t : ColTrie (Bool × ℤ × ℤ × ℤ)),
      ColTrie.SoundS0 m ra ia pref t →
      ∀ (u1 u2 : ℤ),
        ColTrie.SoundS0 m ra ia pref
          (t.insert key (extendsPatchList m ra ia (pref ++ key), u1, u2, -(u1 + u2))) := by
  induction key with
  | nil =>
    intro pref t _ u1 u2
    simp [ColTrie.insert, ColTrie.SoundS0]
  | cons c cs ih =>
    intro pref t ht u1 u2
    have hassoc : (pref ++ [c]) ++ cs = pref ++ c :: cs := by simp
    cases t with
    | empty =>
      rcases fin4_val_cases c with ⟨hb0, rfl⟩ | ⟨hb0, hb1, rfl⟩ | ⟨hb0, hb1, hb2, rfl⟩ | ⟨hb0, hb1, hb2, rfl⟩
      · simp only [ColTrie.insert, hb0, ↓reduceIte, ColTrie.SoundS0]
        exact ⟨hassoc ▸ ih (pref ++ [0]) .empty trivial u1 u2, trivial, trivial, trivial⟩
      · simp only [ColTrie.insert, hb0, hb1, Bool.false_eq_true, ↓reduceIte, ColTrie.SoundS0]
        exact ⟨trivial, hassoc ▸ ih (pref ++ [1]) .empty trivial u1 u2, trivial, trivial⟩
      · simp only [ColTrie.insert, hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte, ColTrie.SoundS0]
        exact ⟨trivial, trivial, hassoc ▸ ih (pref ++ [2]) .empty trivial u1 u2, trivial⟩
      · simp only [ColTrie.insert, hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte, ColTrie.SoundS0]
        exact ⟨trivial, trivial, trivial, hassoc ▸ ih (pref ++ [3]) .empty trivial u1 u2⟩
    | leaf _ =>
      rcases fin4_val_cases c with ⟨hb0, rfl⟩ | ⟨hb0, hb1, rfl⟩ | ⟨hb0, hb1, hb2, rfl⟩ | ⟨hb0, hb1, hb2, rfl⟩
      · simp only [ColTrie.insert, hb0, ↓reduceIte, ColTrie.SoundS0]
        exact ⟨hassoc ▸ ih (pref ++ [0]) .empty trivial u1 u2, trivial, trivial, trivial⟩
      · simp only [ColTrie.insert, hb0, hb1, Bool.false_eq_true, ↓reduceIte, ColTrie.SoundS0]
        exact ⟨trivial, hassoc ▸ ih (pref ++ [1]) .empty trivial u1 u2, trivial, trivial⟩
      · simp only [ColTrie.insert, hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte, ColTrie.SoundS0]
        exact ⟨trivial, trivial, hassoc ▸ ih (pref ++ [2]) .empty trivial u1 u2, trivial⟩
      · simp only [ColTrie.insert, hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte, ColTrie.SoundS0]
        exact ⟨trivial, trivial, trivial, hassoc ▸ ih (pref ++ [3]) .empty trivial u1 u2⟩
    | node b0 b1 b2 b3 =>
      obtain ⟨h0, h1, h2, h3⟩ := ht
      rcases fin4_val_cases c with ⟨hb0, rfl⟩ | ⟨hb0, hb1, rfl⟩ | ⟨hb0, hb1, hb2, rfl⟩ | ⟨hb0, hb1, hb2, rfl⟩
      · simp only [ColTrie.insert, hb0, ↓reduceIte, ColTrie.SoundS0]
        exact ⟨hassoc ▸ ih (pref ++ [0]) b0 h0 u1 u2, h1, h2, h3⟩
      · simp only [ColTrie.insert, hb0, hb1, Bool.false_eq_true, ↓reduceIte, ColTrie.SoundS0]
        exact ⟨h0, hassoc ▸ ih (pref ++ [1]) b1 h1 u1 u2, h2, h3⟩
      · simp only [ColTrie.insert, hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte, ColTrie.SoundS0]
        exact ⟨h0, h1, hassoc ▸ ih (pref ++ [2]) b2 h2 u1 u2, h3⟩
      · simp only [ColTrie.insert, hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte, ColTrie.SoundS0]
        exact ⟨h0, h1, h2, hassoc ▸ ih (pref ++ [3]) b3 h3 u1 u2⟩

private theorem colTrie_lookup_soundS0 {m : ℕ} {ra ia : List (List ℕ)}
    (key : List (Fin 4)) :
    ∀ (pref : List (Fin 4)) {t : ColTrie (Bool × ℤ × ℤ × ℤ)},
      ColTrie.SoundS0 m ra ia pref t →
      (t.lookup (false, 0, 0, 0) key).1 = true →
      extendsPatchList m ra ia (pref ++ key) = true := by
  induction key with
  | nil =>
    intro pref t ht htrue
    cases t with
    | empty => cases htrue
    | leaf v => simpa using ht htrue
    | node _ _ _ _ => cases htrue
  | cons c cs ih =>
    intro pref t ht htrue
    have hassoc : (pref ++ [c]) ++ cs = pref ++ c :: cs := by simp
    cases t with
    | empty => cases htrue
    | leaf _ => cases htrue
    | node b0 b1 b2 b3 =>
      obtain ⟨h0, h1, h2, h3⟩ := ht
      rcases fin4_val_cases c with ⟨hb0, rfl⟩ | ⟨hb0, hb1, rfl⟩ | ⟨hb0, hb1, hb2, rfl⟩ | ⟨hb0, hb1, hb2, rfl⟩
      · simp only [ColTrie.lookup, hb0, ↓reduceIte] at htrue
        exact hassoc ▸ ih (pref ++ [0]) h0 htrue
      · simp only [ColTrie.lookup, hb0, hb1, Bool.false_eq_true, ↓reduceIte] at htrue
        exact hassoc ▸ ih (pref ++ [1]) h1 htrue
      · simp only [ColTrie.lookup, hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte] at htrue
        exact hassoc ▸ ih (pref ++ [2]) h2 htrue
      · simp only [ColTrie.lookup, hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte] at htrue
        exact hassoc ▸ ih (pref ++ [3]) h3 htrue

private theorem buildCertTrieAux_inv (m : ℕ) (ra ia : List (List ℕ)) :
    ∀ (cs : List (List (Fin 4))) (w1 w2 : List ℤ) (acc : ColTrie (Bool × ℤ × ℤ × ℤ)),
      acc.SumZero → ColTrie.SoundS0 m ra ia [] acc →
      (buildCertTrieAux m ra ia cs w1 w2 acc).SumZero ∧
      ColTrie.SoundS0 m ra ia [] (buildCertTrieAux m ra ia cs w1 w2 acc)
  | [], _, _, acc, hz, hs => ⟨hz, hs⟩
  | _ :: _, [], _, acc, hz, hs => ⟨hz, hs⟩
  | _ :: _, _ :: _, [], acc, hz, hs => ⟨hz, hs⟩
  | c :: cs, u1 :: u1s, u2 :: u2s, acc, hz, hs => by
    unfold buildCertTrieAux
    exact buildCertTrieAux_inv m ra ia cs u1s u2s _
      (colTrie_insert_sumZero hz c _ u1 u2)
      (by simpa using colTrie_insert_soundS0 c [] acc hs u1 u2)

private theorem intPosB_iff (z : ℤ) : intPosB z = true ↔ 0 < z := by
  cases z with
  | ofNat k =>
    cases k with
    | zero => simp [intPosB]
    | succ k' => simp [intPosB]
  | negSucc _ => simp [intPosB]

private theorem list_sum_map_range (f : ℕ → ℤ) :
    ∀ m, ((List.range m).map f).sum = ∑ s ∈ Finset.range m, f s
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Finset.sum_range_succ, list_sum_map_range f m]

/-- **MASTER SOUNDNESS BRIDGE FOR STATIC THREE-CONE FARKAS CERTIFICATES**:
Whenever `checkThreeConeFarkasCert r m ra ia w1 w2 = true` (`2 ≤ r`), **every** 4-colourable
spherical map `M : SphericalMap n` around an `r`-ring face `R : RingFace M r ρ` admits a proper
4-colouring extending into `(ra, ia)`—proved via `three_cone_farkas_reducible` with **zero
iterative Kempe rounds**. -/
theorem reducible_of_three_cone_farkas_cert {n r m : ℕ} (hr : 2 ≤ r)
    {ra ia : List (List ℕ)} {w1 w2 : List ℤ}
    (hcert : checkThreeConeFarkasCert r m ra ia w1 w2 = true)
    (M : SphericalMap n) {ρ : ℕ → Fin n} (R : RingFace M r ρ)
    (hcol : ∃ c : Fin n → Fin 4, ∀ u v, M.Adj u v → c u ≠ c v) :
    ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧
      ExtendsPatch r m ra ia (fun i : Fin r => c (ρ i.val)) := by
  let cols := genV4RingCols4 r
  let mt := precomputeMatchings (r / 2)
  let trie := buildCertTrieAux m ra ia cols w1 w2 ColTrie.empty
  obtain ⟨htrie_zero, htrie_s0⟩ := buildCertTrieAux_inv m ra ia cols w1 w2 ColTrie.empty trivial trivial
  unfold checkThreeConeFarkasCert at hcert
  simp only [Bool.and_eq_true] at hcert
  have hall : checkThreeConeAll r cols mt trie = true := hcert.2
  unfold checkThreeConeAll at hall
  rw [List.all_eq_true] at hall
  let wVec (θ : ℕ) (κ : Fin r → Fin 4) : ℤ :=
    let (_, v1, v2, v3) := trie.lookup (false, 0, 0, 0) (List.ofFn κ)
    if Nat.beq θ 1 then v1 else if Nat.beq θ 2 then v2 else v3
  have hcube_gen : ∀ θ : ℕ, θ ∈ ([1, 2, 3] : List ℕ) →
      ∀ Q : KempeCube r θ, (∀ κ ∈ Q.corners, ¬ ExtendsPatch r m ra ia κ) →
        0 < ∑ κ ∈ Q.corners, wVec θ κ := by
    intro θ hθ_mem Q hQ_surv
    have hθ_bounds : 1 ≤ θ ∧ θ ≤ 3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ_mem
      rcases hθ_mem with rfl | rfl | rfl <;> omega
    obtain ⟨κ₀, hκ₀, M_cat, hM_mem, hQ_eq⟩ := Q.property
    have hc_mem : List.ofFn κ₀ ∈ cols := ofFn_mem_genV4RingCols4 hr hκ₀
    have hc_ok := hall (List.ofFn κ₀) hc_mem
    rw [List.all_eq_true] at hc_ok
    have hθ_ok := hc_ok θ hθ_mem
    dsimp only at hθ_ok
    rw [List.all_eq_true] at hθ_ok
    set T := listTransitions r θ (List.ofFn κ₀)
    have hT_even : T.length % 2 = 0 := by
      dsimp only [T]
      rw [listTransitions_ofFn_eq_TL κ₀]
      exact DCheck.R2.TL_even r θ (ringNatSeq κ₀) (ringNatSeq_lt κ₀) hθ_bounds.1 hθ_bounds.2 (by omega)
    have hT_le : T.length ≤ r := by
      unfold T listTransitions
      exact (List.length_filter_le _ _).trans (by simp)
    let p := T.length / 2
    have hp_eq : 2 * p = T.length := by omega
    have hp_lt : p < r / 2 + 1 := by omega
    let K := (DCheck.faceReps M_cat T.length).length - 1
    let lab := (DCheck.arcRegions T.length M_cat).toList
    have hmList_mem : (lab, K) ∈ mt.getD p [] := by
      have hmt_len : p < mt.length := by simp [mt, precomputeMatchings]; omega
      rw [getD_eq_getElem_local mt [] hmt_len]
      simp only [mt, precomputeMatchings, List.getElem_map, List.getElem_range]
      rw [List.mem_map]
      refine ⟨M_cat, ?_, ?_⟩
      · rwa [hp_eq]
      · simp only [hp_eq]; rfl
    have hpair_ok := hθ_ok (lab, K) hmList_mem
    dsimp only at hpair_ok
    rw [Bool.or_eq_true, List.any_eq_true] at hpair_ok
    rcases hpair_ok with ⟨s, hs_mem, hs_s0⟩ | hpos_sum
    · exfalso
      have hs_lt : s < 2 ^ K := List.mem_range.mp hs_mem
      have hcorner_eq : listCubeCorner r θ (List.ofFn κ₀) T lab s =
          List.ofFn (cubeCorner κ₀ θ M_cat s) :=
        (ofFn_cubeCorner_eq_listCubeCorner κ₀ M_cat s).symm
      rw [hcorner_eq] at hs_s0
      have hext_list : extendsPatchList m ra ia (List.ofFn (cubeCorner κ₀ θ M_cat s)) = true := by
        simpa using colTrie_lookup_soundS0 (List.ofFn (cubeCorner κ₀ θ M_cat s)) [] htrie_s0 hs_s0
      have hext_sem := extendsPatch_of_extendsPatchList hext_list
      have hcorner_in : cubeCorner κ₀ θ M_cat s ∈ Q.corners := by
        rw [KempeCube.corners, hQ_eq]
        unfold cubeCornerFinset
        dsimp only
        exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs_lt, rfl⟩
      exact hQ_surv _ hcorner_in hext_sem
    · rw [intPosB_iff] at hpos_sum
      rw [KempeCube.corners, hQ_eq, sum_cubeCornerFinset_eq_sum_range hθ_bounds.1 hθ_bounds.2]
      dsimp only
      rw [← list_sum_map_range]
      convert hpos_sum using 2
      apply List.map_congr_left
      intro s _
      rw [← ofFn_cubeCorner_eq_listCubeCorner κ₀ M_cat s]
  apply three_cone_farkas_reducible M R hr (ExtendsPatch r m ra ia) (wVec 1) (wVec 2) (wVec 3)
  · intro κ _ _ _
    have hz := colTrie_lookup_sumZero htrie_zero (List.ofFn κ)
    change (let (_, v1, _, _) := trie.lookup (false, 0, 0, 0) (List.ofFn κ); v1) +
      (let (_, _, v2, _) := trie.lookup (false, 0, 0, 0) (List.ofFn κ); v2) +
      (let (_, _, _, v3) := trie.lookup (false, 0, 0, 0) (List.ofFn κ); v3) ≤ 0
    rcases e : trie.lookup (false, 0, 0, 0) (List.ofFn κ) with ⟨_, v1, v2, v3⟩
    rw [e] at hz
    dsimp only at hz ⊢
    omega
  · exact hcube_gen 1 (by simp)
  · exact hcube_gen 2 (by simp)
  · exact hcube_gen 3 (by simp)
  · exact hcol

end ThreeConeSoundnessBridge

/-! ## 6. Concrete Static Certificates & End-to-End Proofs for Birkhoff's Diamond (`r = 6`)
       and the Unique 7-Ring (`r = 7`) -/

/-- Exact integer weight vector `w₁` on the `183` `V_4`-quotiented 6-ring colourings for
Birkhoff's Diamond (`cf_0`, `r = 6`, `m = 4`; `max |w₁| = 15`, `34` nonzeros). -/
def birkhoffW1 : List ℤ := [
  1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0,
  -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -14, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0,
  0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 15, 0, -6, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, -5, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0,
  0, 0, -1, 0, 0, -3, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 0, 0, 0, 0, -8, 0, 0
]

/-- Exact integer weight vector `w₂` on the `183` `V_4`-quotiented 6-ring colourings for
Birkhoff's Diamond (`cf_0`, `r = 6`, `m = 4`; `max |w₂| = 9`, `32` nonzeros; `w₃ := -(w₁ + w₂)`). -/
def birkhoffW2 : List ℤ := [
  0, 1, -9, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1,
  0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 1, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, -1, 0, 1, 1, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0,
  -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
  0, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0,
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
/-- **In-Kernel Static Three-Cone Farkas Certificate Verification for Birkhoff's Diamond (`cf_0`, `r = 6`)**:
Verifies all surviving Catalan `1`-, `2`-, and `3`-cubes (`26` surviving cubes per `θ`) inside
Lean 4's C++ kernel (`0` `native_decide`). -/
theorem birkhoff_three_cone_farkas_cert_ok :
    checkThreeConeFarkasCert 6 4 birkhoffRA birkhoffIA birkhoffW1 birkhoffW2 = true := by
  decide +kernel

/-- **END-TO-END STATIC THREE-CONE FARKAS REDUCIBILITY OF BIRKHOFF'S DIAMOND (`cf_0`, `r = 6`, `m = 4`)**:
Every 4-colourable spherical map `M` around a 6-ring face `R : RingFace M 6 ρ` admits a proper
4-colouring extending into Birkhoff's 4-vertex diamond—proved with **zero iterative Kempe rounds**,
**zero `sorry`**, and **zero `native_decide`**. -/
theorem birkhoff_reducible_three_cone_farkas {n : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (R : RingFace M 6 ρ)
    (hcol : ∃ c : Fin n → Fin 4, ∀ u v, M.Adj u v → c u ≠ c v) :
    ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧
      ExtendsPatch 6 4 birkhoffRA birkhoffIA (fun i : Fin 6 => c (ρ i.val)) :=
  reducible_of_three_cone_farkas_cert (by omega) birkhoff_three_cone_farkas_cert_ok M R hcol

/-- Exact integer weight vector `w₁` on the `546` `V_4`-quotiented 7-ring colourings for the
Unique Reducible 7-Ring (`cf_1`, `r = 7`, `m = 4`; `max |w₁| = 23`, `99` nonzeros). -/
def sevenRingW1 : List ℤ := [
  1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, -22, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0,
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 7, 1, 0, 0, 14, 0, 0, 0, 0, 0, 1, 0, 0, 0,
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0,
  0, 0, 0, 1, -1, 0, 0, -1, -9, 11, 0, 2, 0, 1, 0, 0, 1, -6, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, -13, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -4,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1,
  -16, 16, 0, -14, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0,
  3, 0, 1, 0, 1, 0, 0, 0, 0, 0, -17, 10, 0, 0, -1, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1, 0, 0, 0, -9, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0,
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0,
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, -8,
  1, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 1, 0, 0, -2,
  0, -18, 1, 0, 0, 0, 1, -3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 18, 0, -1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -23, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0
]

/-- Exact integer weight vector `w₂` on the `546` `V_4`-quotiented 7-ring colourings for the
Unique Reducible 7-Ring (`cf_1`, `r = 7`, `m = 4`; `max |w₂| = 9`, `96` nonzeros; `w₃ := -(w₁ + w₂)`). -/
def sevenRingW2 : List ℤ := [
  2, -7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0,
  0, 5, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -7, 2, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 1, 3, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1,
  0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1,
  0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, -1, -1,
  0, 1, 1, 6, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, -5, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0,
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 2, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0,
  1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0, -1, 0,
  0, 0, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0,
  0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
  0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0,
  0, -1, 0, 0, 0, -1, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
  0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 9, 0
]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
/-- **In-Kernel Static Three-Cone Farkas Certificate Verification for the Unique 7-Ring (`cf_1`, `r = 7`)**:
Verifies all surviving Catalan `1`-, `2`-, and `3`-cubes (`86` surviving cubes per `θ`) inside
Lean 4's C++ kernel (`0` `native_decide`). -/
theorem seven_ring_three_cone_farkas_cert_ok :
    checkThreeConeFarkasCert 7 4 sevenRingRA sevenRingIA sevenRingW1 sevenRingW2 = true := by
  decide +kernel

/-- **END-TO-END STATIC THREE-CONE FARKAS REDUCIBILITY OF THE UNIQUE 7-RING (`cf_1`, `r = 7`, `m = 4`)**:
Every 4-colourable spherical map `M` around a 7-ring face `R : RingFace M 7 ρ` admits a proper
4-colouring extending into `cf_1`'s 4-vertex interior—proved with **zero iterative Kempe rounds**,
**zero `sorry`**, and **zero `native_decide`**. -/
theorem seven_ring_reducible_three_cone_farkas {n : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (R : RingFace M 7 ρ)
    (hcol : ∃ c : Fin n → Fin 4, ∀ u v, M.Adj u v → c u ≠ c v) :
    ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧
      ExtendsPatch 7 4 sevenRingRA sevenRingIA (fun i : Fin 7 => c (ρ i.val)) :=
  reducible_of_three_cone_farkas_cert (by omega) seven_ring_three_cone_farkas_cert_ok M R hcol

/-! ## 7. Closed-Form Equivalence: Every `k`-Round Iterative Kempe Reduction Collapses to Static 0-Round Three-Cone Farkas -/

/-- Explicit closed-form base-`2 · 4^r` integer weight converting any `k`-round iterative Kempe
elimination witness `(level, winPair)` into a static 0-round `TwoConeFarkas` triple `(w₁, w₂, w₃)`
with `w₁ + w₂ + w₃ = 0` identically and strict positivity on all surviving Catalan cubes. -/
def levelFarkasWeight (r k : ℕ) (level winPair : (Fin r → Fin 4) → ℕ)
    (θ : ℕ) (κ : Fin r → Fin 4) : ℤ :=
  let B : ℤ := 2 * (Fintype.card (Fin r → Fin 4) : ℤ)
  if winPair κ = θ then -2 * B ^ (k - level κ) else B ^ (k - level κ)

theorem levelFarkasWeight_sum_zero {r k : ℕ} {level winPair : (Fin r → Fin 4) → ℕ}
    {κ : Fin r → Fin 4} (hwin : winPair κ = 1 ∨ winPair κ = 2 ∨ winPair κ = 3) :
    levelFarkasWeight r k level winPair 1 κ +
    levelFarkasWeight r k level winPair 2 κ +
    levelFarkasWeight r k level winPair 3 κ = 0 := by
  rcases hwin with h1 | h2 | h3
  · simp [levelFarkasWeight, h1]; ring
  · simp [levelFarkasWeight, h2]; ring
  · simp [levelFarkasWeight, h3]; ring

theorem levelFarkasWeight_cube_pos {r k θ : ℕ} {S0 : (Fin r → Fin 4) → Prop}
    {level winPair : (Fin r → Fin 4) → ℕ}
    (hlevel_le : ∀ κ, ¬ S0 κ → level κ ≤ k)
    (hstep : ∀ κ, ¬ S0 κ → winPair κ = θ →
      ∀ Q : KempeCube r θ, κ ∈ Q.corners → (∀ κ' ∈ Q.corners, ¬ S0 κ') →
        ∃ κ' ∈ Q.corners, level κ' < level κ)
    (Q : KempeCube r θ) (hQ_surv : ∀ κ ∈ Q.corners, ¬ S0 κ) :
    0 < ∑ κ ∈ Q.corners, levelFarkasWeight r k level winPair θ κ := by
  classical
  obtain ⟨κ₀, _, M_cat, _, hQ_eq⟩ := Q.property
  have h0_in : κ₀ ∈ Q.corners := by
    rw [KempeCube.corners, hQ_eq]
    exact mem_cubeCornerFinset_self κ₀ θ M_cat
  have hne : Q.corners.Nonempty := ⟨κ₀, h0_in⟩
  let img := Q.corners.image level
  have himg_ne : img.Nonempty := hne.image level
  let t_min := img.min' himg_ne
  obtain ⟨κ_star, hκ_star_in, hκ_star_eq⟩ := Finset.mem_image.mp (Finset.min'_mem img himg_ne)
  have ht_le : ∀ κ ∈ Q.corners, t_min ≤ level κ :=
    fun κ hκ => Finset.min'_le img (level κ) (Finset.mem_image_of_mem level hκ)
  have ht_le_k : t_min ≤ k := by
    have h1 := hlevel_le κ_star (hQ_surv κ_star hκ_star_in)
    have h2 : level κ_star = t_min := hκ_star_eq
    omega
  have hnot_win_at_min : ∀ κ ∈ Q.corners, level κ = t_min → winPair κ ≠ θ := by
    intro κ hκ hlev heq_win
    obtain ⟨κ', hκ'_in, hlt⟩ := hstep κ (hQ_surv κ hκ) heq_win Q hκ hQ_surv
    have := ht_le κ' hκ'_in
    omega
  have hN_pos : 0 < Fintype.card (Fin r → Fin 4) := Fintype.card_pos
  set B : ℤ := 2 * (Fintype.card (Fin r → Fin 4) : ℤ)
  have hB_pos : 0 < B := by dsimp [B]; omega
  rw [← Finset.add_sum_erase _ _ hκ_star_in]
  by_cases hk_le : k ≤ t_min
  · have hstar_one : levelFarkasWeight r k level winPair θ κ_star = 1 := by
      have hnw := hnot_win_at_min κ_star hκ_star_in hκ_star_eq
      have hexp : k - level κ_star = 0 := by omega
      simp [levelFarkasWeight, hnw, hexp]
    have hrest_nn : 0 ≤ ∑ κ ∈ Q.corners.erase κ_star, levelFarkasWeight r k level winPair θ κ := by
      apply Finset.sum_nonneg
      intro κ hκ_er
      have hκ_in := Finset.mem_of_mem_erase hκ_er
      have h1 := ht_le κ hκ_in
      have h2 := hlevel_le κ (hQ_surv κ hκ_in)
      have hlev : level κ = t_min := by omega
      have hnw := hnot_win_at_min κ hκ_in hlev
      have hexp : k - level κ = 0 := by omega
      simp [levelFarkasWeight, hnw, hexp]
    omega
  · let e : ℕ := k - 1 - t_min
    have hBe_pos : 0 < B ^ e := pow_pos hB_pos e
    have hstar_val : levelFarkasWeight r k level winPair θ κ_star = B * B ^ e := by
      have hnw := hnot_win_at_min κ_star hκ_star_in hκ_star_eq
      have hexp : k - level κ_star = e + 1 := by omega
      simp only [levelFarkasWeight, ite_eq_right_iff.mpr (fun h => (hnw h).elim)]
      change B ^ (k - level κ_star) = B * B ^ e
      rw [hexp, pow_succ']
    have hterm_lb : ∀ κ ∈ Q.corners.erase κ_star,
        -2 * B ^ e ≤ levelFarkasWeight r k level winPair θ κ := by
      intro κ hκ_er
      have hκ_in := Finset.mem_of_mem_erase hκ_er
      by_cases hlev : level κ = t_min
      · have hnw := hnot_win_at_min κ hκ_in hlev
        have hval : 0 ≤ levelFarkasWeight r k level winPair θ κ := by
          simp only [levelFarkasWeight, ite_eq_right_iff.mpr (fun h => (hnw h).elim)]
          exact pow_nonneg (le_of_lt hB_pos) _
        omega
      · have h1 := ht_le κ hκ_in
        have hexp_le : k - level κ ≤ e := by omega
        have hpow_le : B ^ (k - level κ) ≤ B ^ e :=
          pow_le_pow_right₀ (by omega : 1 ≤ B) hexp_le
        have hpow_nn : 0 ≤ B ^ (k - level κ) := pow_nonneg (le_of_lt hB_pos) _
        unfold levelFarkasWeight
        dsimp only
        split_ifs
        · change -2 * B ^ e ≤ -2 * B ^ (k - level κ)
          omega
        · change -2 * B ^ e ≤ B ^ (k - level κ)
          omega
    have hsum_lb :
        ((Q.corners.erase κ_star).card : ℤ) * (-2 * B ^ e) ≤
          ∑ κ ∈ Q.corners.erase κ_star, levelFarkasWeight r k level winPair θ κ := by
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm_lb
    have hcard1 : (Q.corners.erase κ_star).card + 1 = Q.corners.card :=
      Finset.card_erase_add_one hκ_star_in
    have hcard2 : Q.corners.card ≤ Fintype.card (Fin r → Fin 4) := Finset.card_le_univ _
    let c_er : ℤ := ((Q.corners.erase κ_star).card : ℤ)
    have hdiff_ge : 2 ≤ B - 2 * c_er := by dsimp [B, c_er]; omega
    have hprod_ge : 2 * B ^ e ≤ (B - 2 * c_er) * B ^ e :=
      Int.mul_le_mul_of_nonneg_right hdiff_ge (le_of_lt hBe_pos)
    have hident : (B - 2 * c_er) * B ^ e = B * B ^ e + c_er * (-2 * B ^ e) := by ring
    change c_er * (-2 * B ^ e) ≤ _ at hsum_lb
    rw [hstar_val]
    omega

/-- **UNIVERSAL COLLAPSE OF `k`-ROUND ITERATIVE KEMPE CLOSURE TO STATIC 0-ROUND THREE-CONE FARKAS**:
For any `r ≥ 2` and any number of discrete Kempe elimination rounds `k`, if every bad colouring
`κ ∉ S0` is eliminated at some round `level κ ≤ k` via a colour pairing `winPair κ ∈ {1, 2, 3}`
whose surviving `winPair κ`-cubes always contain a strictly earlier-round corner, then static
zero-round `three_cone_farkas_reducible` holds directly via `levelFarkasWeight`. -/
theorem three_cone_farkas_of_kempe_levels {n r k : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (R : RingFace M r ρ) (hr : 2 ≤ r)
    (S0 : (Fin r → Fin 4) → Prop)
    (level winPair : (Fin r → Fin 4) → ℕ)
    (hwin : ∀ κ, ¬ S0 κ → winPair κ = 1 ∨ winPair κ = 2 ∨ winPair κ = 3)
    (hlevel_le : ∀ κ, ¬ S0 κ → level κ ≤ k)
    (hstep₁ : ∀ κ, ¬ S0 κ → winPair κ = 1 →
      ∀ Q : KempeCube r 1, κ ∈ Q.corners → (∀ κ' ∈ Q.corners, ¬ S0 κ') →
        ∃ κ' ∈ Q.corners, level κ' < level κ)
    (hstep₂ : ∀ κ, ¬ S0 κ → winPair κ = 2 →
      ∀ Q : KempeCube r 2, κ ∈ Q.corners → (∀ κ' ∈ Q.corners, ¬ S0 κ') →
        ∃ κ' ∈ Q.corners, level κ' < level κ)
    (hstep₃ : ∀ κ, ¬ S0 κ → winPair κ = 3 →
      ∀ Q : KempeCube r 3, κ ∈ Q.corners → (∀ κ' ∈ Q.corners, ¬ S0 κ') →
        ∃ κ' ∈ Q.corners, level κ' < level κ)
    (hcol : ∃ c : Fin n → Fin 4, ∀ u v, M.Adj u v → c u ≠ c v) :
    ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧ S0 (fun i : Fin r => c (ρ i.val)) :=
  three_cone_farkas_reducible M R hr S0
    (levelFarkasWeight r k level winPair 1)
    (levelFarkasWeight r k level winPair 2)
    (levelFarkasWeight r k level winPair 3)
    (fun κ _ _ hbad => le_of_eq (levelFarkasWeight_sum_zero (hwin κ hbad)))
    (levelFarkasWeight_cube_pos hlevel_le hstep₁)
    (levelFarkasWeight_cube_pos hlevel_le hstep₂)
    (levelFarkasWeight_cube_pos hlevel_le hstep₃)
    hcol

/-! ## 8. Relative Three-Cone Farkas (`S_init → S_0`) & Unified Kempe-Basin Closure for All 633 Configs (`D` & `C`) -/

section RelativeThreeConeBasin
attribute [local instance] Classical.propDecidable

private theorem single_cone_dot_nonneg_thetaRing {n r θ : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (TR : ThetaRing M r ρ) (hr : 2 ≤ r) (hθ1 : 1 ≤ θ) (hθ3 : θ ≤ 3)
    (S0 : (Fin r → Fin 4) → Prop)
    (hnone : ∀ c : Fin n → Fin 4, (∀ u v, M.Adj u v → c u ≠ c v) →
      ¬ S0 (fun i : Fin r => c (ρ i.val)))
    (w : (Fin r → Fin 4) → ℤ)
    (hcube : ∀ Q : KempeCube r θ, (∀ κ ∈ Q.corners, ¬ S0 κ) → 0 ≤ ∑ κ ∈ Q.corners, w κ) :
    0 ≤ ∑ κ ∈ Finset.univ.filter (fun κ : Fin r → Fin 4 => κ ⟨0, TR.pos⟩ = 0),
      w κ * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ := by
  have hθ : θ < 4 := by omega
  let V4Set := Finset.univ.filter (fun κ : Fin r → Fin 4 => κ ⟨0, TR.pos⟩ = 0)
  obtain ⟨α, hα⟩ := exteriorCountVec_eq_sum_kempeCubes_thetaRing M TR hr hθ1 hθ3
  have hswap :
      ∑ κ ∈ V4Set, w κ * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ =
        ∑ Q : KempeCube r θ, (α Q : ℤ) * ∑ κ ∈ Q.corners, w κ := by
    calc
      ∑ κ ∈ V4Set, w κ * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ
          = ∑ κ ∈ V4Set, w κ * ∑ Q : KempeCube r θ, (α Q : ℤ) * (cubeMult Q κ : ℤ) := by
            apply Finset.sum_congr rfl
            intro κ hκ
            rw [hα κ (Finset.mem_filter.mp hκ).2]
      _ = ∑ κ ∈ V4Set, ∑ Q : KempeCube r θ, (α Q : ℤ) * (w κ * (cubeMult Q κ : ℤ)) := by
            apply Finset.sum_congr rfl
            intro κ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro Q _; ring
      _ = ∑ Q : KempeCube r θ, ∑ κ ∈ V4Set, (α Q : ℤ) * (w κ * (cubeMult Q κ : ℤ)) :=
            Finset.sum_comm
      _ = ∑ Q : KempeCube r θ, (α Q : ℤ) * ∑ κ ∈ V4Set, w κ * (cubeMult Q κ : ℤ) := by
            apply Finset.sum_congr rfl
            intro Q _; rw [← Finset.mul_sum]
      _ = ∑ Q : KempeCube r θ, (α Q : ℤ) * ∑ κ ∈ Q.corners, w κ := by
            apply Finset.sum_congr rfl
            intro Q _
            congr 1
            have hsub : Q.corners ⊆ V4Set := by
              intro κ hκ
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ κ, (mem_kempeCube_v4Proper hθ Q hκ).2 TR.pos⟩
            calc
              ∑ κ ∈ V4Set, w κ * (cubeMult Q κ : ℤ)
                  = ∑ κ ∈ Q.corners, w κ * (cubeMult Q κ : ℤ) := by
                    symm
                    apply Finset.sum_subset hsub
                    intro κ _ hnot
                    unfold cubeMult
                    rw [ite_eq_right hnot, Nat.cast_zero, mul_zero]
              _ = ∑ κ ∈ Q.corners, w κ := by
                    apply Finset.sum_congr rfl
                    intro κ hκ
                    unfold cubeMult
                    rw [ite_eq_left hκ, Nat.cast_one, mul_one]
  rw [hswap]
  have hsurv_of_pos : ∀ Q : KempeCube r θ, 0 < α Q → ∀ κ ∈ Q.corners, ¬ S0 κ := by
    intro Q hα_pos κ hκ_mem
    have hκ0 : κ ⟨0, TR.pos⟩ = 0 := (mem_kempeCube_v4Proper hθ Q hκ_mem).2 TR.pos
    have hX_pos : 0 < exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ := by
      rw [hα κ hκ0]
      refine Finset.sum_pos' (fun Q' _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        ⟨Q, Finset.mem_univ Q, ?_⟩
      unfold cubeMult
      rw [ite_eq_left hκ_mem, Nat.cast_one, mul_one]
      exact Int.natCast_pos.mpr hα_pos
    unfold exteriorCountVec at hX_pos
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (Int.natCast_pos.mp hX_pos)
    obtain ⟨hc_prop, hc_bd⟩ := (Finset.mem_filter.mp hc).2
    have heq_bd : (fun i : Fin r => c (ρ i.val)) = κ := funext hc_bd
    exact heq_bd ▸ hnone c hc_prop
  apply Finset.sum_nonneg
  intro Q _
  by_cases hpos : 0 < α Q
  · exact mul_nonneg (Int.natCast_nonneg _) (hcube Q (hsurv_of_pos Q hpos))
  · have h0 : α Q = 0 := by omega
    rw [h0]; simp

/-- **RELATIVE STATIC THREE-CONE FARKAS REDUCIBILITY (`S_init → S_0`, Unifying `D` and `C`)**:
For any `SphericalMap` with `ThetaRing M r ρ` (`2 ≤ r`), if `M` admits at least one `V_4`-normalized
proper 4-colouring in `S_init` (`S_init = ⊤` for D-configs; `S_init = S_X` from `X`-contraction for
C-configs), and `(w₁, w₂, w₃)` has non-negative sums on all surviving Catalan `1,2,3`-cubes,
`w₁ + w₂ + w₃ ≤ 0` everywhere outside `S_0`, and `w₁ + w₂ + w₃ < 0` strictly on `S_init \ S_0`,
then `M` admits a proper 4-colouring whose boundary lies in `S_0`. -/
theorem relative_three_cone_farkas_reducible {n r : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (TR : ThetaRing M r ρ) (hr : 2 ≤ r)
    (S_init S0 : (Fin r → Fin 4) → Prop)
    (w₁ w₂ w₃ : (Fin r → Fin 4) → ℤ)
    (hsum_nonpos : ∀ κ : Fin r → Fin 4,
      ProperRingColoring r 4 κ → κ ⟨0, TR.pos⟩ = 0 → ¬ S0 κ →
        w₁ κ + w₂ κ + w₃ κ ≤ 0)
    (hsum_neg_init : ∀ κ : Fin r → Fin 4,
      ProperRingColoring r 4 κ → κ ⟨0, TR.pos⟩ = 0 → S_init κ → ¬ S0 κ →
        w₁ κ + w₂ κ + w₃ κ < 0)
    (hcube₁ : ∀ Q : KempeCube r 1, (∀ κ ∈ Q.corners, ¬ S0 κ) → 0 ≤ ∑ κ ∈ Q.corners, w₁ κ)
    (hcube₂ : ∀ Q : KempeCube r 2, (∀ κ ∈ Q.corners, ¬ S0 κ) → 0 ≤ ∑ κ ∈ Q.corners, w₂ κ)
    (hcube₃ : ∀ Q : KempeCube r 3, (∀ κ ∈ Q.corners, ¬ S0 κ) → 0 ≤ ∑ κ ∈ Q.corners, w₃ κ)
    (hinit : ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧ c (ρ 0) = 0 ∧ S_init (fun i : Fin r => c (ρ i.val))) :
    ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧ S0 (fun i : Fin r => c (ρ i.val)) := by
  by_contra hnone
  push Not at hnone
  obtain ⟨c₁, hc₁, hc₁0, hSinit⟩ := hinit
  let κ₁ : Fin r → Fin 4 := fun i => c₁ (ρ i.val)
  have hκ₁_0 : κ₁ ⟨0, TR.pos⟩ = 0 := hc₁0
  have hκ₁_prop : ProperRingColoring r 4 κ₁ := fun i => hc₁ _ _ (TR.fin_adj i)
  have hκ₁_notS0 : ¬ S0 κ₁ := hnone c₁ hc₁
  have hκ₁_pos : 1 ≤ exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ₁ := by
    have hp : 0 < exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ₁ := by
      unfold exteriorCountVec
      have hmem : c₁ ∈ Finset.univ.filter (fun c : Fin n → Fin 4 =>
          (∀ u v, M.Adj u v → c u ≠ c v) ∧ (∀ i : Fin r, c (ρ i.val) = κ₁ i)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hc₁, fun _ => rfl⟩
      exact Int.natCast_pos.mpr (Finset.card_pos.mpr ⟨c₁, hmem⟩)
    omega
  let V4Set := Finset.univ.filter (fun κ : Fin r → Fin 4 => κ ⟨0, TR.pos⟩ = 0)
  have hd1 := single_cone_dot_nonneg_thetaRing M TR hr (by decide) (by decide) S0 hnone w₁ hcube₁
  have hd2 := single_cone_dot_nonneg_thetaRing M TR hr (by decide) (by decide) S0 hnone w₂ hcube₂
  have hd3 := single_cone_dot_nonneg_thetaRing M TR hr (by decide) (by decide) S0 hnone w₃ hcube₃
  have htot_nonneg :
      0 ≤ ∑ κ ∈ V4Set,
        (w₁ κ + w₂ κ + w₃ κ) * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ := by
    have hadd :
        (∑ κ ∈ V4Set, (w₁ κ + w₂ κ + w₃ κ) * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ) =
        (∑ κ ∈ V4Set, w₁ κ * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ) +
        (∑ κ ∈ V4Set, w₂ κ * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ) +
        (∑ κ ∈ V4Set, w₃ κ * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro κ _; ring
    dsimp only [V4Set] at hadd ⊢
    omega
  have hκ₁_mem : κ₁ ∈ V4Set := Finset.mem_filter.mpr ⟨Finset.mem_univ κ₁, hκ₁_0⟩
  have hrest_nonpos :
      ∑ κ ∈ V4Set.erase κ₁,
        (w₁ κ + w₂ κ + w₃ κ) * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ ≤ 0 := by
    apply Finset.sum_nonpos
    intro κ hκ_er
    have hκ := Finset.mem_of_mem_erase hκ_er
    have hκ0 : κ ⟨0, TR.pos⟩ = 0 := (Finset.mem_filter.mp hκ).2
    by_cases hκ_prop : ProperRingColoring r 4 κ
    · by_cases hS : S0 κ
      · have hx0 : exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ = 0 := by
          unfold exteriorCountVec
          suffices hempty : Finset.univ.filter (fun c : Fin n → Fin 4 =>
              (∀ u v, M.Adj u v → c u ≠ c v) ∧ (∀ i : Fin r, c (ρ i.val) = κ i)) = ∅ by
            rw [hempty]; simp
          rw [Finset.filter_eq_empty_iff]
          intro c _ ⟨hc, hbd⟩
          exact hnone c hc ((funext hbd).symm ▸ hS)
        rw [hx0, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg
          (hsum_nonpos κ hκ_prop hκ0 hS) (exteriorCountVec_nonneg _ _ _ _)
    · have hx0 := exteriorCountVec_eq_zero_of_not_proper M.graph (fun i : Fin r => ρ i.val) 4
        (fun i => TR.fin_adj i) hκ_prop
      rw [hx0, mul_zero]
  have hterm_neg :
      (w₁ κ₁ + w₂ κ₁ + w₃ κ₁) * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ₁ ≤ -1 := by
    have hw_neg : w₁ κ₁ + w₂ κ₁ + w₃ κ₁ ≤ -1 := by
      have := hsum_neg_init κ₁ hκ₁_prop hκ₁_0 hSinit hκ₁_notS0
      omega
    have hmul : (w₁ κ₁ + w₂ κ₁ + w₃ κ₁) * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ₁ ≤
        (-1 : ℤ) * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κ₁ :=
      Int.mul_le_mul_of_nonneg_right hw_neg (by omega)
    omega
  rw [← Finset.add_sum_erase _ _ hκ₁_mem] at htot_nonneg
  omega

/-! ## 8.1 One basin for an initial segment of pairings

`InAllowedBasin hi` closes under `θ` with `1 ≤ θ ∧ θ ≤ hi`. The two predicates below are the
cases `hi = 3` and `hi = 2`. Write `m = hi`, `N = 4^r` and `B = (m + 1) N`. A colouring that
enters the basin at round `ℓ ≤ k` receives weight `-(m - 1) B^(k - ℓ) - 1` on its winning
pairing and `B^(k - ℓ)` on every other pairing, so the `m` weights sum to `-1`. On a surviving
Catalan cube the least-round corner is not the winner, and it contributes `B · B^e` against at
most `N - 1` corners of size `≥ -m B^e`, a total of at least `(N + m) B^e`.
-/

abbrev PairBound (hi θ : ℕ) : Prop := 1 ≤ θ ∧ θ ≤ hi

/-- Recursive Kempe basin closed under the pairings `PairBound hi`. -/
def InAllowedBasin (hi r : ℕ) (S0 : (Fin r → Fin 4) → Prop) :
    ℕ → (Fin r → Fin 4) → Prop
  | 0, κ => S0 κ
  | t + 1, κ =>
    InAllowedBasin hi r S0 t κ ∨
    ∃ θ, 1 ≤ θ ∧ θ ≤ hi ∧
      ∀ M_cat ∈ DCheck.ncm (listTransitions r θ (List.ofFn κ)).length
          (List.range (listTransitions r θ (List.ofFn κ)).length),
        ∃ s < 2 ^ ((DCheck.faceReps M_cat (listTransitions r θ (List.ofFn κ)).length).length - 1),
          InAllowedBasin hi r S0 t (cubeCorner κ θ M_cat s)

theorem InAllowedBasin.mono {hi r : ℕ} {S0 : (Fin r → Fin 4) → Prop}
    {t1 t2 : ℕ} {κ : Fin r → Fin 4}
    (h : InAllowedBasin hi r S0 t1 κ) (hle : t1 ≤ t2) : InAllowedBasin hi r S0 t2 κ := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

lemma allowedHi_three : 1 ≤ 3 ∧ 3 ≤ 3 := by decide

lemma allowedHi_two : 1 ≤ 2 ∧ 2 ≤ 3 := by decide

private theorem inAllowedBasin_step_cube {hi r t θ : ℕ} {S0 : (Fin r → Fin 4) → Prop}
    {κ : Fin r → Fin 4} (hhi3 : hi ≤ 3) (_hθ1 : 1 ≤ θ) (hθ2 : θ ≤ hi)
    (hall : ∀ M_cat ∈ DCheck.ncm (listTransitions r θ (List.ofFn κ)).length
        (List.range (listTransitions r θ (List.ofFn κ)).length),
      ∃ s < 2 ^ ((DCheck.faceReps M_cat (listTransitions r θ (List.ofFn κ)).length).length - 1),
        InAllowedBasin hi r S0 t (cubeCorner κ θ M_cat s))
    (Q : KempeCube r θ) (hκ_mem : κ ∈ Q.corners) :
    ∃ κ' ∈ Q.corners, InAllowedBasin hi r S0 t κ' := by
  have hθ : θ < 4 := by omega
  obtain ⟨κ₀, _, M_cat, hM_mem, hQ_eq⟩ := Q.property
  have hκ_in : κ ∈ cubeCornerFinset κ₀ θ M_cat := by rwa [← hQ_eq]
  unfold cubeCornerFinset at hκ_in
  dsimp only at hκ_in
  rw [Finset.mem_image] at hκ_in
  obtain ⟨s₀, hs₀_mem, rfl⟩ := hκ_in
  have hT_eq : listTransitions r θ (List.ofFn (cubeCorner κ₀ θ M_cat s₀)) =
      listTransitions r θ (List.ofFn κ₀) :=
    listTransitions_cubeCorner hθ κ₀ M_cat s₀
  have hM_mem' : M_cat ∈ DCheck.ncm
      (listTransitions r θ (List.ofFn (cubeCorner κ₀ θ M_cat s₀))).length
      (List.range (listTransitions r θ (List.ofFn (cubeCorner κ₀ θ M_cat s₀))).length) := by
    rwa [hT_eq]
  obtain ⟨s, hs_lt, hbas⟩ := hall M_cat hM_mem'
  rw [hT_eq] at hs_lt
  refine ⟨cubeCorner (cubeCorner κ₀ θ M_cat s₀) θ M_cat s, ?_, hbas⟩
  rw [KempeCube.corners, hQ_eq,
      ← cubeCornerFinset_shift hθ κ₀ M_cat (Finset.mem_range.mp hs₀_mem)]
  unfold cubeCornerFinset
  dsimp only
  rw [hT_eq]
  exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs_lt, rfl⟩

/-- Minimum round at which `κ` enters `InAllowedBasin hi r S0`. -/
noncomputable def allowedBasinLevel (hi r k : ℕ) (S0 : (Fin r → Fin 4) → Prop)
    (κ : Fin r → Fin 4) : ℕ :=
  if h : ∃ t, t ≤ k ∧ InAllowedBasin hi r S0 t κ then Nat.find h else 0

private theorem allowedBasinLevel_spec {hi r k : ℕ} {S0 : (Fin r → Fin 4) → Prop}
    {κ : Fin r → Fin 4} (hk : InAllowedBasin hi r S0 k κ) :
    allowedBasinLevel hi r k S0 κ ≤ k ∧
    InAllowedBasin hi r S0 (allowedBasinLevel hi r k S0 κ) κ ∧
    ∀ t, t < allowedBasinLevel hi r k S0 κ → ¬ InAllowedBasin hi r S0 t κ := by
  have hex : ∃ t, t ≤ k ∧ InAllowedBasin hi r S0 t κ := ⟨k, le_rfl, hk⟩
  unfold allowedBasinLevel
  rw [dite_eq_left hex]
  exact ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun t hlt hbt => Nat.find_min hex hlt ⟨by have := (Nat.find_spec hex).1; omega, hbt⟩⟩

theorem allowedBasin_exists_winPair {hi r k : ℕ} {S0 : (Fin r → Fin 4) → Prop}
    {κ : Fin r → Fin 4} (hhi1 : 1 ≤ hi) (hhi3 : hi ≤ 3)
    (hnot : ¬ S0 κ) (hk : InAllowedBasin hi r S0 k κ) :
    ∃ θ, 1 ≤ θ ∧ θ ≤ hi ∧
      ∀ Q : KempeCube r θ, κ ∈ Q.corners →
        ∃ κ' ∈ Q.corners, InAllowedBasin hi r S0 k κ' ∧
          allowedBasinLevel hi r k S0 κ' < allowedBasinLevel hi r k S0 κ := by
  have : 1 ≤ hi := hhi1
  obtain ⟨_, hbas, hmin⟩ := allowedBasinLevel_spec hk
  cases hlev : allowedBasinLevel hi r k S0 κ with
  | zero =>
    rw [hlev] at hbas
    exact absurd hbas hnot
  | succ t' =>
    rw [hlev] at hbas
    rcases hbas with ht' | ⟨θ, hθ1, hθ2, hall⟩
    · exact absurd ht' (hmin t' (by omega))
    · refine ⟨θ, hθ1, hθ2, fun Q hQ => ?_⟩
      obtain ⟨κ', hκ'_mem, hbt'⟩ := inAllowedBasin_step_cube hhi3 hθ1 hθ2 hall Q hQ
      have hk' : InAllowedBasin hi r S0 k κ' := hbt'.mono (by omega)
      have hex' : ∃ t, t ≤ k ∧ InAllowedBasin hi r S0 t κ' := ⟨t', by omega, hbt'⟩
      have hlev'_le : allowedBasinLevel hi r k S0 κ' ≤ t' := by
        unfold allowedBasinLevel
        rw [dite_eq_left hex']
        exact Nat.find_min' hex' ⟨by omega, hbt'⟩
      exact ⟨κ', hκ'_mem, hk', by omega⟩

noncomputable def allowedBasinWinPair (hi r k : ℕ) (S0 : (Fin r → Fin 4) → Prop)
    (κ : Fin r → Fin 4) (hhi1 : 1 ≤ hi) (hhi3 : hi ≤ 3) : ℕ :=
  if h : ¬ S0 κ ∧ InAllowedBasin hi r S0 k κ then
    Classical.choose (allowedBasin_exists_winPair hhi1 hhi3 h.1 h.2)
  else
    1

/-- Weights for `m = hi` pairings. `B = (hi + 1) N` with `N = 4^r`. -/
noncomputable def allowedBasinFarkasWeight (hi r k : ℕ) (S0 : (Fin r → Fin 4) → Prop)
    (θ : ℕ) (κ : Fin r → Fin 4) (hhi1 : 1 ≤ hi) (hhi3 : hi ≤ 3) : ℤ :=
  let B : ℤ := ((hi + 1 : ℕ) : ℤ) * (Fintype.card (Fin r → Fin 4) : ℤ)
  if ¬ S0 κ ∧ InAllowedBasin hi r S0 k κ then
    let lev := allowedBasinLevel hi r k S0 κ
    if allowedBasinWinPair hi r k S0 κ hhi1 hhi3 = θ then
      -((hi - 1 : ℕ) : ℤ) * B ^ (k - lev) - 1
    else
      B ^ (k - lev)
  else
    0

private lemma card_Icc_one : ∀ m : ℕ, (Finset.Icc 1 m).card = m
  | 0 => by simp
  | m + 1 => by
      have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by
        simp only [Finset.mem_Icc, not_and, not_le]
        omega
      rw [hins, Finset.card_insert_of_notMem hnot, card_Icc_one m]

/-- One winning weight `-(m - 1) p - 1` and `m - 1` copies of `p` sum to `-1`. -/
private lemma sum_win_pair_weights {m : ℕ} {p : ℤ} {win : ℕ}
    (hm : 1 ≤ m) (hw : 1 ≤ win) (hwm : win ≤ m) :
    (∑ θ ∈ Finset.Icc 1 m,
      if win = θ then -((m - 1 : ℕ) : ℤ) * p - 1 else p) = -1 := by
  have hmem : win ∈ Finset.Icc 1 m := by
    rw [Finset.mem_Icc]
    exact ⟨hw, hwm⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  have hhead : (if win = win then -((m - 1 : ℕ) : ℤ) * p - 1 else p) =
      -((m - 1 : ℕ) : ℤ) * p - 1 := by simp
  have hrest : ∀ θ ∈ (Finset.Icc 1 m).erase win,
      (if win = θ then -((m - 1 : ℕ) : ℤ) * p - 1 else p) = p := by
    intro θ hθ
    have hne : win ≠ θ := (Finset.mem_erase.mp hθ).1.symm
    simp [hne]
  rw [hhead, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.Icc 1 m).erase win).card = m - 1 := by
    have hc := card_Icc_one m
    have := Finset.card_erase_add_one hmem
    omega
  simp [hcard]
  ring

private theorem allowedBasinFarkasWeight_sum {hi r k : ℕ} {S0 : (Fin r → Fin 4) → Prop}
    (hhi1 : 1 ≤ hi) (hhi3 : hi ≤ 3) (κ : Fin r → Fin 4) :
    (∑ θ ∈ Finset.Icc 1 hi, allowedBasinFarkasWeight hi r k S0 θ κ hhi1 hhi3) =
      if ¬ S0 κ ∧ InAllowedBasin hi r S0 k κ then -1 else 0 := by
  by_cases h : ¬ S0 κ ∧ InAllowedBasin hi r S0 k κ
  · have hspec := Classical.choose_spec (allowedBasin_exists_winPair hhi1 hhi3 h.1 h.2)
    have hlo : 1 ≤ allowedBasinWinPair hi r k S0 κ hhi1 hhi3 := by
      unfold allowedBasinWinPair
      rw [dite_eq_left h]
      exact hspec.1
    have hup : allowedBasinWinPair hi r k S0 κ hhi1 hhi3 ≤ hi := by
      unfold allowedBasinWinPair
      rw [dite_eq_left h]
      exact hspec.2.1
    set B : ℤ := ((hi + 1 : ℕ) : ℤ) * (Fintype.card (Fin r → Fin 4) : ℤ)
    set win := allowedBasinWinPair hi r k S0 κ hhi1 hhi3
    set lev := allowedBasinLevel hi r k S0 κ
    have hpoint : ∀ θ ∈ Finset.Icc 1 hi,
        allowedBasinFarkasWeight hi r k S0 θ κ hhi1 hhi3 =
          if win = θ then -((hi - 1 : ℕ) : ℤ) * B ^ (k - lev) - 1 else B ^ (k - lev) := by
      intro θ _
      unfold allowedBasinFarkasWeight
      rw [ite_eq_left h]
    rw [Finset.sum_congr rfl hpoint, sum_win_pair_weights hhi1 hlo hup, ite_eq_left h]
  · have hzero : ∀ θ, allowedBasinFarkasWeight hi r k S0 θ κ hhi1 hhi3 = 0 := by
      intro θ
      unfold allowedBasinFarkasWeight
      rw [ite_eq_right h]
    simp [hzero, h]

/-- A non-winning corner is at least `-m B^e`, including the winning formula
`-(m - 1) B^exp - 1` at every `exp ≤ e`. -/
private lemma farkas_lose_lb {hi e exp : ℕ} {B : ℤ}
    (hhi : 1 ≤ hi) (hB : 1 ≤ B) (hexp : exp ≤ e) :
    -(hi : ℤ) * B ^ e ≤ -((hi - 1 : ℕ) : ℤ) * B ^ exp - 1 := by
  have hcoe : 0 ≤ ((hi - 1 : ℕ) : ℤ) := Nat.cast_nonneg _
  have hpow_le : B ^ exp ≤ B ^ e := pow_le_pow_right₀ hB hexp
  have hBe : 1 ≤ B ^ e := one_le_pow₀ hB
  have hmul : ((hi - 1 : ℕ) : ℤ) * B ^ exp ≤ ((hi - 1 : ℕ) : ℤ) * B ^ e :=
    Int.mul_le_mul_of_nonneg_left hpow_le hcoe
  have hhiZ : (hi : ℤ) = ((hi - 1 : ℕ) : ℤ) + 1 := by omega
  have hchain : ((hi - 1 : ℕ) : ℤ) * B ^ exp + 1 ≤ (hi : ℤ) * B ^ e := by
    calc
      ((hi - 1 : ℕ) : ℤ) * B ^ exp + 1
          ≤ ((hi - 1 : ℕ) : ℤ) * B ^ e + 1 := by omega
      _ ≤ ((hi - 1 : ℕ) : ℤ) * B ^ e + B ^ e := by omega
      _ = ((hi - 1 : ℕ) : ℤ) * B ^ e + 1 * B ^ e := by rw [one_mul]
      _ = (((hi - 1 : ℕ) : ℤ) + 1) * B ^ e := by ring
      _ = (hi : ℤ) * B ^ e := by rw [← hhiZ]
  have hL : -(hi : ℤ) * B ^ e = -((hi : ℤ) * B ^ e) := by ring
  have hR : -((hi - 1 : ℕ) : ℤ) * B ^ exp - 1 =
      -(((hi - 1 : ℕ) : ℤ) * B ^ exp + 1) := by ring
  rw [hL, hR]
  exact neg_le_neg hchain

/-- `B = (m + 1) N` leaves slack `N + m` after `m` times at most `N - 1` other corners. -/
private lemma basin_cube_slack {hi : ℕ} {N c B : ℤ}
    (_hN : 0 < N) (hc0 : 0 ≤ c) (hc : c ≤ N - 1)
    (hB : B = ((hi + 1 : ℕ) : ℤ) * N) :
    N + (hi : ℤ) ≤ B - (hi : ℤ) * c := by
  have _hc0 := hc0
  have hcast : ((hi + 1 : ℕ) : ℤ) = (hi : ℤ) + 1 := by omega
  have hgap : (1 : ℤ) ≤ N - c := by omega
  have hhi_le : (hi : ℤ) ≤ (hi : ℤ) * (N - c) := by
    have hmul : (hi : ℤ) * (1 : ℤ) ≤ (hi : ℤ) * (N - c) :=
      Int.mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _)
    simpa using hmul
  rw [hB, hcast]
  have hrew : ((hi : ℤ) + 1) * N - (hi : ℤ) * c = N + (hi : ℤ) * (N - c) := by ring
  rw [hrew]
  have hsum := add_le_add_left hhi_le N
  rw [add_comm (hi : ℤ) N, add_comm ((hi : ℤ) * (N - c)) N] at hsum
  exact hsum

private theorem allowedBasinFarkasWeight_cube_nonneg {hi r k θ : ℕ}
    {S0 : (Fin r → Fin 4) → Prop} (hhi1 : 1 ≤ hi) (hhi3 : hi ≤ 3)
    (Q : KempeCube r θ) (hQ_surv : ∀ κ ∈ Q.corners, ¬ S0 κ) :
    0 ≤ ∑ κ ∈ Q.corners, allowedBasinFarkasWeight hi r k S0 θ κ hhi1 hhi3 := by
  let active := Q.corners.filter (fun κ => InAllowedBasin hi r S0 k κ)
  by_cases hact : active.Nonempty
  · let img := active.image (allowedBasinLevel hi r k S0)
    have himg_ne : img.Nonempty := hact.image _
    let t_min := img.min' himg_ne
    obtain ⟨κ_star, hκ_star_act, hκ_star_eq⟩ := Finset.mem_image.mp (Finset.min'_mem img himg_ne)
    have hκ_star_in : κ_star ∈ Q.corners := (Finset.mem_filter.mp hκ_star_act).1
    have hκ_star_bas : InAllowedBasin hi r S0 k κ_star := (Finset.mem_filter.mp hκ_star_act).2
    have ht_le : ∀ κ ∈ active, t_min ≤ allowedBasinLevel hi r k S0 κ :=
      fun κ hκ => Finset.min'_le img _ (Finset.mem_image_of_mem _ hκ)
    have ht_le_k : t_min ≤ k := by
      have h1 := (allowedBasinLevel_spec hκ_star_bas).1
      omega
    have hnot_win_at_min : ∀ κ ∈ active, allowedBasinLevel hi r k S0 κ = t_min →
        allowedBasinWinPair hi r k S0 κ hhi1 hhi3 ≠ θ := by
      intro κ hκ_act hlev heq_win
      have hκ_in := (Finset.mem_filter.mp hκ_act).1
      have hκ_bas := (Finset.mem_filter.mp hκ_act).2
      have hcond : ¬ S0 κ ∧ InAllowedBasin hi r S0 k κ := ⟨hQ_surv κ hκ_in, hκ_bas⟩
      have hspec := Classical.choose_spec (allowedBasin_exists_winPair hhi1 hhi3 hcond.1 hcond.2)
      have hchoose_eq : Classical.choose (allowedBasin_exists_winPair hhi1 hhi3 hcond.1 hcond.2) = θ := by
        unfold allowedBasinWinPair at heq_win
        rwa [dite_eq_left hcond] at heq_win
      rw [hchoose_eq] at hspec
      obtain ⟨κ', hκ'_in, hκ'_bas, hlt⟩ := hspec.2.2 Q hκ_in
      have := ht_le κ' (Finset.mem_filter.mpr ⟨hκ'_in, hκ'_bas⟩)
      omega
    have hN_pos : 0 < Fintype.card (Fin r → Fin 4) := Fintype.card_pos
    set B : ℤ := ((hi + 1 : ℕ) : ℤ) * (Fintype.card (Fin r → Fin 4) : ℤ)
    have hB_pos : 0 < B := by
      dsimp [B]
      exact mul_pos (by omega : (0 : ℤ) < ((hi + 1 : ℕ) : ℤ)) (by exact_mod_cast hN_pos)
    rw [← Finset.add_sum_erase _ _ hκ_star_in]
    by_cases hk_le : k ≤ t_min
    · have hstar_one : allowedBasinFarkasWeight hi r k S0 θ κ_star hhi1 hhi3 = 1 := by
        have hcond : ¬ S0 κ_star ∧ InAllowedBasin hi r S0 k κ_star :=
          ⟨hQ_surv κ_star hκ_star_in, hκ_star_bas⟩
        have hnw := hnot_win_at_min κ_star hκ_star_act hκ_star_eq
        have hexp : k - allowedBasinLevel hi r k S0 κ_star = 0 := by omega
        unfold allowedBasinFarkasWeight
        simp [hcond, hnw, hexp]
      have hrest_nn : 0 ≤ ∑ κ ∈ Q.corners.erase κ_star,
          allowedBasinFarkasWeight hi r k S0 θ κ hhi1 hhi3 := by
        apply Finset.sum_nonneg
        intro κ hκ_er
        have hκ_in := Finset.mem_of_mem_erase hκ_er
        by_cases hbas : InAllowedBasin hi r S0 k κ
        · have hκ_act : κ ∈ active := Finset.mem_filter.mpr ⟨hκ_in, hbas⟩
          have h1 := ht_le κ hκ_act
          have h2 := (allowedBasinLevel_spec hbas).1
          have hlev : allowedBasinLevel hi r k S0 κ = t_min := by omega
          have hnw := hnot_win_at_min κ hκ_act hlev
          have hcond : ¬ S0 κ ∧ InAllowedBasin hi r S0 k κ := ⟨hQ_surv κ hκ_in, hbas⟩
          have hexp : k - allowedBasinLevel hi r k S0 κ = 0 := by omega
          unfold allowedBasinFarkasWeight
          simp [hcond, hnw, hexp]
        · unfold allowedBasinFarkasWeight
          simp [hbas]
      omega
    · let e : ℕ := k - 1 - t_min
      have hBe_pos : 1 ≤ B ^ e := one_le_pow₀ (by omega : 1 ≤ B)
      have hpow_nn : 0 ≤ B ^ e := pow_nonneg (le_of_lt hB_pos) _
      have hstar_val : allowedBasinFarkasWeight hi r k S0 θ κ_star hhi1 hhi3 = B * B ^ e := by
        have hcond : ¬ S0 κ_star ∧ InAllowedBasin hi r S0 k κ_star :=
          ⟨hQ_surv κ_star hκ_star_in, hκ_star_bas⟩
        have hnw := hnot_win_at_min κ_star hκ_star_act hκ_star_eq
        have hexp : k - allowedBasinLevel hi r k S0 κ_star = e + 1 := by omega
        unfold allowedBasinFarkasWeight
        rw [ite_eq_left hcond, ite_eq_right (fun h => hnw h)]
        change B ^ (k - allowedBasinLevel hi r k S0 κ_star) = B * B ^ e
        rw [hexp, pow_succ']
      have hterm_lb : ∀ κ ∈ Q.corners.erase κ_star,
          -(hi : ℤ) * B ^ e ≤ allowedBasinFarkasWeight hi r k S0 θ κ hhi1 hhi3 := by
        intro κ hκ_er
        have hκ_in := Finset.mem_of_mem_erase hκ_er
        by_cases hbas : InAllowedBasin hi r S0 k κ
        · have hκ_act : κ ∈ active := Finset.mem_filter.mpr ⟨hκ_in, hbas⟩
          have hcond : ¬ S0 κ ∧ InAllowedBasin hi r S0 k κ := ⟨hQ_surv κ hκ_in, hbas⟩
          by_cases hlev : allowedBasinLevel hi r k S0 κ = t_min
          · have hnw := hnot_win_at_min κ hκ_act hlev
            have hval : 0 ≤ allowedBasinFarkasWeight hi r k S0 θ κ hhi1 hhi3 := by
              unfold allowedBasinFarkasWeight
              rw [ite_eq_left hcond, ite_eq_right (fun h => hnw h)]
              exact pow_nonneg (le_of_lt hB_pos) _
            have hnonneg : 0 ≤ (hi : ℤ) * B ^ e := mul_nonneg (Nat.cast_nonneg _) hpow_nn
            have hneg : -(hi : ℤ) * B ^ e = -((hi : ℤ) * B ^ e) := by ring
            rw [hneg]
            exact le_trans (neg_nonpos.mpr hnonneg) hval
          · have h1 := ht_le κ hκ_act
            have hexp_le : k - allowedBasinLevel hi r k S0 κ ≤ e := by omega
            unfold allowedBasinFarkasWeight
            rw [ite_eq_left hcond]
            dsimp only
            split_ifs with hwin
            · exact farkas_lose_lb hhi1 (by omega : 1 ≤ B) hexp_le
            · have hpow_nn' : 0 ≤ B ^ (k - allowedBasinLevel hi r k S0 κ) :=
                pow_nonneg (le_of_lt hB_pos) _
              have hnonneg : 0 ≤ (hi : ℤ) * B ^ e := mul_nonneg (Nat.cast_nonneg _) hpow_nn
              have hneg : -(hi : ℤ) * B ^ e = -((hi : ℤ) * B ^ e) := by ring
              rw [hneg]
              exact le_trans (neg_nonpos.mpr hnonneg) hpow_nn'
        · unfold allowedBasinFarkasWeight
          rw [ite_eq_right (fun h => hbas h.2)]
          have hnonneg : 0 ≤ (hi : ℤ) * B ^ e := mul_nonneg (Nat.cast_nonneg _) hpow_nn
          have hneg : -(hi : ℤ) * B ^ e = -((hi : ℤ) * B ^ e) := by ring
          rw [hneg]
          exact neg_nonpos.mpr hnonneg
      have hsum_lb :
          ((Q.corners.erase κ_star).card : ℤ) * (-(hi : ℤ) * B ^ e) ≤
            ∑ κ ∈ Q.corners.erase κ_star, allowedBasinFarkasWeight hi r k S0 θ κ hhi1 hhi3 := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm_lb
      have hcard1 : (Q.corners.erase κ_star).card + 1 = Q.corners.card :=
        Finset.card_erase_add_one hκ_star_in
      have hcard2 : Q.corners.card ≤ Fintype.card (Fin r → Fin 4) := Finset.card_le_univ _
      let c_er : ℤ := ((Q.corners.erase κ_star).card : ℤ)
      have hc_le : c_er ≤ (Fintype.card (Fin r → Fin 4) : ℤ) - 1 := by
        dsimp [c_er]; omega
      have hslack : (Fintype.card (Fin r → Fin 4) : ℤ) + (hi : ℤ) ≤ B - (hi : ℤ) * c_er :=
        basin_cube_slack (by exact_mod_cast hN_pos) (by dsimp [c_er]; omega) hc_le rfl
      have hprod : ((Fintype.card (Fin r → Fin 4) : ℤ) + (hi : ℤ)) * B ^ e ≤
          (B - (hi : ℤ) * c_er) * B ^ e :=
        Int.mul_le_mul_of_nonneg_right hslack hpow_nn
      have hident : (B - (hi : ℤ) * c_er) * B ^ e =
          B * B ^ e + c_er * (-(hi : ℤ) * B ^ e) := by ring
      have hpos : 0 ≤ ((Fintype.card (Fin r → Fin 4) : ℤ) + (hi : ℤ)) * B ^ e :=
        mul_nonneg (by omega) hpow_nn
      have hrest : B * B ^ e + c_er * (-(hi : ℤ) * B ^ e) ≤
          B * B ^ e + ∑ κ ∈ Q.corners.erase κ_star,
            allowedBasinFarkasWeight hi r k S0 θ κ hhi1 hhi3 := by
        have hright := add_le_add_left hsum_lb (B * B ^ e)
        rw [add_comm (c_er * (-(hi : ℤ) * B ^ e)), add_comm
          (∑ κ ∈ Q.corners.erase κ_star, allowedBasinFarkasWeight hi r k S0 θ κ hhi1 hhi3)] at hright
        exact hright
      rw [hstar_val]
      refine le_trans hpos (le_trans ?_ hrest)
      rw [← hident]
      exact hprod
  · rw [Finset.not_nonempty_iff_eq_empty] at hact
    apply Finset.sum_nonneg
    intro κ hκ_in
    have hnot_bas : ¬ InAllowedBasin hi r S0 k κ := by
      intro hb
      have : κ ∈ active := Finset.mem_filter.mpr ⟨hκ_in, hb⟩
      rw [hact] at this
      exact Finset.notMem_empty _ this
    unfold allowedBasinFarkasWeight
    simp [hnot_bas]

private lemma sum_Icc_1 {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    (∑ θ ∈ Finset.Icc 1 1, f θ) = f 1 := by
  have hset : Finset.Icc (1 : ℕ) 1 = {1} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_singleton]
    omega
  rw [hset, Finset.sum_singleton]

private lemma sum_Icc_12 {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    (∑ θ ∈ Finset.Icc 1 2, f θ) = f 1 + f 2 := by
  have hset : Finset.Icc (1 : ℕ) 2 = insert 2 {1} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hnot : (2 : ℕ) ∉ ({1} : Finset ℕ) := by simp
  rw [hset, Finset.sum_insert hnot, Finset.sum_singleton, add_comm]

private lemma sum_Icc_123 {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    (∑ θ ∈ Finset.Icc 1 3, f θ) = f 1 + f 2 + f 3 := by
  have hset : Finset.Icc (1 : ℕ) 3 = insert 3 (insert 2 {1}) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h3 : (3 : ℕ) ∉ insert 2 ({1} : Finset ℕ) := by simp
  have h2 : (2 : ℕ) ∉ ({1} : Finset ℕ) := by simp
  rw [hset, Finset.sum_insert h3, Finset.sum_insert h2, Finset.sum_singleton,
    add_comm (f 3), add_comm (f 2) (f 1)]

/-- Recursive `k`-round Kempe basin on `Fin r → Fin 4` indexed directly over Catalan `θ`-cubes
(`ncm` + `cubeCorner`), with zero bit-packed code or schedule-table indirection. -/
abbrev InKempeBasin (r : ℕ) (S0 : (Fin r → Fin 4) → Prop) : ℕ → (Fin r → Fin 4) → Prop :=
  InAllowedBasin 3 r S0

theorem InKempeBasin_eq_allowed {r : ℕ} {S0 : (Fin r → Fin 4) → Prop}
    {t : ℕ} {κ : Fin r → Fin 4} :
    InKempeBasin r S0 t κ = InAllowedBasin 3 r S0 t κ := rfl

theorem InKempeBasin.base {r : ℕ} {S0 : (Fin r → Fin 4) → Prop} {κ : Fin r → Fin 4}
    (hs : S0 κ) : InKempeBasin r S0 0 κ := hs

theorem InKempeBasin.stay {r : ℕ} {S0 : (Fin r → Fin 4) → Prop} {t : ℕ} {κ : Fin r → Fin 4}
    (ht : InKempeBasin r S0 t κ) : InKempeBasin r S0 (t + 1) κ := Or.inl ht

theorem InKempeBasin.step {r : ℕ} {S0 : (Fin r → Fin 4) → Prop} {t θ : ℕ} {κ : Fin r → Fin 4}
    (h1 : 1 ≤ θ) (h3 : θ ≤ 3)
    (hall : ∀ M_cat ∈ DCheck.ncm (listTransitions r θ (List.ofFn κ)).length
        (List.range (listTransitions r θ (List.ofFn κ)).length),
      ∃ s < 2 ^ ((DCheck.faceReps M_cat (listTransitions r θ (List.ofFn κ)).length).length - 1),
        InKempeBasin r S0 t (cubeCorner κ θ M_cat s)) :
    InKempeBasin r S0 (t + 1) κ := Or.inr ⟨θ, h1, h3, hall⟩

theorem InKempeBasin.mono {r : ℕ} {S0 : (Fin r → Fin 4) → Prop} {t1 t2 : ℕ} {κ : Fin r → Fin 4}
    (h : InKempeBasin r S0 t1 κ) (hle : t1 ≤ t2) : InKempeBasin r S0 t2 κ := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem InKempeBasin.congr_pred {r : ℕ} {S1 S2 : (Fin r → Fin 4) → Prop}
    (himp : ∀ κ, S1 κ → S2 κ) :
    ∀ {t : ℕ} {κ : Fin r → Fin 4}, InKempeBasin r S1 t κ → InKempeBasin r S2 t κ
  | 0, _, hs => himp _ hs
  | t + 1, _, Or.inl ht => Or.inl (InKempeBasin.congr_pred himp ht)
  | t + 1, _, Or.inr ⟨θ, h1, h3, hall⟩ =>
    Or.inr ⟨θ, h1, h3, fun M_cat hM => by
      obtain ⟨s, hs, hsub⟩ := hall M_cat hM
      exact ⟨s, hs, InKempeBasin.congr_pred himp hsub⟩⟩

private theorem perm0_xor_check :
    ∀ a0 a1 a2 a3 : Fin 4,
      (a0 = 0 ∧ a1 ≠ 0 ∧ a2 ≠ 0 ∧ a3 ≠ 0 ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3) →
      ∀ (x : Fin 4) (θ : Fin 4), 1 ≤ θ.val →
        let π : Fin 4 → Fin 4 := fun z =>
          if z = 0 then a0 else if z = 1 then a1 else if z = 2 then a2 else a3
        let θ' := (π θ).val
        1 ≤ θ' ∧ θ' ≤ 3 ∧
        π (xorFin4 x θ.val) = xorFin4 (π x) θ' ∧
        ∀ y : Fin 4,
          (!Nat.beq ((π x).val ^^^ (π y).val) 0 && !Nat.beq ((π x).val ^^^ (π y).val) θ') =
          (!Nat.beq (x.val ^^^ y.val) 0 && !Nat.beq (x.val ^^^ y.val) θ.val) := by
  decide

/-- Equivariance of `InKempeBasin` under any bijection `π : Fin 4 → Fin 4` fixing `0` (`S_3` action
on `{1, 2, 3}`, such as `perm213` and `perm321`). -/
theorem InKempeBasin.map_perm {r : ℕ} {S0 : (Fin r → Fin 4) → Prop}
    (π : Fin 4 → Fin 4) (hbij : Function.Bijective π) (hπ0 : π 0 = 0) :
    ∀ {t : ℕ} {κ : Fin r → Fin 4},
      InKempeBasin r (fun κ' => S0 (π ∘ κ')) t κ → InKempeBasin r S0 t (π ∘ κ) := by
  have hπ_eta : π = fun z : Fin 4 =>
      if z = 0 then π 0 else if z = 1 then π 1 else if z = 2 then π 2 else π 3 := by
    funext z; fin_cases z <;> rfl
  have hdist : π 0 = 0 ∧ π 1 ≠ 0 ∧ π 2 ≠ 0 ∧ π 3 ≠ 0 ∧ π 1 ≠ π 2 ∧ π 1 ≠ π 3 ∧ π 2 ≠ π 3 :=
    ⟨hπ0,
     fun h => absurd (hbij.1 (h.trans hπ0.symm)) (by decide),
     fun h => absurd (hbij.1 (h.trans hπ0.symm)) (by decide),
     fun h => absurd (hbij.1 (h.trans hπ0.symm)) (by decide),
     fun h => absurd (hbij.1 h) (by decide),
     fun h => absurd (hbij.1 h) (by decide),
     fun h => absurd (hbij.1 h) (by decide)⟩
  have hprops := perm0_xor_check (π 0) (π 1) (π 2) (π 3) hdist
  intro t
  induction t with
  | zero =>
    intro κ hs
    exact hs
  | succ t ih =>
    intro κ hb
    rcases hb with ht | ⟨θ, hθ1, hθ3, hall⟩
    · exact Or.inl (ih ht)
    · let θf : Fin 4 := ⟨θ, by omega⟩
      let θ' := (π θf).val
      have hp0 := hprops 0 θf hθ1
      rw [← hπ_eta] at hp0
      obtain ⟨hθ'1, hθ'3, _, _⟩ := hp0
      have hT_eq : listTransitions r θ' (List.ofFn (π ∘ κ)) =
          listTransitions r θ (List.ofFn κ) := by
        unfold listTransitions
        apply List.filter_congr
        intro v hv
        have hvr : v < r := List.mem_range.mp hv
        have hv1 : (v + 1) % r < r := Nat.mod_lt _ (by omega)
        rw [getD_ofFn (π ∘ κ) 0 hvr, getD_ofFn (π ∘ κ) 0 hv1,
            getD_ofFn κ 0 hvr, getD_ofFn κ 0 hv1]
        have hpv := hprops (κ ⟨v, hvr⟩) θf hθ1
        rw [← hπ_eta] at hpv
        exact hpv.2.2.2 (κ ⟨(v + 1) % r, hv1⟩)
      refine Or.inr ⟨θ', hθ'1, hθ'3, fun M_cat hM => ?_⟩
      rw [hT_eq] at hM ⊢
      obtain ⟨s, hs_lt, hcorner⟩ := hall M_cat hM
      refine ⟨s, hs_lt, ?_⟩
      have hc_eq : cubeCorner (π ∘ κ) θ' M_cat s = π ∘ (cubeCorner κ θ M_cat s) := by
        funext i
        change cubeCorner (π ∘ κ) θ' M_cat s i = π (cubeCorner κ θ M_cat s i)
        rw [cubeCorner_apply (π ∘ κ) θ' M_cat s i,
            cubeCorner_apply κ θ M_cat s i, hT_eq]
        dsimp only
        by_cases h0 : Nat.beq (listTransitions r θ (List.ofFn κ)).length 0 = true
        · simp [h0]
        · have hf0 : Nat.beq (listTransitions r θ (List.ofFn κ)).length 0 = false :=
            Bool.eq_false_iff.mpr h0
          simp only [hf0, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · have hpi := hprops (κ i) θf hθ1
            rw [← hπ_eta] at hpi
            exact hpi.2.2.1.symm
          · rfl
      rw [hc_eq]
      exact ih hcorner

private theorem inKempeBasin_step_cube {r t θ : ℕ} {S0 : (Fin r → Fin 4) → Prop}
    {κ : Fin r → Fin 4} (hθ1 : 1 ≤ θ) (hθ3 : θ ≤ 3)
    (hall : ∀ M_cat ∈ DCheck.ncm (listTransitions r θ (List.ofFn κ)).length
        (List.range (listTransitions r θ (List.ofFn κ)).length),
      ∃ s < 2 ^ ((DCheck.faceReps M_cat (listTransitions r θ (List.ofFn κ)).length).length - 1),
        InKempeBasin r S0 t (cubeCorner κ θ M_cat s))
    (Q : KempeCube r θ) (hκ_mem : κ ∈ Q.corners) :
    ∃ κ' ∈ Q.corners, InKempeBasin r S0 t κ' := by
  have hθ : θ < 4 := by omega
  obtain ⟨κ₀, _, M_cat, hM_mem, hQ_eq⟩ := Q.property
  have hκ_in : κ ∈ cubeCornerFinset κ₀ θ M_cat := by rwa [← hQ_eq]
  unfold cubeCornerFinset at hκ_in
  dsimp only at hκ_in
  rw [Finset.mem_image] at hκ_in
  obtain ⟨s₀, hs₀_mem, rfl⟩ := hκ_in
  have hT_eq : listTransitions r θ (List.ofFn (cubeCorner κ₀ θ M_cat s₀)) =
      listTransitions r θ (List.ofFn κ₀) :=
    listTransitions_cubeCorner hθ κ₀ M_cat s₀
  have hM_mem' : M_cat ∈ DCheck.ncm
      (listTransitions r θ (List.ofFn (cubeCorner κ₀ θ M_cat s₀))).length
      (List.range (listTransitions r θ (List.ofFn (cubeCorner κ₀ θ M_cat s₀))).length) := by
    rwa [hT_eq]
  obtain ⟨s, hs_lt, hbas⟩ := hall M_cat hM_mem'
  rw [hT_eq] at hs_lt
  refine ⟨cubeCorner (cubeCorner κ₀ θ M_cat s₀) θ M_cat s, ?_, hbas⟩
  rw [KempeCube.corners, hQ_eq,
      ← cubeCornerFinset_shift hθ κ₀ M_cat (Finset.mem_range.mp hs₀_mem)]
  unfold cubeCornerFinset
  dsimp only
  rw [hT_eq]
  exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs_lt, rfl⟩

/-- Minimum Kempe round at which `κ` enters `InKempeBasin r S0`. -/
noncomputable abbrev basinLevel (r k : ℕ) (S0 : (Fin r → Fin 4) → Prop)
    (κ : Fin r → Fin 4) : ℕ :=
  allowedBasinLevel 3 r k S0 κ

noncomputable abbrev basinWinPair (r k : ℕ) (S0 : (Fin r → Fin 4) → Prop)
    (κ : Fin r → Fin 4) : ℕ :=
  allowedBasinWinPair 3 r k S0 κ allowedHi_three.1 allowedHi_three.2

/-- Closed-form static Three-Cone Farkas weights compiled from `InKempeBasin r S0 k`:
vanishes outside the Kempe basin `U`, sums to `-1 < 0` on `U \ S0`, and sums non-negatively on
every surviving Catalan `θ`-cube. The formula is `allowedBasinFarkasWeight` at `hi = 3`. -/
noncomputable abbrev basinFarkasWeight (r k : ℕ) (S0 : (Fin r → Fin 4) → Prop)
    (θ : ℕ) (κ : Fin r → Fin 4) : ℤ :=
  allowedBasinFarkasWeight 3 r k S0 θ κ allowedHi_three.1 allowedHi_three.2

private theorem basinFarkasWeight_sum {r k : ℕ} {S0 : (Fin r → Fin 4) → Prop}
    (κ : Fin r → Fin 4) :
    basinFarkasWeight r k S0 1 κ +
    basinFarkasWeight r k S0 2 κ +
    basinFarkasWeight r k S0 3 κ =
      if ¬ S0 κ ∧ InKempeBasin r S0 k κ then -1 else 0 := by
  have h := allowedBasinFarkasWeight_sum (r := r) (k := k) (S0 := S0)
    allowedHi_three.1 allowedHi_three.2 κ
  rw [sum_Icc_123] at h
  simpa [basinFarkasWeight, InKempeBasin] using h

private theorem basinFarkasWeight_cube_nonneg {r k θ : ℕ} {S0 : (Fin r → Fin 4) → Prop}
    (Q : KempeCube r θ) (hQ_surv : ∀ κ ∈ Q.corners, ¬ S0 κ) :
    0 ≤ ∑ κ ∈ Q.corners, basinFarkasWeight r k S0 θ κ := by
  simpa [basinFarkasWeight] using
    allowedBasinFarkasWeight_cube_nonneg allowedHi_three.1 allowedHi_three.2 Q hQ_surv

private lemma allowed_weight_pad {hi r k : ℕ} {S0 : (Fin r → Fin 4) → Prop}
    (hhi1 : 1 ≤ hi) (hhi3 : hi ≤ 3) (κ : Fin r → Fin 4) :
    allowedBasinFarkasWeight hi r k S0 1 κ hhi1 hhi3 +
      (if 2 ≤ hi then allowedBasinFarkasWeight hi r k S0 2 κ hhi1 hhi3 else 0) +
      (if 3 ≤ hi then allowedBasinFarkasWeight hi r k S0 3 κ hhi1 hhi3 else 0) =
    ∑ θ ∈ Finset.Icc 1 hi, allowedBasinFarkasWeight hi r k S0 θ κ hhi1 hhi3 := by
  rcases (show hi = 1 ∨ hi = 2 ∨ hi = 3 by omega) with rfl | rfl | rfl
  · rw [sum_Icc_1]
    simp
  · simp [sum_Icc_12]
  · simp [sum_Icc_123]

/-- **MASTER STATIC FARKAS REDUCIBILITY FOR ANY `hi ∈ {1, 2, 3}`**:
Compiles a `k`-round `InAllowedBasin hi` inclusion into one weight per pairing
`θ ∈ {1,…,hi}` (`allowedBasinFarkasWeight`). Pairings above `hi` are the zero weight, so
`relative_three_cone_farkas_of_basin` is `hi = 3` and `relative_two_cone_farkas_of_basin` is
`hi = 2`. -/
theorem relative_allowed_farkas_of_basin {n r k hi : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (TR : ThetaRing M r ρ) (hr : 2 ≤ r)
    (hhi1 : 1 ≤ hi) (hhi3 : hi ≤ 3)
    (S_init S0 : (Fin r → Fin 4) → Prop)
    (hbasin : ∀ κ : Fin r → Fin 4, V4ProperRingCol r κ → S_init κ →
      InAllowedBasin hi r S0 k κ)
    (hinit : ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧ c (ρ 0) = 0 ∧ S_init (fun i : Fin r => c (ρ i.val))) :
    ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧ S0 (fun i : Fin r => c (ρ i.val)) := by
  let w₁ (κ : Fin r → Fin 4) : ℤ := allowedBasinFarkasWeight hi r k S0 1 κ hhi1 hhi3
  let w₂ (κ : Fin r → Fin 4) : ℤ :=
    if 2 ≤ hi then allowedBasinFarkasWeight hi r k S0 2 κ hhi1 hhi3 else 0
  let w₃ (κ : Fin r → Fin 4) : ℤ :=
    if 3 ≤ hi then allowedBasinFarkasWeight hi r k S0 3 κ hhi1 hhi3 else 0
  refine relative_three_cone_farkas_reducible M TR hr S_init S0 w₁ w₂ w₃ ?_ ?_ ?_ ?_ ?_ hinit
  · intro κ _ _ _
    dsimp only [w₁, w₂, w₃]
    rw [allowed_weight_pad hhi1 hhi3 κ, allowedBasinFarkasWeight_sum hhi1 hhi3 κ]
    split_ifs <;> omega
  · intro κ hprop h0 hs hnot
    have hv4 : V4ProperRingCol r κ := ⟨hprop, fun _ => h0⟩
    have hb := hbasin κ hv4 hs
    dsimp only [w₁, w₂, w₃]
    rw [allowed_weight_pad hhi1 hhi3 κ, allowedBasinFarkasWeight_sum hhi1 hhi3 κ,
      ite_eq_left ⟨hnot, hb⟩]
    omega
  · intro Q hsurv
    simpa [w₁] using allowedBasinFarkasWeight_cube_nonneg hhi1 hhi3 (θ := 1) Q hsurv
  · intro Q hsurv
    by_cases h2 : 2 ≤ hi
    · simpa [w₂, h2] using
        allowedBasinFarkasWeight_cube_nonneg hhi1 hhi3 (θ := 2) Q hsurv
    · simp [w₂, h2]
  · intro Q hsurv
    by_cases h3le : 3 ≤ hi
    · simpa [w₃, h3le] using
        allowedBasinFarkasWeight_cube_nonneg hhi1 hhi3 (θ := 3) Q hsurv
    · simp [w₃, h3le]

/-- **MASTER STATIC THREE-CONE FARKAS REDUCIBILITY FROM `InKempeBasin` (`S_init → S_0`)**:
The `hi = 3` case of `relative_allowed_farkas_of_basin`. -/
theorem relative_three_cone_farkas_of_basin {n r k : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (TR : ThetaRing M r ρ) (hr : 2 ≤ r)
    (S_init S0 : (Fin r → Fin 4) → Prop)
    (hbasin : ∀ κ : Fin r → Fin 4, V4ProperRingCol r κ → S_init κ → InKempeBasin r S0 k κ)
    (hinit : ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧ c (ρ 0) = 0 ∧ S_init (fun i : Fin r => c (ρ i.val))) :
    ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧ S0 (fun i : Fin r => c (ρ i.val)) := by
  simpa [InKempeBasin] using
    relative_allowed_farkas_of_basin M TR hr allowedHi_three.1 allowedHi_three.2
      S_init S0 hbasin hinit

/-- Semantic `S0` predicate for a configuration `cf : DCheck.Conf`: `κ` extends to a proper
4-colouring `lam` of `cf`'s interior vertices. -/
def ExtendsConf (cf : DCheck.Conf) (κ : Fin cf.r → Fin 4) : Prop :=
  ∃ lam : Fin cf.m → Fin 4,
    (∀ a b : Fin cf.m, intAdjOf cf a b = true → lam a ≠ lam b) ∧
    (∀ (a : Fin cf.m) (t : ℕ) (ht : t < cf.r), ringAdjOf cf a t = true → lam a ≠ κ ⟨t, ht⟩)

/-- Semantic `S_X` predicate for a C-reducible configuration `(cf, eqR, eqI)`: `κ` extends to an
interior assignment `lam` equal across `X`-edges and distinct across non-`X` edges. -/
def ExtendsConfX (cf : DCheck.Conf) (eqR eqI : List (ℕ × ℕ)) (κ : Fin cf.r → Fin 4) : Prop :=
  ∃ lam : Fin cf.m → Fin 4,
    (∀ (a : Fin cf.m) (t : ℕ) (ht : t < cf.r), ringAdjOf cf a t = true →
      (eqR.contains (t, a.val) = true → κ ⟨t, ht⟩ = lam a) ∧
      (eqR.contains (t, a.val) = false → κ ⟨t, ht⟩ ≠ lam a)) ∧
    (∀ a b : Fin cf.m, intAdjOf cf a b = true →
      ((eqI.contains (b.val, a.val) || eqI.contains (a.val, b.val)) = true → lam b = lam a) ∧
      ((eqI.contains (b.val, a.val) || eqI.contains (a.val, b.val)) = false → lam b ≠ lam a))

theorem ExtendsConf.of_extendsQ {cf : DCheck.Conf} {κ : Fin cf.r → Fin 4}
    (hext : DCheck.extendsQ cf (DCheck.R2.code (ringNatSeq κ) cf.r) = true)
    (hloop : ∀ a, intAdjOf cf a a = false)
    (hsym : ∀ a b, intAdjOf cf a b = true → intAdjOf cf b a = true) :
    ExtendsConf cf κ := by
  obtain ⟨out, hsz, hlo, hok⟩ := DCheck.R2.extendsQ_sound cf _ hext
  refine ⟨fun a => ⟨out[a.val]!, hlo a.val (by rw [hsz]; exact a.isLt)⟩, ?_, ?_⟩
  · intro a b hab heq
    have hlam : out[a.val]! = out[b.val]! := congrArg Fin.val heq
    rcases Nat.lt_trichotomy b.val a.val with hlt | heq' | hgt
    · exact (hok a.val a.isLt).2 b.val (by simpa [intAdjOf] using hab) hlt hlam.symm
    · have : a = b := Fin.ext heq'.symm
      subst this; rw [hloop] at hab; exact Bool.false_ne_true hab
    · exact (hok b.val b.isLt).2 a.val (by simpa [intAdjOf] using hsym a b hab) hgt hlam
  · intro a t ht hat heq
    have := (hok a.val a.isLt).1 t (by simpa [ringAdjOf] using hat)
    apply this
    rw [DCheck.R2.col_code _ (ringNatSeq_lt κ) _ _ ht, ringNatSeq_eq_val κ ht]
    exact (congrArg Fin.val heq).symm

/-- **UNIFIED THREE-CONE FARKAS REDUCIBILITY CLOSER FOR ANY `ConfigOccW` (`D` AND `C`)**:
Replaces procedural `GoodT` / `good_soundT` / `ConfigOccW.colorable_of_goodT` across all 633
configurations: given any configuration occurrence `O` whose deleted map `G` admits an initial
colouring `c₀` (`ProperOff G.graph O.hole c₀`) landing in a `V_4`-invariant `S_init` inside
`InKempeBasin cf.r (ExtendsConf cf) k`, `relative_three_cone_farkas_of_basin` produces a static
Three-Cone Farkas witness yielding `T.graph.Colorable 4`. -/
theorem colorable_of_three_cone_basin {n k : ℕ} {T G : SphericalMap n} {ρ : ℕ → Fin n}
    (cf : DCheck.Conf) (hr : 2 ≤ cf.r)
    (hsym : ∀ a b, intAdjOf cf a b = true → intAdjOf cf b a = true)
    {ι : Fin cf.m → Fin n}
    (O : ConfigOccW T G cf.r cf.m ρ ι (intAdjOf cf) (ringAdjOf cf))
    (S_init : (Fin cf.r → Fin 4) → Prop)
    (hbasin : ∀ κ : Fin cf.r → Fin 4, V4ProperRingCol cf.r κ → S_init κ →
      InKempeBasin cf.r (ExtendsConf cf) k κ)
    {c₀ : Fin n → Fin 4} (hc₀ : SimpleGraph.KempeSlide.ProperOff G.graph O.hole c₀)
    (hinit : S_init (fun i : Fin cf.r => v4Shift (c₀ (ρ 0)) (c₀ (ρ i.val)))) :
    T.graph.Colorable 4 := by
  have hc₀_full : ∀ u v, G.Adj u v → c₀ u ≠ c₀ v :=
    fun u v huv => hc₀ huv (((O.hG u v).1 huv).2.1 _) (((O.hG u v).1 huv).2.2 _)
  let c₁ : Fin n → Fin 4 := fun v => v4Shift (c₀ (ρ 0)) (c₀ v)
  have hc₁_full : ∀ u v, G.Adj u v → c₁ u ≠ c₁ v :=
    fun u v huv heq => hc₀_full u v huv (v4Shift_injective _ heq)
  have hc₁0 : c₁ (ρ 0) = 0 := v4Shift_self (c₀ (ρ 0))
  obtain ⟨c', hc', lam, hint, hring⟩ :=
    relative_three_cone_farkas_of_basin G (configOccW_toThetaRing O) hr S_init (ExtendsConf cf)
      hbasin ⟨c₁, hc₁_full, hc₁0, hinit⟩
  exact O.colorable_of_ext (fun _ _ huv _ _ => hc' _ _ huv) 1 (fun t => c' (ρ t))
    (fun _ _ => rfl) lam hint (fun a t ht hat => hring a t ht hat) hsym

/-! ## 9. Sharp 2-Cone Sufficiency (`w₃ ≡ 0`, `θ ∈ {1, 2}` Only)

Sharpens the Farkas Duality Trilogy from 3 cones to **2 cones only**.
`InTwoConeBasin` is `InAllowedBasin 2`; the three-pairing basin above is `InAllowedBasin 3`.
- `1` cone (`PlanarSpanFarkas`) fails below degree 15 (`ZeroKempeObstruction.TileTree`).
- **`2` cones** (`θ ∈ {1, 2}`, setting `w₃ ≡ 0`) already close every one of the 633 RSST
  configurations (`249 D + 384 C`) in `UnconditionalFourColor` via `relative_two_cone_farkas_of_basin`.
-/

/-- **RELATIVE STATIC TWO-CONE FARKAS REDUCIBILITY (`w₃ ≡ 0`, `S_init → S_0`)**:
Two static integer dual vectors `(w₁, w₂)` (with `w₃ ≡ 0` identically) whose sum is non-positive
outside `S0` and strictly negative on `S_init \ S0`, and whose sums over surviving Catalan
`1`-cubes and `2`-cubes are non-negative, force `M` to admit a proper 4-colouring in `S0`. -/
theorem relative_two_cone_farkas_reducible {n r : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (TR : ThetaRing M r ρ) (hr : 2 ≤ r)
    (S_init S0 : (Fin r → Fin 4) → Prop)
    (w₁ w₂ : (Fin r → Fin 4) → ℤ)
    (hsum_nonpos : ∀ κ : Fin r → Fin 4,
      ProperRingColoring r 4 κ → κ ⟨0, TR.pos⟩ = 0 → ¬ S0 κ →
        w₁ κ + w₂ κ ≤ 0)
    (hsum_neg_init : ∀ κ : Fin r → Fin 4,
      ProperRingColoring r 4 κ → κ ⟨0, TR.pos⟩ = 0 → S_init κ → ¬ S0 κ →
        w₁ κ + w₂ κ < 0)
    (hcube₁ : ∀ Q : KempeCube r 1, (∀ κ ∈ Q.corners, ¬ S0 κ) → 0 ≤ ∑ κ ∈ Q.corners, w₁ κ)
    (hcube₂ : ∀ Q : KempeCube r 2, (∀ κ ∈ Q.corners, ¬ S0 κ) → 0 ≤ ∑ κ ∈ Q.corners, w₂ κ)
    (hinit : ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧ c (ρ 0) = 0 ∧ S_init (fun i : Fin r => c (ρ i.val))) :
    ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧ S0 (fun i : Fin r => c (ρ i.val)) :=
  relative_three_cone_farkas_reducible M TR hr S_init S0 w₁ w₂ (fun _ => 0)
    (fun κ hp h0 hn => by simpa using hsum_nonpos κ hp h0 hn)
    (fun κ hp h0 hs hn => by simpa using hsum_neg_init κ hp h0 hs hn)
    hcube₁ hcube₂ (fun _ _ => by simp) hinit

/-- Recursive `k`-round **2-cone** Kempe basin using strictly colour pairings `θ ∈ {1, 2}`
(dropping `θ = 3` completely). -/
abbrev InTwoConeBasin (r : ℕ) (S0 : (Fin r → Fin 4) → Prop) : ℕ → (Fin r → Fin 4) → Prop :=
  InAllowedBasin 2 r S0

theorem InTwoConeBasin_eq_allowed {r : ℕ} {S0 : (Fin r → Fin 4) → Prop}
    {t : ℕ} {κ : Fin r → Fin 4} :
    InTwoConeBasin r S0 t κ = InAllowedBasin 2 r S0 t κ := rfl

theorem InTwoConeBasin.base {r : ℕ} {S0 : (Fin r → Fin 4) → Prop} {κ : Fin r → Fin 4}
    (hs : S0 κ) : InTwoConeBasin r S0 0 κ := hs

theorem InTwoConeBasin.stay {r : ℕ} {S0 : (Fin r → Fin 4) → Prop} {t : ℕ} {κ : Fin r → Fin 4}
    (ht : InTwoConeBasin r S0 t κ) : InTwoConeBasin r S0 (t + 1) κ := Or.inl ht

theorem InTwoConeBasin.step {r : ℕ} {S0 : (Fin r → Fin 4) → Prop} {t θ : ℕ} {κ : Fin r → Fin 4}
    (h1 : 1 ≤ θ) (h2 : θ ≤ 2)
    (hall : ∀ M_cat ∈ DCheck.ncm (listTransitions r θ (List.ofFn κ)).length
        (List.range (listTransitions r θ (List.ofFn κ)).length),
      ∃ s < 2 ^ ((DCheck.faceReps M_cat (listTransitions r θ (List.ofFn κ)).length).length - 1),
        InTwoConeBasin r S0 t (cubeCorner κ θ M_cat s)) :
    InTwoConeBasin r S0 (t + 1) κ := Or.inr ⟨θ, h1, h2, hall⟩

theorem InTwoConeBasin.mono {r : ℕ} {S0 : (Fin r → Fin 4) → Prop} {t1 t2 : ℕ} {κ : Fin r → Fin 4}
    (h : InTwoConeBasin r S0 t1 κ) (hle : t1 ≤ t2) : InTwoConeBasin r S0 t2 κ := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem InTwoConeBasin.congr_pred {r : ℕ} {S1 S2 : (Fin r → Fin 4) → Prop}
    (himp : ∀ κ, S1 κ → S2 κ) :
    ∀ {t : ℕ} {κ : Fin r → Fin 4}, InTwoConeBasin r S1 t κ → InTwoConeBasin r S2 t κ
  | 0, _, hs => himp _ hs
  | t + 1, _, Or.inl ht => Or.inl (InTwoConeBasin.congr_pred himp ht)
  | t + 1, _, Or.inr ⟨θ, h1, h2, hall⟩ =>
    Or.inr ⟨θ, h1, h2, fun M_cat hM => by
      obtain ⟨s, hs, hsub⟩ := hall M_cat hM
      exact ⟨s, hs, InTwoConeBasin.congr_pred himp hsub⟩⟩

theorem InTwoConeBasin.toThreeCone {r : ℕ} {S0 : (Fin r → Fin 4) → Prop} :
    ∀ {t : ℕ} {κ : Fin r → Fin 4}, InTwoConeBasin r S0 t κ → InKempeBasin r S0 t κ
  | 0, _, hs => hs
  | t + 1, _, Or.inl ht => Or.inl (InTwoConeBasin.toThreeCone ht)
  | t + 1, _, Or.inr ⟨θ, h1, h2, hall⟩ =>
    Or.inr ⟨θ, h1, by omega, fun M_cat hM => by
      obtain ⟨s, hs, hsub⟩ := hall M_cat hM
      exact ⟨s, hs, InTwoConeBasin.toThreeCone hsub⟩⟩

/-- Equivariance of `InTwoConeBasin` under any bijection `π : Fin 4 → Fin 4` fixing `0` and `3`
(`ℤ₂ = {id, perm213}`, swapping `θ = 1 ↔ θ = 2`). -/
theorem InTwoConeBasin.map_perm_fix3 {r : ℕ} {S0 : (Fin r → Fin 4) → Prop}
    (π : Fin 4 → Fin 4) (hbij : Function.Bijective π) (hπ0 : π 0 = 0) (hπ3 : π 3 = 3) :
    ∀ {t : ℕ} {κ : Fin r → Fin 4},
      InTwoConeBasin r (fun κ' => S0 (π ∘ κ')) t κ → InTwoConeBasin r S0 t (π ∘ κ) := by
  have hπ_eta : π = fun z : Fin 4 =>
      if z = 0 then π 0 else if z = 1 then π 1 else if z = 2 then π 2 else π 3 := by
    funext z; fin_cases z <;> rfl
  have hdist : π 0 = 0 ∧ π 1 ≠ 0 ∧ π 2 ≠ 0 ∧ π 3 ≠ 0 ∧ π 1 ≠ π 2 ∧ π 1 ≠ π 3 ∧ π 2 ≠ π 3 :=
    ⟨hπ0,
     fun h => absurd (hbij.1 (h.trans hπ0.symm)) (by decide),
     fun h => absurd (hbij.1 (h.trans hπ0.symm)) (by decide),
     fun h => absurd (hbij.1 (h.trans hπ0.symm)) (by decide),
     fun h => absurd (hbij.1 h) (by decide),
     fun h => absurd (hbij.1 h) (by decide),
     fun h => absurd (hbij.1 h) (by decide)⟩
  have hprops := perm0_xor_check (π 0) (π 1) (π 2) (π 3) hdist
  intro t
  induction t with
  | zero =>
    intro κ hs
    exact hs
  | succ t ih =>
    intro κ hb
    rcases hb with ht | ⟨θ, hθ1, hθ2, hall⟩
    · exact Or.inl (ih ht)
    · let θf : Fin 4 := ⟨θ, by omega⟩
      let θ' := (π θf).val
      have hp0 := hprops 0 θf hθ1
      rw [← hπ_eta] at hp0
      obtain ⟨hθ'1, hθ'3, _, _⟩ := hp0
      have hθ'_ne3 : π θf ≠ 3 := by
        intro heq
        have hθ3 : θf = 3 := hbij.1 (heq.trans hπ3.symm)
        have hval := congrArg Fin.val hθ3
        dsimp [θf] at hval; omega
      have hθ'2 : θ' ≤ 2 := by
        have : θ' ≠ 3 := fun hv => hθ'_ne3 (Fin.ext hv)
        omega
      have hT_eq : listTransitions r θ' (List.ofFn (π ∘ κ)) =
          listTransitions r θ (List.ofFn κ) := by
        unfold listTransitions
        apply List.filter_congr
        intro v hv
        have hvr : v < r := List.mem_range.mp hv
        have hv1 : (v + 1) % r < r := Nat.mod_lt _ (by omega)
        rw [getD_ofFn (π ∘ κ) 0 hvr, getD_ofFn (π ∘ κ) 0 hv1,
            getD_ofFn κ 0 hvr, getD_ofFn κ 0 hv1]
        have hpv := hprops (κ ⟨v, hvr⟩) θf hθ1
        rw [← hπ_eta] at hpv
        exact hpv.2.2.2 (κ ⟨(v + 1) % r, hv1⟩)
      refine Or.inr ⟨θ', hθ'1, hθ'2, fun M_cat hM => ?_⟩
      rw [hT_eq] at hM ⊢
      obtain ⟨s, hs_lt, hcorner⟩ := hall M_cat hM
      refine ⟨s, hs_lt, ?_⟩
      have hc_eq : cubeCorner (π ∘ κ) θ' M_cat s = π ∘ (cubeCorner κ θ M_cat s) := by
        funext i
        change cubeCorner (π ∘ κ) θ' M_cat s i = π (cubeCorner κ θ M_cat s i)
        rw [cubeCorner_apply (π ∘ κ) θ' M_cat s i,
            cubeCorner_apply κ θ M_cat s i, hT_eq]
        dsimp only
        by_cases h0 : Nat.beq (listTransitions r θ (List.ofFn κ)).length 0 = true
        · simp [h0]
        · have hf0 : Nat.beq (listTransitions r θ (List.ofFn κ)).length 0 = false :=
            Bool.eq_false_iff.mpr h0
          simp only [hf0, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · have hpi := hprops (κ i) θf hθ1
            rw [← hπ_eta] at hpi
            exact hpi.2.2.1.symm
          · rfl
      rw [hc_eq]
      exact ih hcorner

private theorem inTwoConeBasin_step_cube {r t θ : ℕ} {S0 : (Fin r → Fin 4) → Prop}
    {κ : Fin r → Fin 4} (hθ1 : 1 ≤ θ) (hθ2 : θ ≤ 2)
    (hall : ∀ M_cat ∈ DCheck.ncm (listTransitions r θ (List.ofFn κ)).length
        (List.range (listTransitions r θ (List.ofFn κ)).length),
      ∃ s < 2 ^ ((DCheck.faceReps M_cat (listTransitions r θ (List.ofFn κ)).length).length - 1),
        InTwoConeBasin r S0 t (cubeCorner κ θ M_cat s))
    (Q : KempeCube r θ) (hκ_mem : κ ∈ Q.corners) :
    ∃ κ' ∈ Q.corners, InTwoConeBasin r S0 t κ' := by
  have hθ : θ < 4 := by omega
  obtain ⟨κ₀, _, M_cat, hM_mem, hQ_eq⟩ := Q.property
  have hκ_in : κ ∈ cubeCornerFinset κ₀ θ M_cat := by rwa [← hQ_eq]
  unfold cubeCornerFinset at hκ_in
  dsimp only at hκ_in
  rw [Finset.mem_image] at hκ_in
  obtain ⟨s₀, hs₀_mem, rfl⟩ := hκ_in
  have hT_eq : listTransitions r θ (List.ofFn (cubeCorner κ₀ θ M_cat s₀)) =
      listTransitions r θ (List.ofFn κ₀) :=
    listTransitions_cubeCorner hθ κ₀ M_cat s₀
  have hM_mem' : M_cat ∈ DCheck.ncm
      (listTransitions r θ (List.ofFn (cubeCorner κ₀ θ M_cat s₀))).length
      (List.range (listTransitions r θ (List.ofFn (cubeCorner κ₀ θ M_cat s₀))).length) := by
    rwa [hT_eq]
  obtain ⟨s, hs_lt, hbas⟩ := hall M_cat hM_mem'
  rw [hT_eq] at hs_lt
  refine ⟨cubeCorner (cubeCorner κ₀ θ M_cat s₀) θ M_cat s, ?_, hbas⟩
  rw [KempeCube.corners, hQ_eq,
      ← cubeCornerFinset_shift hθ κ₀ M_cat (Finset.mem_range.mp hs₀_mem)]
  unfold cubeCornerFinset
  dsimp only
  rw [hT_eq]
  exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs_lt, rfl⟩

/-- Minimum 2-cone Kempe round at which `κ` enters `InTwoConeBasin r S0`. -/
noncomputable abbrev twoConeBasinLevel (r k : ℕ) (S0 : (Fin r → Fin 4) → Prop)
    (κ : Fin r → Fin 4) : ℕ :=
  allowedBasinLevel 2 r k S0 κ

noncomputable abbrev twoConeBasinWinPair (r k : ℕ) (S0 : (Fin r → Fin 4) → Prop)
    (κ : Fin r → Fin 4) : ℕ :=
  allowedBasinWinPair 2 r k S0 κ allowedHi_two.1 allowedHi_two.2

/-- Closed-form static **Two-Cone** Farkas weights (`θ ∈ {1, 2}`, `w₃ ≡ 0`) compiled from
`InTwoConeBasin r S0 k`: vanishes outside `U`, sums to `w₁ + w₂ = -1 < 0` on `U \ S0`, and sums
non-negatively on every surviving Catalan `1`-cube and `2`-cube. The formula is
`allowedBasinFarkasWeight` at `hi = 2` (`B = 3 N`, winning weight `-B^(k-ℓ) - 1`). -/
noncomputable abbrev twoConeBasinFarkasWeight (r k : ℕ) (S0 : (Fin r → Fin 4) → Prop)
    (θ : ℕ) (κ : Fin r → Fin 4) : ℤ :=
  allowedBasinFarkasWeight 2 r k S0 θ κ allowedHi_two.1 allowedHi_two.2

private theorem twoConeBasinFarkasWeight_sum {r k : ℕ} {S0 : (Fin r → Fin 4) → Prop}
    (κ : Fin r → Fin 4) :
    twoConeBasinFarkasWeight r k S0 1 κ +
    twoConeBasinFarkasWeight r k S0 2 κ =
      if ¬ S0 κ ∧ InTwoConeBasin r S0 k κ then -1 else 0 := by
  have h := allowedBasinFarkasWeight_sum (r := r) (k := k) (S0 := S0)
    allowedHi_two.1 allowedHi_two.2 κ
  rw [sum_Icc_12] at h
  simpa [twoConeBasinFarkasWeight, InTwoConeBasin] using h

private theorem twoConeBasinFarkasWeight_cube_nonneg {r k θ : ℕ} {S0 : (Fin r → Fin 4) → Prop}
    (Q : KempeCube r θ) (hQ_surv : ∀ κ ∈ Q.corners, ¬ S0 κ) :
    0 ≤ ∑ κ ∈ Q.corners, twoConeBasinFarkasWeight r k S0 θ κ := by
  simpa [twoConeBasinFarkasWeight] using
    allowedBasinFarkasWeight_cube_nonneg allowedHi_two.1 allowedHi_two.2 Q hQ_surv

/-- **MASTER STATIC TWO-CONE FARKAS REDUCIBILITY FROM `InTwoConeBasin` (`w₃ ≡ 0`, `S_init → S_0`)**:
The `hi = 2` case of `relative_allowed_farkas_of_basin`: weights
`(twoConeBasinFarkasWeight 1, twoConeBasinFarkasWeight 2)` and `w₃ ≡ 0`. -/
theorem relative_two_cone_farkas_of_basin {n r k : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (TR : ThetaRing M r ρ) (hr : 2 ≤ r)
    (S_init S0 : (Fin r → Fin 4) → Prop)
    (hbasin : ∀ κ : Fin r → Fin 4, V4ProperRingCol r κ → S_init κ → InTwoConeBasin r S0 k κ)
    (hinit : ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧ c (ρ 0) = 0 ∧ S_init (fun i : Fin r => c (ρ i.val))) :
    ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧ S0 (fun i : Fin r => c (ρ i.val)) := by
  simpa [InTwoConeBasin] using
    relative_allowed_farkas_of_basin M TR hr allowedHi_two.1 allowedHi_two.2
      S_init S0 hbasin hinit

/-- **UNIFIED TWO-CONE FARKAS REDUCIBILITY CLOSER FOR ANY `ConfigOccW` (`D` AND `C`, `w₃ ≡ 0`)**:
Given any configuration occurrence `O` whose deleted map `G` admits an initial colouring `c₀`
landing in `S_init ⊆ InTwoConeBasin cf.r (ExtendsConf cf) k`, `relative_two_cone_farkas_of_basin`
produces a static Two-Cone Farkas certificate (`w₃ ≡ 0`) yielding `T.graph.Colorable 4`. -/
theorem colorable_of_two_cone_basin {n k : ℕ} {T G : SphericalMap n} {ρ : ℕ → Fin n}
    (cf : DCheck.Conf) (hr : 2 ≤ cf.r)
    (hsym : ∀ a b, intAdjOf cf a b = true → intAdjOf cf b a = true)
    {ι : Fin cf.m → Fin n}
    (O : ConfigOccW T G cf.r cf.m ρ ι (intAdjOf cf) (ringAdjOf cf))
    (S_init : (Fin cf.r → Fin 4) → Prop)
    (hbasin : ∀ κ : Fin cf.r → Fin 4, V4ProperRingCol cf.r κ → S_init κ →
      InTwoConeBasin cf.r (ExtendsConf cf) k κ)
    {c₀ : Fin n → Fin 4} (hc₀ : SimpleGraph.KempeSlide.ProperOff G.graph O.hole c₀)
    (hinit : S_init (fun i : Fin cf.r => v4Shift (c₀ (ρ 0)) (c₀ (ρ i.val)))) :
    T.graph.Colorable 4 := by
  have hc₀_full : ∀ u v, G.Adj u v → c₀ u ≠ c₀ v :=
    fun u v huv => hc₀ huv (((O.hG u v).1 huv).2.1 _) (((O.hG u v).1 huv).2.2 _)
  let c₁ : Fin n → Fin 4 := fun v => v4Shift (c₀ (ρ 0)) (c₀ v)
  have hc₁_full : ∀ u v, G.Adj u v → c₁ u ≠ c₁ v :=
    fun u v huv heq => hc₀_full u v huv (v4Shift_injective _ heq)
  have hc₁0 : c₁ (ρ 0) = 0 := v4Shift_self (c₀ (ρ 0))
  obtain ⟨c', hc', lam, hint, hring⟩ :=
    relative_two_cone_farkas_of_basin G (configOccW_toThetaRing O) hr S_init (ExtendsConf cf)
      hbasin ⟨c₁, hc₁_full, hc₁0, hinit⟩
  exact O.colorable_of_ext (fun _ _ huv _ _ => hc' _ _ huv) 1 (fun t => c' (ρ t))
    (fun _ _ => rfl) lam hint (fun a t ht hat => hring a t ht hat) hsym

end RelativeThreeConeBasin

end FourColor.TwoConeFarkas
