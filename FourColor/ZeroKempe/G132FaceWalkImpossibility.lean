import DCheckOccWalk
import PlanarSpanFarkas
import ZeroKempeObstruction
import G132SphericalMap
import G132ZeroKempeBridge
import TileTreeSphericalMap
import G132DiskImpossibility
import Pure5PhaseTransition

/-!
# Pinched-Ring (`FaceWalk` / `ConfigOccW`) Planar-Span Duality & Zero-Kempe Obstruction on `G132`

Closes the topological pinched-ring (`FaceWalk` / `ConfigOccW`) referee question in pure-kernel Lean 4
(`0 sorry`, `0 native_decide`, `0` custom axioms) in both directions:

1. **Unconditional `FaceWalk` Subgraph Non-Crossing Theorem (`FaceWalk.subgraphNC`,
   `faceWalk_subgraph_rep_nonCrossing`, `faceWalkNCPartition`)**:
   Proves by strong induction on ring length `r` (decomposing arbitrary pinches via `PinchWalk` and
   pendant folds via `FoldWalk` from `DCheckPinchGeom.lean`) that for **every** `W : FaceWalk M r ρ`
   (allowing arbitrary repeated vertices, pinches, and folds) and **every** spanning subgraph
   `H ≤ M.graph`, the boundary component partition `repOfSubgraph H (fun i => ρ i.val)` is a valid
   non-crossing set partition `NCPartition r`.

2. **Pinched-Ring Temperley–Lieb / Birkhoff–Tutte Planar Span & Farkas Soundness
   (`faceWalk_exteriorCountVec_mem_colP`, `exists_coloring_in_S0_of_farkas_cert_faceWalk`,
   `ConfigOccW.colorable_of_farkas_weight`)**:
   Proves that `exteriorCountVec G ρ q ∈ Col_ℤ(P_r)` holds unchanged for pinched/folded `FaceWalk`s,
   so **every** static Zero-Kempe Farkas certificate reduces arbitrary pinched/folded `ConfigOccW`
   occurrences with **zero Kempe swaps** and zero ring-injectivity assumptions.

3. **Pinched-Ring Annulus Pushforward & `TileTreeFaceWalkAnnulus` Obstruction
   (`faceWalk_annulusPushforward_mem_colP`, `tileTree_faceWalk_subpatch_no_zero_kempe_farkas`)**:
   Generalizes `annulusPushforward_mem_colP` and `TileTreeSubpatchAnnulus` from simple inner
   `RingFace`s to arbitrary pinched/folded inner `FaceWalk`s (`W_in : FaceWalk M_ann r_in ρ_in`)
   inside any abstract `TileTree K_tiles` (where `tileOf : Fin K_tiles → Fin 20` is NOT required to
   be injective, seamlessly accommodating multi-slice horseshoe disks `I_horse`!).
-/

namespace FourColor.ZeroKempe.G132FaceWalkImpossibility

open SimpleGraph
open SimpleGraph.RotationSystem
open SimpleGraph.SphericalMap
open FourColor.PlanarSpanFarkas
open FourColor.ZeroKempeObstruction
open FourColor.ZeroKempe.G132SphericalMap
open FourColor.ZeroKempe.G132ZeroKempeBridge
open FourColor.ZeroKempe.TileTreeSphericalMap
open FourColor.ZeroKempe.G132DiskImpossibility
open scoped BigOperators

/-! ## 1. Unconditional Subgraph Non-Crossing Theorem for Pinched/Folded `FaceWalk`s -/

/-- Explicit intersection of two spanning subgraphs on `Fin n` (avoiding lattice diamond overhead). -/
def subInter {n : ℕ} (H G' : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := H.Adj u v ∧ G'.Adj u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩

theorem subInter_le_left {n : ℕ} (H G' : SimpleGraph (Fin n)) : subInter H G' ≤ H :=
  fun _ _ h => h.1

theorem subInter_le_right {n : ℕ} (H G' : SimpleGraph (Fin n)) : subInter H G' ≤ G' :=
  fun _ _ h => h.2

theorem reachable_mono_sub {n : ℕ} {H1 H2 : SimpleGraph (Fin n)} (hle : H1 ≤ H2)
    {x y : Fin n} (hr : H1.Reachable x y) : H2.Reachable x y := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Reachable.refl _
  | cons e _ ih => exact (hle e).reachable.trans ih

/-- Subgraph non-crossing property along a periodic walk `ρ` of `G : SphericalMap n`
(`ρ` need not be vertex-injective: arbitrary pinches and folds are permitted). -/
def SubgraphNC {n : ℕ} (G : SphericalMap n) (r : ℕ) (ρ : ℕ → Fin n) : Prop :=
  ∀ (H : SimpleGraph (Fin n)), H ≤ G.graph →
    ∀ {i j k l : ℕ}, i < j → j < k → k < l → l < r →
      H.Reachable (ρ i) (ρ k) → H.Reachable (ρ j) (ρ l) → H.Reachable (ρ i) (ρ j)

/-- **Walk decomposition at a pinch cut-vertex `u`** (arbitrary subgraph analogue of `DCheckPinch.cut_reach`). -/
theorem cut_reach_sub {n : ℕ} {G GA GB : SphericalMap n} {SA SB : Fin n → Prop} {u : Fin n}
    (hint : ∀ x, SA x → SB x → x = u)
    (hcut : ∀ x y, G.Adj x y → (SA x ∧ SA y) ∨ (SB x ∧ SB y))
    (hA : ∀ x y, G.Adj x y → SA x → SA y → GA.Adj x y)
    (hB : ∀ x y, G.Adj x y → SB x → SB y → GB.Adj x y)
    {H : SimpleGraph (Fin n)} (hH : H ≤ G.graph)
    {x y : Fin n} (p : H.Walk x y) :
    (SA x → SA y → (subInter H GA.graph).Reachable x y) ∧
    (SA x → SB y → (subInter H GA.graph).Reachable x u ∧ (subInter H GB.graph).Reachable u y) ∧
    (SB x → SB y → (subInter H GB.graph).Reachable x y) ∧
    (SB x → SA y → (subInter H GB.graph).Reachable x u ∧ (subInter H GA.graph).Reachable u y) := by
  induction p with
  | nil =>
    refine ⟨fun _ _ => Reachable.refl _, fun ha hb => ?_, fun _ _ => Reachable.refl _, fun hb ha => ?_⟩
    · rw [hint _ ha hb]; exact ⟨Reachable.refl _, Reachable.refl _⟩
    · rw [hint _ ha hb]; exact ⟨Reachable.refl _, Reachable.refl _⟩
  | @cons x x' y e p ih =>
    obtain ⟨iA, iAB, iB, iBA⟩ := ih
    have eG : G.Adj x x' := hH e
    rcases hcut x x' eG with ⟨ax, ax'⟩ | ⟨bx, bx'⟩
    · have eA : (subInter H GA.graph).Reachable x x' :=
        Adj.reachable ⟨e, hA x x' eG ax ax'⟩
      refine ⟨fun _ ay => eA.trans (iA ax' ay),
        fun _ by' => ⟨eA.trans (iAB ax' by').1, (iAB ax' by').2⟩,
        fun bx by' => ?_, fun bx ay => ?_⟩
      · rw [hint x ax bx]; exact (iAB ax' by').2
      · have hx := hint x ax bx; subst hx
        exact ⟨Reachable.refl _, eA.trans (iA ax' ay)⟩
    · have eB : (subInter H GB.graph).Reachable x x' :=
        Adj.reachable ⟨e, hB x x' eG bx bx'⟩
      refine ⟨fun ax ay => ?_, fun ax by' => ?_,
        fun _ by' => eB.trans (iB bx' by'),
        fun _ ay => ⟨eB.trans (iBA bx' ay).1, (iBA bx' ay).2⟩⟩
      · have hx := hint x ax bx; subst hx; exact (iBA bx' ay).2
      · have hx := hint x ax bx; subst hx
        exact ⟨Reachable.refl _, eB.trans (iB bx' by')⟩

/-- **Pinch gluing for `SubgraphNC`** (arbitrary subgraph analogue of `DCheckPinch.TNC.pinch`). -/
theorem SubgraphNC.pinch {n r : ℕ} {G GA GB : SphericalMap n} {ρ : ℕ → Fin n}
    {SA SB : Fin n → Prop} {u : Fin n}
    (hint : ∀ x, SA x → SB x → x = u)
    (hcut : ∀ x y, G.Adj x y → (SA x ∧ SA y) ∨ (SB x ∧ SB y))
    (hA : ∀ x y, G.Adj x y → SA x → SA y → GA.Adj x y)
    (hB : ∀ x y, G.Adj x y → SB x → SB y → GB.Adj x y)
    {m : ℕ} (_hm : m < r) (h0 : ρ 0 = u) (hmu : ρ m = u)
    (hSA : ∀ t, t < m → SA (ρ t)) (hSB : ∀ t, m ≤ t → t < r → SB (ρ t))
    (TA : SubgraphNC GA m ρ) (TB : SubgraphNC GB (r - m) (fun t => ρ (m + t))) :
    SubgraphNC G r ρ := by
  intro H hH i j k l hij hjk hkl hlr h1 h2
  let HA := subInter H GA.graph
  let HB := subInter H GB.graph
  have hHA : HA ≤ GA.graph := subInter_le_right H GA.graph
  have hHB : HB ≤ GB.graph := subInter_le_right H GB.graph
  have upA : ∀ {x y : Fin n}, HA.Reachable x y → H.Reachable x y :=
    fun q => reachable_mono_sub (subInter_le_left H GA.graph) q
  have upB : ∀ {x y : Fin n}, HB.Reachable x y → H.Reachable x y :=
    fun q => reachable_mono_sub (subInter_le_left H GB.graph) q
  have W : ∀ {x y : Fin n}, H.Reachable x y →
      (SA x → SA y → HA.Reachable x y) ∧
      (SA x → SB y → HA.Reachable x u ∧ HB.Reachable u y) ∧
      (SB x → SB y → HB.Reachable x y) ∧
      (SB x → SA y → HB.Reachable x u ∧ HA.Reachable u y) :=
    fun q => cut_reach_sub (G := G) (GA := GA) (GB := GB) hint hcut hA hB hH q.some
  have hBm : ∀ t, m ≤ t → ρ (m + (t - m)) = ρ t := fun t ht => by rw [Nat.add_sub_cancel' ht]
  by_cases c1 : l < m
  · exact upA (TA HA hHA hij hjk hkl c1
      ((W h1).1 (hSA i (by omega)) (hSA k (by omega)))
      ((W h2).1 (hSA j (by omega)) (hSA l c1)))
  by_cases c2 : m ≤ i
  · have q1 := (W h1).2.2.1 (hSB i c2 (by omega)) (hSB k (by omega) (by omega))
    have q2 := (W h2).2.2.1 (hSB j (by omega) (by omega)) (hSB l (by omega) hlr)
    rw [← hBm i c2, ← hBm k (by omega)] at q1
    rw [← hBm j (by omega), ← hBm l (by omega)] at q2
    have := TB HB hHB (i := i - m) (j := j - m) (k := k - m) (l := l - m)
      (by omega) (by omega) (by omega) (by omega) q1 q2
    dsimp only at this
    rw [hBm i c2, hBm j (by omega)] at this
    exact upB this
  by_cases c3 : j < m
  · by_cases c4 : k < m
    · have q2 := (W h2).2.1 (hSA j c3) (hSB l (by omega) hlr)
      have e2 : H.Reachable (ρ j) u := upA q2.1
      rcases Nat.eq_zero_or_pos i with hi | hi
      · subst hi; rw [h0]; exact e2.symm
      · have q1 := (W h1).1 (hSA i (by omega)) (hSA k c4)
        have q2' : HA.Reachable (ρ 0) (ρ j) := by rw [h0]; exact q2.1.symm
        have := TA HA hHA (i := 0) (j := i) (k := j) (l := k) hi hij hjk c4 q2' q1
        rw [h0] at this
        exact (upA this).symm.trans e2.symm
    · have q1 := (W h1).2.1 (hSA i (by omega)) (hSB k (by omega) (by omega))
      have q2 := (W h2).2.1 (hSA j c3) (hSB l (by omega) hlr)
      exact (upA q1.1).trans (upA q2.1).symm
  · have q1 := (W h1).2.1 (hSA i (by omega)) (hSB k (by omega) (by omega))
    have e1 : H.Reachable (ρ i) u := upA q1.1
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt c3) with hj | hj
    · rw [← hj, hmu]; exact e1
    · have q2 := (W h2).2.2.1 (hSB j (by omega) (by omega)) (hSB l (by omega) hlr)
      have q1' : HB.Reachable (ρ (m + 0)) (ρ (m + (k - m))) := by
        rw [Nat.add_zero, hmu, hBm k (by omega)]; exact q1.2
      rw [← hBm j (by omega), ← hBm l (by omega)] at q2
      have := TB HB hHB (i := 0) (j := j - m) (k := k - m) (l := l - m)
        (by omega) (by omega) (by omega) (by omega) q1' q2
      dsimp only at this
      rw [Nat.add_zero, hmu, hBm j (by omega)] at this
      exact e1.trans (upB this)

/-- Cyclic rotation invariance of `SubgraphNC`. -/
theorem SubgraphNC.of_rot {n r a : ℕ} {G : SphericalMap n} {ρ : ℕ → Fin n}
    (_ha : a < r) (hper : ∀ t, ρ (t + r) = ρ t)
    (R : SubgraphNC G r (fun t => ρ (a + t))) : SubgraphNC G r ρ := by
  intro H hH i j k l hij hjk hkl hlr h1 h2
  have T : ∀ {x y z w : ℕ}, x < y → y < z → z < w → w < r →
      H.Reachable (ρ (a + x)) (ρ (a + z)) →
      H.Reachable (ρ (a + y)) (ρ (a + w)) →
      H.Reachable (ρ (a + x)) (ρ (a + y)) :=
    fun h0 h1' h2' h3' => R H hH h0 h1' h2' h3'
  have up : ∀ p, a ≤ p → ρ (a + (p - a)) = ρ p := fun p hp => by rw [Nat.add_sub_cancel' hp]
  have dn : ∀ p, p < a → ρ (a + (p + r - a)) = ρ p := fun p hp => by
    rw [show a + (p + r - a) = p + r by omega, hper]
  by_cases hi : a ≤ i
  · have := T (x := i - a) (y := j - a) (z := k - a) (w := l - a)
      (by omega) (by omega) (by omega) (by omega)
      (by rwa [up i hi, up k (by omega)]) (by rwa [up j (by omega), up l (by omega)])
    rwa [up i hi, up j (by omega)] at this
  by_cases hj : a ≤ j
  · have := T (x := j - a) (y := k - a) (z := l - a) (w := i + r - a)
      (by omega) (by omega) (by omega) (by omega)
      (by rwa [up j hj, up l (by omega)]) (by rw [up k (by omega), dn i (by omega)]; exact h1.symm)
    rw [up j hj, up k (by omega)] at this
    exact h1.trans this.symm
  by_cases hk : a ≤ k
  · have := T (x := k - a) (y := l - a) (z := i + r - a) (w := j + r - a)
      (by omega) (by omega) (by omega) (by omega)
      (by rw [up k hk, dn i (by omega)]; exact h1.symm)
      (by rw [up l (by omega), dn j (by omega)]; exact h2.symm)
    rw [up k hk, up l (by omega)] at this
    exact (h1.trans this).trans h2.symm
  by_cases hl : a ≤ l
  · have := T (x := l - a) (y := i + r - a) (z := j + r - a) (w := k + r - a)
      (by omega) (by omega) (by omega) (by omega)
      (by rw [up l hl, dn j (by omega)]; exact h2.symm)
      (by rw [dn i (by omega), dn k (by omega)]; exact h1)
    rw [up l hl, dn i (by omega)] at this
    exact this.symm.trans h2.symm
  · have := T (x := i + r - a) (y := j + r - a) (z := k + r - a) (w := l + r - a)
      (by omega) (by omega) (by omega) (by omega)
      (by rwa [dn i (by omega), dn k (by omega)]) (by rwa [dn j (by omega), dn l (by omega)])
    rwa [dn i (by omega), dn j (by omega)] at this

/-- Base case: every simple `RingFace` satisfies `SubgraphNC` (`PlanarSpanFarkas.subgraph_rep_nonCrossing`). -/
theorem RingFace.subgraphNC {n r : ℕ} {G : SphericalMap n} {ρ : ℕ → Fin n}
    (R : RingFace G r ρ) : SubgraphNC G r ρ := by
  intro H hH i j k l hij hjk hkl hlr hik hjl
  let ii : Fin r := ⟨i, by omega⟩
  let jj : Fin r := ⟨j, by omega⟩
  let kk : Fin r := ⟨k, by omega⟩
  let ll : Fin r := ⟨l, hlr⟩
  have h1 : repOfSubgraph H (fun t : Fin r => ρ t.val) ii =
      repOfSubgraph H (fun t : Fin r => ρ t.val) kk :=
    (repOfSubgraph_eq_iff H (fun t : Fin r => ρ t.val) ii kk).mpr hik
  have h2 : repOfSubgraph H (fun t : Fin r => ρ t.val) jj =
      repOfSubgraph H (fun t : Fin r => ρ t.val) ll :=
    (repOfSubgraph_eq_iff H (fun t : Fin r => ρ t.val) jj ll).mpr hjl
  have h3 := subgraph_rep_nonCrossing G R H hH ii jj kk ll hij hjk hkl h1 h2
  exact (repOfSubgraph_eq_iff H (fun t : Fin r => ρ t.val) ii jj).mp h3

/-- Inductive pinch step (`d ≥ 3`) for `SubgraphNC`. -/
theorem PinchWalk.subgraphNC {n r m : ℕ} {G : SphericalMap n} {ρ : ℕ → Fin n}
    (P : PinchWalk G r m ρ)
    (IH : ∀ N : SphericalMap n, FaceWalk N (r - m) (arcB r m ρ) → SubgraphNC N (r - m) (arcB r m ρ)) :
    SubgraphNC G r ρ := by
  classical
  have hm := P.three; have hr := P.threeB
  obtain ⟨c, hc⟩ := exists_cycPotential' P.cycA
  obtain ⟨GA, hGA, hleA, specA⟩ := subgraph_tracked G (sideG G (P.SA c)) (sideG_le _ _)
  obtain ⟨GB, hGB, hleB, specB⟩ := subgraph_tracked G (sideG G (P.SB c)) (sideG_le _ _)
  have RA : SubgraphNC GA m (arcA m ρ) := RingFace.subgraphNC (P.ringFaceA hc hGA hleA specA)
  have RB : SubgraphNC GB (r - m) (arcB r m ρ) := IH GB (P.walkB hc hGB hleB specB)
  have TA : SubgraphNC GA m ρ := by
    intro H hH i j k l hij hjk hkl hlm h1 h2
    have := RA H hH hij hjk hkl hlm
      (by rwa [arcA_lt (show i < m by omega), arcA_lt (show k < m by omega)])
      (by rwa [arcA_lt (show j < m by omega), arcA_lt hlm])
    rwa [arcA_lt (show i < m by omega), arcA_lt (show j < m by omega)] at this
  have hB : ∀ t, t < r - m → arcB r m ρ t = ρ (m + t) :=
    fun t ht => by simp [arcB, Nat.mod_eq_of_lt ht]
  have TB : SubgraphNC GB (r - m) (fun t => ρ (m + t)) := by
    intro H hH i j k l hij hjk hkl hlm h1 h2
    have := RB H hH hij hjk hkl hlm
      (by rwa [hB i (by omega), hB k (by omega)])
      (by rwa [hB j (by omega), hB l hlm])
    rwa [hB i (by omega), hB j (by omega)] at this
  exact SubgraphNC.pinch (G := G) (GA := GA) (GB := GB) (SA := P.SA c) (SB := P.SB c) (u := ρ 0)
    (fun x hx hb => by rcases hb with hb | hb; exact absurd hx hb; exact hb)
    (P.hcut hc)
    (fun x y e hx hy => by show GA.graph.Adj x y; rw [hGA]; exact ⟨e, hx, hy⟩)
    (fun x y e hx hy => by show GB.graph.Adj x y; rw [hGB]; exact ⟨e, hx, hy⟩)
    (by omega) rfl P.pin
    (fun t ht => P.sa_ring ht) (fun t h1 h2 => P.sb_ring hc h1 (by omega)) TA TB

/-- Inductive fold step (`d = 2`, pendant ring vertex) for `SubgraphNC`. -/
theorem FoldWalk.subgraphNC {n r : ℕ} {G : SphericalMap n} {ρ : ℕ → Fin n}
    (F : FoldWalk G r ρ)
    (IH : ∀ N : SphericalMap n, FaceWalk N (r - 2) (arcB r 2 ρ) → SubgraphNC N (r - 2) (arcB r 2 ρ)) :
    SubgraphNC G r ρ := by
  classical
  have hr := F.threeB
  obtain ⟨GA, hGA, _hleA, _⟩ := subgraph_tracked G (sideG G (fun x => x = ρ 0 ∨ x = ρ 1)) (sideG_le _ _)
  obtain ⟨GB, hGB, hleB, specB⟩ := subgraph_tracked G (sideG G (fun x => x ≠ ρ 1)) (sideG_le _ _)
  have RB : SubgraphNC GB (r - 2) (arcB r 2 ρ) := IH GB (F.walkB hGB hleB specB)
  have hB : ∀ t, t < r - 2 → arcB r 2 ρ t = ρ (2 + t) :=
    fun t ht => by simp [arcB, Nat.mod_eq_of_lt ht]
  have TB : SubgraphNC GB (r - 2) (fun t => ρ (2 + t)) := by
    intro H hH i j k l hij hjk hkl hlm h1 h2
    have := RB H hH hij hjk hkl hlm
      (by rwa [hB i (by omega), hB k (by omega)])
      (by rwa [hB j (by omega), hB l hlm])
    rwa [hB i (by omega), hB j (by omega)] at this
  have TA : SubgraphNC GA 2 ρ := fun _ _ {_ _ _ _} hij hjk hkl hlm => by omega
  exact SubgraphNC.pinch (G := G) (GA := GA) (GB := GB)
    (SA := fun x => x = ρ 0 ∨ x = ρ 1) (SB := fun x => x ≠ ρ 1) (u := ρ 0)
    (fun x hx hb => by rcases hx with hx | hx; exact hx; exact absurd hx hb)
    (fun x y e => by
      by_cases hx : x = ρ 1
      · subst hx; exact Or.inl ⟨Or.inr rfl, Or.inl (F.pendant e)⟩
      · by_cases hy : y = ρ 1
        · subst hy; exact Or.inl ⟨Or.inl (F.pendant e.symm), Or.inr rfl⟩
        · exact Or.inr ⟨hx, hy⟩)
    (fun x y e hx hy => by show GA.graph.Adj x y; rw [hGA]; exact ⟨e, hx, hy⟩)
    (fun x y e hx hy => by show GB.graph.Adj x y; rw [hGB]; exact ⟨e, hx, hy⟩)
    (by omega) rfl F.fold
    (fun t ht => by
      rcases Nat.lt_or_ge t 1 with h1 | h1
      · left; rw [show t = 0 by omega]
      · right; rw [show t = 1 by omega])
    (fun t h1 h2 => F.ne_x h1 (by omega)) TA TB

/-- **UNCONDITIONAL `FaceWalk` SUBGRAPH NON-CROSSING THEOREM**:
Every `FaceWalk G r ρ` (with arbitrary repeated vertices, pinches, and folds) satisfies `SubgraphNC`. -/
theorem FaceWalk.subgraphNC :
    ∀ (r : ℕ) {n : ℕ} {G : SphericalMap n} {ρ : ℕ → Fin n}, FaceWalk G r ρ → SubgraphNC G r ρ := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro n G ρ W
    classical
    by_cases hr3 : r ≤ 3
    · exact fun _ _ {_ _ _ _} hij hjk hkl hlr => by omega
    have hex : ∃ d, 0 < d ∧ ∃ s, s < r ∧ ρ s = ρ (s + d) :=
      ⟨r, W.pos, 0, W.pos, by rw [zero_add]; exact (W.per 0).symm.trans (by rw [zero_add])⟩
    obtain ⟨hd0, s0, hs0, e0⟩ := Nat.find_spec hex
    set d := Nat.find hex
    have hmin : ∀ d', 0 < d' → d' < d → ∀ s, ρ s ≠ ρ (s + d') := by
      intro d' h0 hlt s e
      exact Nat.find_min hex hlt ⟨h0, s % r, Nat.mod_lt _ W.pos,
        (per_mod' W.per s).trans
          (e.trans (per_cong W.per (Nat.ModEq.add_right d' (Nat.mod_modEq s r)).symm))⟩
    by_cases hdr : r ≤ d
    · have inj : ∀ s t, s < r → t < r → ρ s = ρ t → s = t := by
        intro s t hs ht e
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · exact hmin (t - s) (by omega) (by omega) s (by rw [Nat.add_sub_cancel' hlt.le]; exact e)
        · exact hmin (s - t) (by omega) (by omega) t (by rw [Nat.add_sub_cancel' hlt.le]; exact e.symm)
      exact RingFace.subgraphNC (show RingFace G r ρ from ⟨W.pos, W.per, W.adj, W.step, inj⟩)
    push Not at hdr
    set σ : ℕ → Fin n := fun t => ρ (s0 + t) with hσ
    have Wσ : FaceWalk G r σ := W.rot s0
    have hpin : σ d = σ 0 := by simp only [hσ, Nat.add_zero]; exact e0.symm
    have injA : ∀ p q, p < d → q < d → σ p = σ q → p = q := by
      intro p q hp hq e
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact hmin (q - p) (by omega) (by omega) (s0 + p)
          (by rw [show s0 + p + (q - p) = s0 + q by omega]; exact e)
      · exact hmin (p - q) (by omega) (by omega) (s0 + q)
          (by rw [show s0 + q + (p - q) = s0 + p by omega]; exact e.symm)
    have hd1 : d ≠ 1 := by
      intro h1; apply (W.adj s0).ne; rw [e0, h1]
    apply SubgraphNC.of_rot (a := s0) hs0 W.per
    rcases Nat.lt_or_ge d 3 with hd3 | hd3
    · have hd2 : d = 2 := by omega
      have hfold : σ 2 = σ 0 := by rw [← hd2]; exact hpin
      have hpend : ∀ {y : Fin n}, G.Adj (σ 1) y → y = σ 0 :=
        fun e => pendant_of_fold Wσ.adj (Wσ.step 0) hfold e
      have F : FoldWalk G r σ := by
        refine ⟨by omega, Wσ.per, Wσ.adj, Wσ.step, hfold, fun t ht e => ?_, Wσ.dinj⟩
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · subst h0; exact absurd e (Wσ.adj 0).ne
        · have hn : σ (t + 1) = σ 0 := hpend (e ▸ Wσ.adj t)
          exact Wσ.dinj t 1 ht (by omega) e (by rw [hn, hfold])
      exact FoldWalk.subgraphNC F (fun N WN => ih (r - 2) (by omega) WN)
    · have hB : d + 3 ≤ r := by
        by_contra hlt
        rcases Nat.lt_or_ge (d + 1) r with h2 | h2
        · have e2 : σ d = σ (d + 2) := by
            rw [hpin, show d + 2 = r by omega]; simp only [hσ, Nat.add_zero, W.per]
          exact hmin 2 (by omega) (by omega) (s0 + d) (by simpa [hσ, Nat.add_assoc] using e2)
        · apply (Wσ.adj d).ne
          rw [hpin, show d + 1 = r by omega]; simp only [hσ, Nat.add_zero, W.per]
      have P : PinchWalk G r d σ := ⟨hd3, hB, Wσ.per, Wσ.adj, Wσ.step, hpin, injA, Wσ.dinj⟩
      exact PinchWalk.subgraphNC P (fun N WN => ih (r - d) (by omega) WN)

/-- Boundary reachability partition of any `H ≤ M.graph` along any `FaceWalk M r ρ` is non-crossing. -/
theorem faceWalk_subgraph_rep_nonCrossing {n r : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (W : FaceWalk M r ρ) (H : SimpleGraph (Fin n)) (hH : H ≤ M.graph) :
    ∀ i j k l : Fin r, i < j → j < k → k < l →
      repOfSubgraph H (fun t : Fin r => ρ t.val) i = repOfSubgraph H (fun t : Fin r => ρ t.val) k →
      repOfSubgraph H (fun t : Fin r => ρ t.val) j = repOfSubgraph H (fun t : Fin r => ρ t.val) l →
      repOfSubgraph H (fun t : Fin r => ρ t.val) i = repOfSubgraph H (fun t : Fin r => ρ t.val) j := by
  intro i j k l hij hjk hkl hik hjl
  rw [repOfSubgraph_eq_iff] at hik hjl ⊢
  exact FaceWalk.subgraphNC r W H hH hij hjk hkl l.isLt hik hjl

/-- Canonical `NCPartition r` induced by a spanning subgraph `H ≤ M.graph` on a `FaceWalk M r ρ`. -/
noncomputable def faceWalkNCPartition {n r : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (W : FaceWalk M r ρ) (H : SimpleGraph (Fin n)) (hH : H ≤ M.graph) : NCPartition r where
  rep := repOfSubgraph H (fun i : Fin r => ρ i.val)
  rep_le := repOfSubgraph_le H (fun i : Fin r => ρ i.val)
  rep_idem := repOfSubgraph_idem H (fun i : Fin r => ρ i.val)
  nonCrossing := faceWalk_subgraph_rep_nonCrossing M W H hH

/-! ## 2. Pinched-Ring Planar Span Theorem & Zero-Kempe `ConfigOccW` Soundness -/

/-- **PINCHED-RING (`FaceWalk`) PLANAR SPAN THEOREM**:
Every planar exterior `G ≤ M.graph` around an arbitrary pinched/folded `W : FaceWalk M r ρ` has
exact integer colouring-count vector `exteriorCountVec G ρ q ∈ Col_ℤ(P_r)`. -/
theorem faceWalk_exteriorCountVec_eq_planarSpan_mul {n r q : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (W : FaceWalk M r ρ) (G : SimpleGraph (Fin n)) (hsub : G ≤ M.graph) :
    ∃ y : NCPartition r → ℤ,
      ∀ κ : Fin r → Fin q,
        exteriorCountVec G (fun i : Fin r => ρ i.val) q κ =
          ∑ π : NCPartition r, y π * ncBasisVec π κ := by
  classical
  let πOf (A : Finset (Sym2 (Fin n))) : NCPartition r :=
    if hA : A ∈ G.edgeFinset.powerset then
      faceWalkNCPartition M W (subGraphOfEdges A) ((subGraphOfEdges_le hA).trans hsub)
    else
      faceWalkNCPartition M W ⊥ (fun _ _ h => False.elim h)
  let y : NCPartition r → ℤ := fun π =>
    ∑ A ∈ G.edgeFinset.powerset.filter (fun A => πOf A = π),
      (-1 : ℤ) ^ A.card * (q : ℤ) ^ (interiorCompCount (subGraphOfEdges A) (fun i : Fin r => ρ i.val))
  refine ⟨y, fun κ => ?_⟩
  rw [whitney_cluster_expansion G (fun i : Fin r => ρ i.val) κ]
  have hpart :
      (∑ A ∈ G.edgeFinset.powerset,
        (-1 : ℤ) ^ A.card *
          (q : ℤ) ^ (interiorCompCount (subGraphOfEdges A) (fun i : Fin r => ρ i.val)) *
          (if ∀ i : Fin r, κ i = κ (repOfSubgraph (subGraphOfEdges A) (fun i : Fin r => ρ i.val) i)
            then 1 else 0)) =
      ∑ π : NCPartition r,
        ∑ A ∈ G.edgeFinset.powerset.filter (fun A => πOf A = π),
          (-1 : ℤ) ^ A.card *
            (q : ℤ) ^ (interiorCompCount (subGraphOfEdges A) (fun i : Fin r => ρ i.val)) *
            ncBasisVec π κ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := πOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro π _
    apply Finset.sum_congr rfl
    intro A hA
    have hAmem := (Finset.mem_filter.mp hA).1
    have hAeq := (Finset.mem_filter.mp hA).2
    have hrep : (πOf A).rep = repOfSubgraph (subGraphOfEdges A) (fun i : Fin r => ρ i.val) := by
      simp only [πOf, dite_eq_left hAmem]
      rfl
    rw [← hAeq, ncBasisVec, hrep]
  rw [hpart]
  apply Finset.sum_congr rfl
  intro π _
  rw [Finset.sum_mul]

theorem faceWalk_exteriorCountVec_mem_colP {n r q : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (W : FaceWalk M r ρ) (G : SimpleGraph (Fin n)) (hsub : G ≤ M.graph) :
    exteriorCountVec G (fun i : Fin r => ρ i.val) q ∈
      Submodule.span ℤ (Set.range (ncBasisVec (r := r) (q := q))) := by
  obtain ⟨y, hy⟩ := faceWalk_exteriorCountVec_eq_planarSpan_mul (q := q) M W G hsub
  have heq : exteriorCountVec G (fun i : Fin r => ρ i.val) q =
      ∑ π : NCPartition r, y π • ncBasisVec (r := r) (q := q) π := by
    funext κ
    rw [hy κ, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro π _; rfl
  rw [heq]
  exact Submodule.sum_mem _ fun π _ =>
    Submodule.smul_mem _ (y π) (Submodule.subset_span ⟨π, rfl⟩)

theorem faceWalk_fin_adj {n r : ℕ} {M : SphericalMap n} {ρ : ℕ → Fin n}
    (W : FaceWalk M r ρ) (i : Fin r) :
    M.Adj (ρ i.val) (ρ ((i.val + 1) % r)) := by
  have hmod : ρ ((i.val + 1) % r) = ρ (i.val + 1) := by
    by_cases h : i.val + 1 < r
    · rw [Nat.mod_eq_of_lt h]
    · have heq : i.val + 1 = r := by omega
      rw [heq, Nat.mod_self, show r = 0 + r by omega, W.per 0]
  rw [hmod]
  exact W.adj i.val

/-- **PINCHED-RING (`FaceWalk`) ZERO-KEMPE FARKAS REDUCIBILITY THEOREM**:
Every static Zero-Kempe Farkas weight `w` (`wᵀ P_r = 0`, `w > 0` on `Proper \ S0`) forces every
`q`-colourable planar exterior `M` around ANY pinched/folded `W : FaceWalk M r ρ` to admit a proper
`q`-colouring whose boundary restriction lands in `S0` (with **zero Kempe swaps**). -/
theorem exists_coloring_in_S0_of_farkas_cert_faceWalk {n r q : ℕ} (M : SphericalMap n)
    {ρ : ℕ → Fin n} (W : FaceWalk M r ρ)
    (S0 : (Fin r → Fin q) → Prop)
    (w : (Fin r → Fin q) → ℤ)
    (hw_supp : ∀ κ, ¬ ProperRingColoring r q κ → w κ = 0)
    (hnull : ∀ π : NCPartition r, π.Proper →
      ∑ κ : Fin r → Fin q, w κ * ncBasisVec π κ = 0)
    (hpos : ∀ κ : Fin r → Fin q, ProperRingColoring r q κ → ¬ S0 κ → 0 < w κ)
    (hcol : ∃ c : Fin n → Fin q, ∀ u v, M.Adj u v → c u ≠ c v) :
    ∃ c : Fin n → Fin q,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧ S0 (fun i : Fin r => c (ρ i.val)) := by
  classical
  by_contra hnone
  push Not at hnone
  obtain ⟨y, hy⟩ := faceWalk_exteriorCountVec_eq_planarSpan_mul (q := q) M W M.graph le_rfl
  have hnull_all : ∀ π : NCPartition r, ∑ κ : Fin r → Fin q, w κ * ncBasisVec π κ = 0 := by
    intro π
    by_cases hp : π.Proper
    · exact hnull π hp
    · apply Finset.sum_eq_zero; intro κ _
      by_cases hκ : ProperRingColoring r q κ
      · rw [ncBasisVec_eq_zero_of_not_proper hκ hp, mul_zero]
      · rw [hw_supp κ hκ, zero_mul]
  have hdot_zero :
      ∑ κ : Fin r → Fin q, w κ * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) q κ = 0 := by
    calc
      ∑ κ : Fin r → Fin q, w κ * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) q κ
          = ∑ κ : Fin r → Fin q, w κ * ∑ π : NCPartition r, y π * ncBasisVec π κ := by
            apply Finset.sum_congr rfl; intro κ _; rw [hy κ]
      _ = ∑ κ : Fin r → Fin q, ∑ π : NCPartition r, y π * (w κ * ncBasisVec π κ) := by
            apply Finset.sum_congr rfl; intro κ _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro π _; ring
      _ = ∑ π : NCPartition r, ∑ κ : Fin r → Fin q, y π * (w κ * ncBasisVec π κ) := Finset.sum_comm
      _ = ∑ π : NCPartition r, y π * ∑ κ : Fin r → Fin q, w κ * ncBasisVec π κ := by
            apply Finset.sum_congr rfl; intro π _; rw [← Finset.mul_sum]
      _ = 0 := by
            apply Finset.sum_eq_zero; intro π _; rw [hnull_all π, mul_zero]
  obtain ⟨c₀, hc₀⟩ := hcol
  let κ₀ : Fin r → Fin q := fun i => c₀ (ρ i.val)
  have hκ₀_prop : ProperRingColoring r q κ₀ := fun i => hc₀ _ _ (faceWalk_fin_adj W i)
  have hκ₀_bad : ¬ S0 κ₀ := hnone c₀ hc₀
  have hκ₀_wpos : 0 < w κ₀ := hpos κ₀ hκ₀_prop hκ₀_bad
  have hκ₀_xpos : 0 < exteriorCountVec M.graph (fun i : Fin r => ρ i.val) q κ₀ := by
    unfold exteriorCountVec
    have hmem : c₀ ∈ Finset.univ.filter (fun c : Fin n → Fin q =>
        (∀ u v, M.Adj u v → c u ≠ c v) ∧ (∀ i : Fin r, c (ρ i.val) = κ₀ i)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hc₀, fun _ => rfl⟩
    exact Int.natCast_pos.mpr (Finset.card_pos.mpr ⟨c₀, hmem⟩)
  have hterm_nonneg : ∀ κ : Fin r → Fin q,
      0 ≤ w κ * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) q κ := by
    intro κ
    by_cases hκ : ProperRingColoring r q κ
    · by_cases hS : S0 κ
      · have hx0 : exteriorCountVec M.graph (fun i : Fin r => ρ i.val) q κ = 0 := by
          unfold exteriorCountVec
          suffices hempty : Finset.univ.filter (fun c : Fin n → Fin q =>
              (∀ u v, M.Adj u v → c u ≠ c v) ∧ (∀ i : Fin r, c (ρ i.val) = κ i)) = ∅ by
            rw [hempty]; simp
          rw [Finset.filter_eq_empty_iff]
          intro c _ ⟨hc, hbd⟩
          have heq : (fun i : Fin r => c (ρ i.val)) = κ := funext hbd
          exact hnone c hc (heq ▸ hS)
        rw [hx0, mul_zero]
      · exact mul_nonneg (le_of_lt (hpos κ hκ hS)) (exteriorCountVec_nonneg _ _ _ _)
    · rw [hw_supp κ hκ, zero_mul]
  have hsum_pos : 0 < ∑ κ : Fin r → Fin q,
      w κ * exteriorCountVec M.graph (fun i : Fin r => ρ i.val) q κ :=
    Finset.sum_pos' (fun κ _ => hterm_nonneg κ) ⟨κ₀, Finset.mem_univ κ₀, mul_pos hκ₀_wpos hκ₀_xpos⟩
  omega

/-- **END-TO-END `ConfigOccW` ZERO-KEMPE GLUING THEOREM**:
Any configuration `(r, m, intAdj, ringAdj)` certified by a Zero-Kempe Farkas weight `w` reduces
every pinched/folded `ConfigOccW T G r m ρ ι intAdj ringAdj` occurrence (`G` 4-colourable ⇒ `T`
4-colourable) with **zero Kempe swaps**! -/
theorem ConfigOccW.colorable_of_zero_kempe_farkas {n r m : ℕ} {T G : SphericalMap n}
    {ρ : ℕ → Fin n} {ι : Fin m → Fin n} {intAdj : Fin m → Fin m → Bool} {ringAdj : Fin m → ℕ → Bool}
    (O : ConfigOccW T G r m ρ ι intAdj ringAdj)
    (hsym : ∀ a b, intAdj a b = true → intAdj b a = true)
    (w : (Fin r → Fin 4) → ℤ)
    (hw_supp : ∀ κ, ¬ ProperRingColoring r 4 κ → w κ = 0)
    (hnull : ∀ π : NCPartition r, π.Proper → ∑ κ : Fin r → Fin 4, w κ * ncBasisVec π κ = 0)
    (hpos : ∀ κ : Fin r → Fin 4, ProperRingColoring r 4 κ →
      ¬ (∃ lam : Fin m → Fin 4,
          (∀ a b, intAdj a b = true → lam a ≠ lam b) ∧
          (∀ a (t : Fin r), ringAdj a t.val = true → lam a ≠ κ t)) →
      0 < w κ)
    (hcolG : G.graph.Colorable 4) :
    T.graph.Colorable 4 := by
  obtain ⟨cG⟩ := hcolG
  let S0_occ : (Fin r → Fin 4) → Prop := fun κ =>
    ∃ lam : Fin m → Fin 4,
      (∀ a b, intAdj a b = true → lam a ≠ lam b) ∧
      (∀ a (t : Fin r), ringAdj a t.val = true → lam a ≠ κ t)
  obtain ⟨c, hc_prop, lam, hint, hring⟩ :=
    exists_coloring_in_S0_of_farkas_cert_faceWalk G O.ring S0_occ w hw_supp hnull hpos
      ⟨cG, fun u v huv => cG.valid huv⟩
  exact O.colorable_of_ext (fun {_ _} huv _ _ => hc_prop _ _ huv) (Equiv.refl (Fin 4))
    (fun t => if ht : t < r then c (ρ t) else 0)
    (fun t ht => by simp only [dite_eq_left ht]; rfl)
    lam hint
    (fun a t ht hat => by simp only [dite_eq_left ht]; exact hring a ⟨t, ht⟩ hat)
    hsym

/-! ## 3. Pinched-Ring Annulus Pushforward & `TileTreeFaceWalkAnnulus` Obstruction -/

/-- Canonical dart `⟨(ρ t, ρ (t + 1)), W.adj t⟩` of a `FaceWalk W`. -/
def walkDart {n r : ℕ} {M : SphericalMap n} {ρ : ℕ → Fin n} (W : FaceWalk M r ρ) (t : ℕ) : M.Dart :=
  ⟨(ρ t, ρ (t + 1)), W.adj t⟩

theorem walkDart_faceOf_eq {n r : ℕ} {M : SphericalMap n} {ρ : ℕ → Fin n}
    (W : FaceWalk M r ρ) (t : ℕ) :
    M.faceOf (walkDart W t) = M.faceOf (walkDart W 0) := by
  have hit : M.rotation.faceNext^[t] (walkDart W 0) = walkDart W t := by
    induction t with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; exact W.step k
  have hrel : M.rotation.FaceRelation (walkDart W 0) (walkDart W t) :=
    (M.rotation.face_relation_iff_iterate _ _).2 ⟨t, hit⟩
  exact ((M.rotation.face_of_eq_iff _ _).2 hrel).symm

/-- **Single-Partition Pinched-Ring (`FaceWalk`) Annulus Pushforward**:
Pushing `ncBasisVec π` inward across a planar annulus `H ≤ M.graph` from a simple outer
`R_out : RingFace M r_out ρ_out` to an arbitrary pinched/folded inner `W_in : FaceWalk M r_in ρ_in`
lands in `Col_ℤ(P_{r_in})`. -/
theorem faceWalk_annulusPushforward_ncBasisVec_mem_colP {n r_out r_in q : ℕ} (M : SphericalMap n)
    {ρ_out ρ_in : ℕ → Fin n}
    (R_out : RingFace M r_out ρ_out) (W_in : FaceWalk M r_in ρ_in)
    (hdiff : M.faceOf (ringDart R_out 0) ≠ M.faceOf (walkDart W_in 0))
    (H : SimpleGraph (Fin n)) (hH : H ≤ M.graph)
    (π : NCPartition r_out) :
    annulusPushforward H (fun j : Fin r_out => ρ_out j.val) (fun i : Fin r_in => ρ_in i.val)
      (ncBasisVec (r := r_out) (q := q) π) ∈
      Submodule.span ℤ (Set.range (ncBasisVec (r := r_in) (q := q))) := by
  classical
  have ⟨hcb, hcrep, hcnc⟩ := ncForestChords_props π
  obtain ⟨M', hle, hchords, hfn, _⟩ :=
    embed_nc_chords (ncForestChords π).length M R_out (ncForestChords π) le_rfl hcb hcnc
  -- W_in lifts cleanly to a FaceWalk of M' (preserving all pinches and folds!)
  have hWin' : FaceWalk M' r_in ρ_in := by
    refine ⟨W_in.pos, W_in.per, fun t => hle (W_in.adj t), ?_, W_in.dinj⟩
    intro t
    have hft : M.faceOf (walkDart W_in t) = M.faceOf (walkDart W_in 0) := walkDart_faceOf_eq W_in t
    have hne : M.faceOf (walkDart W_in t) ≠ M.faceOf (ringDart R_out 0) := by
      rw [hft]; exact hdiff.symm
    have hstep := hfn (walkDart W_in t) hne
    have hWs : M.rotation.faceNext (walkDart W_in t) = walkDart W_in (t + 1) := W_in.step t
    rw [hWs] at hstep
    exact hstep
  let F_edges : Finset (Sym2 (Fin n)) :=
    (ncForestChords π).toFinset.image (fun p => s(ρ_out p.1, ρ_out p.2))
  have hF_sub : ∀ e ∈ F_edges, e ∈ M'.graph.edgeFinset := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact M'.graph.mem_edgeFinset.mpr (hchords p (List.mem_toFinset.mp hp))
  have hF_compat : ∀ c : Fin n → Fin q,
      (∀ e ∈ F_edges, monoEdge c e) ↔
      (∀ j : Fin r_out, c (ρ_out j.val) = c (ρ_out (π.rep j).val)) := by
    intro c
    constructor
    · intro hmono j
      let Gf : SimpleGraph (Fin r_out) :=
        { Adj := fun a b =>
            (a.val, b.val) ∈ ncForestChords π ∨ (b.val, a.val) ∈ ncForestChords π
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun a h => by rcases h with h | h <;> have := (hcb _ h).1 <;> omega⟩ }
      have hreach : Gf.Reachable (π.rep j) j :=
        ncForestChords_reachable π Gf (fun p hp _ _ => Or.inl hp) j
      obtain ⟨w⟩ := hreach
      suffices ∀ {x y : Fin r_out}, Gf.Walk x y → c (ρ_out x.val) = c (ρ_out y.val) by
        exact (this w).symm
      intro x y walk
      induction walk with
      | nil => rfl
      | @cons x y z hxy _ ih =>
        have hcx : c (ρ_out x.val) = c (ρ_out y.val) := by
          rcases hxy with h | h
          · exact hmono _ (Finset.mem_image.mpr ⟨(x.val, y.val), List.mem_toFinset.mpr h, rfl⟩)
          · exact (hmono _ (Finset.mem_image.mpr ⟨(y.val, x.val), List.mem_toFinset.mpr h, rfl⟩)).symm
        exact hcx.trans ih
    · intro hcompat e he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      have hp' := List.mem_toFinset.mp hp
      have hpb := hcb p hp'
      have hrep := hcrep p hp' (by omega) hpb.2
      show c (ρ_out p.1) = c (ρ_out p.2)
      rw [hcompat ⟨p.1, by omega⟩, hcompat ⟨p.2, hpb.2⟩, hrep]
  have hexpand : ∀ κ_in : Fin r_in → Fin q,
      annulusPushforward H (fun j : Fin r_out => ρ_out j.val) (fun i : Fin r_in => ρ_in i.val)
        (ncBasisVec (r := r_out) (q := q) π) κ_in =
      ∑ A ∈ H.edgeFinset.powerset,
        (-1 : ℤ) ^ A.card *
          ((q : ℤ) ^ (interiorCompCount (subGraphOfEdges (A ∪ F_edges)) (fun i : Fin r_in => ρ_in i.val)) *
            (if ∀ i : Fin r_in, κ_in i =
                κ_in (repOfSubgraph (subGraphOfEdges (A ∪ F_edges)) (fun i : Fin r_in => ρ_in i.val) i)
              then 1 else 0)) := by
    intro κ_in
    unfold annulusPushforward
    have hite1 : ∀ (P Q R S : Prop) [Decidable P] [Decidable Q] [Decidable R] [Decidable S],
        (R ↔ S) →
        (if P ∧ Q then (if S then (1 : ℤ) else 0) else 0) =
        (if Q then (1 : ℤ) else 0) * (if R then (1 : ℤ) else 0) * (if P then (1 : ℤ) else 0) := by
      intro P Q R S _ _ _ _ hRS
      by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR, ← hRS]
    have hite2 : ∀ (Q R A_p U_p : Prop) [Decidable Q] [Decidable R] [Decidable A_p] [Decidable U_p] (sgn : ℤ),
        (U_p ↔ A_p ∧ R) →
        (if Q then (1 : ℤ) else 0) * (if R then (1 : ℤ) else 0) * (if A_p then sgn else 0) =
        sgn * (if U_p ∧ Q then (1 : ℤ) else 0) := by
      intro Q R A_p U_p _ _ _ _ sgn hU
      by_cases hQ : Q <;> by_cases hR : R <;> by_cases hA : A_p <;> simp [hQ, hR, hA, hU]
    have hrew1 :
        (∑ c ∈ Finset.univ.filter (fun c : Fin n → Fin q =>
            (∀ u v, H.Adj u v → c u ≠ c v) ∧ (∀ i : Fin r_in, c (ρ_in i.val) = κ_in i)),
          ncBasisVec (r := r_out) (q := q) π (fun j : Fin r_out => c (ρ_out j.val))) =
        ∑ c : Fin n → Fin q,
          (if ∀ i : Fin r_in, c (ρ_in i.val) = κ_in i then (1 : ℤ) else 0) *
          (if ∀ e ∈ F_edges, monoEdge c e then (1 : ℤ) else 0) *
          (if ∀ u v, H.Adj u v → c u ≠ c v then (1 : ℤ) else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro c _
      unfold ncBasisVec
      exact hite1 _ _ _ _ (hF_compat c)
    rw [hrew1]
    have hrew2 : ∀ c : Fin n → Fin q,
        (if ∀ i : Fin r_in, c (ρ_in i.val) = κ_in i then (1 : ℤ) else 0) *
        (if ∀ e ∈ F_edges, monoEdge c e then (1 : ℤ) else 0) *
        (if ∀ u v, H.Adj u v → c u ≠ c v then (1 : ℤ) else 0) =
        ∑ A ∈ H.edgeFinset.powerset,
          (-1 : ℤ) ^ A.card *
            (if (∀ e ∈ A ∪ F_edges, monoEdge c e) ∧ (∀ i : Fin r_in, c (ρ_in i.val) = κ_in i)
              then (1 : ℤ) else 0) := by
      intro c
      rw [proper_indicator_eq_sum_powerset H c, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro A _
      have hunion : (∀ e ∈ A ∪ F_edges, monoEdge c e) ↔
          (∀ e ∈ A, monoEdge c e) ∧ (∀ e ∈ F_edges, monoEdge c e) :=
        ⟨fun h => ⟨fun e he => h e (Finset.mem_union_left _ he),
                   fun e he => h e (Finset.mem_union_right _ he)⟩,
         fun ⟨h1, h2⟩ e he => (Finset.mem_union.mp he).elim (h1 e) (h2 e)⟩
      exact hite2 _ _ _ _ ((-1 : ℤ) ^ A.card) hunion
    rw [Finset.sum_congr rfl (fun c _ => hrew2 c), Finset.sum_comm]
    apply Finset.sum_congr rfl; intro A _
    rw [← Finset.mul_sum]
    have hcard :
        (∑ c : Fin n → Fin q,
          if (∀ e ∈ A ∪ F_edges, monoEdge c e) ∧ (∀ i : Fin r_in, c (ρ_in i.val) = κ_in i)
          then (1 : ℤ) else 0) =
        ((Finset.univ.filter (fun c : Fin n → Fin q =>
          (∀ e ∈ A ∪ F_edges, monoEdge c e) ∧ (∀ i : Fin r_in, c (ρ_in i.val) = κ_in i))).card : ℤ) := by
      rw [Finset.sum_boole]
    rw [hcard, count_mono_eq_pow_mul_indicator (A ∪ F_edges) (fun i : Fin r_in => ρ_in i.val) κ_in]
  have hterm_mem : ∀ A ∈ H.edgeFinset.powerset,
      (fun κ_in : Fin r_in → Fin q =>
        (-1 : ℤ) ^ A.card *
          ((q : ℤ) ^ (interiorCompCount (subGraphOfEdges (A ∪ F_edges)) (fun i : Fin r_in => ρ_in i.val)) *
            (if ∀ i : Fin r_in, κ_in i =
                κ_in (repOfSubgraph (subGraphOfEdges (A ∪ F_edges)) (fun i : Fin r_in => ρ_in i.val) i)
              then 1 else 0))) ∈
        Submodule.span ℤ (Set.range (ncBasisVec (r := r_in) (q := q))) := by
    intro A hA
    have hsub_AF : subGraphOfEdges (A ∪ F_edges) ≤ M'.graph := by
      have hAF_mem : A ∪ F_edges ∈ M'.graph.edgeFinset.powerset := by
        rw [Finset.mem_powerset]; intro e he
        rcases Finset.mem_union.mp he with heA | heF
        · exact M'.graph.mem_edgeFinset.mpr
            (SimpleGraph.edgeSet_mono (hH.trans hle) (H.mem_edgeFinset.mp ((Finset.mem_powerset.mp hA) heA)))
        · exact hF_sub e heF
      exact subGraphOfEdges_le hAF_mem
    let π_in : NCPartition r_in :=
      faceWalkNCPartition M' hWin' (subGraphOfEdges (A ∪ F_edges)) hsub_AF
    let coeff : ℤ := (-1 : ℤ) ^ A.card *
      (q : ℤ) ^ (interiorCompCount (subGraphOfEdges (A ∪ F_edges)) (fun i : Fin r_in => ρ_in i.val))
    have heq :
        (fun κ_in : Fin r_in → Fin q =>
          (-1 : ℤ) ^ A.card *
            ((q : ℤ) ^ (interiorCompCount (subGraphOfEdges (A ∪ F_edges)) (fun i : Fin r_in => ρ_in i.val)) *
              (if ∀ i : Fin r_in, κ_in i =
                  κ_in (repOfSubgraph (subGraphOfEdges (A ∪ F_edges)) (fun i : Fin r_in => ρ_in i.val) i)
                then 1 else 0))) =
        coeff • ncBasisVec (r := r_in) (q := q) π_in := by
      funext κ_in
      change _ = coeff * ncBasisVec π_in κ_in
      dsimp only [coeff, ncBasisVec, π_in, faceWalkNCPartition]
      ring
    rw [heq]
    exact Submodule.smul_mem _ coeff (Submodule.subset_span ⟨π_in, rfl⟩)
  have hfun :
      annulusPushforward H (fun j : Fin r_out => ρ_out j.val) (fun i : Fin r_in => ρ_in i.val)
        (ncBasisVec (r := r_out) (q := q) π) =
      ∑ A ∈ H.edgeFinset.powerset,
        (fun κ_in : Fin r_in → Fin q =>
          (-1 : ℤ) ^ A.card *
            ((q : ℤ) ^ (interiorCompCount (subGraphOfEdges (A ∪ F_edges)) (fun i : Fin r_in => ρ_in i.val)) *
              (if ∀ i : Fin r_in, κ_in i =
                  κ_in (repOfSubgraph (subGraphOfEdges (A ∪ F_edges)) (fun i : Fin r_in => ρ_in i.val) i)
                then 1 else 0))) := by
    funext κ_in
    rw [hexpand κ_in, Finset.sum_apply]
  rw [hfun]
  exact Submodule.sum_mem _ hterm_mem

/-- **THE PINCHED-RING (`FaceWalk`) PLANAR ANNULUS PUSHFORWARD THEOREM**:
Pushing any `g_out ∈ Col_ℤ(P_{r_out})` inward across any planar annulus `H ≤ M.graph` from a simple
outer `R_out : RingFace M r_out ρ_out` to an arbitrary pinched/folded inner `W_in : FaceWalk M r_in ρ_in`
produces a vector in `Col_ℤ(P_{r_in})`. -/
theorem faceWalk_annulusPushforward_mem_colP {n r_out r_in q : ℕ} (M : SphericalMap n)
    {ρ_out ρ_in : ℕ → Fin n}
    (R_out : RingFace M r_out ρ_out) (W_in : FaceWalk M r_in ρ_in)
    (hdiff : M.faceOf (ringDart R_out 0) ≠ M.faceOf (walkDart W_in 0))
    (H : SimpleGraph (Fin n)) (hH : H ≤ M.graph)
    {g_out : (Fin r_out → Fin q) → ℤ}
    (hg : g_out ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := r_out) (q := q)))) :
    annulusPushforward H (fun j : Fin r_out => ρ_out j.val) (fun i : Fin r_in => ρ_in i.val) g_out ∈
      Submodule.span ℤ (Set.range (ncBasisVec (r := r_in) (q := q))) := by
  classical
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨π, rfl⟩ := hx
    exact faceWalk_annulusPushforward_ncBasisVec_mem_colP M R_out W_in hdiff H hH π
  | zero =>
    have hz : annulusPushforward H (fun j : Fin r_out => ρ_out j.val)
        (fun i : Fin r_in => ρ_in i.val) (0 : (Fin r_out → Fin q) → ℤ) = 0 := by
      funext κ_in; unfold annulusPushforward; simp
    rw [hz]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    have hadd : annulusPushforward H (fun j : Fin r_out => ρ_out j.val)
        (fun i : Fin r_in => ρ_in i.val) (x + y) =
        annulusPushforward H (fun j : Fin r_out => ρ_out j.val) (fun i : Fin r_in => ρ_in i.val) x +
        annulusPushforward H (fun j : Fin r_out => ρ_out j.val) (fun i : Fin r_in => ρ_in i.val) y := by
      funext κ_in; unfold annulusPushforward
      change (∑ c ∈ _, (x _ + y _)) = _
      rw [Finset.sum_add_distrib]; rfl
    rw [hadd]; exact Submodule.add_mem _ ihx ihy
  | smul a x _ ih =>
    have hsmul : annulusPushforward H (fun j : Fin r_out => ρ_out j.val)
        (fun i : Fin r_in => ρ_in i.val) (a • x) =
        a • annulusPushforward H (fun j : Fin r_out => ρ_out j.val) (fun i : Fin r_in => ρ_in i.val) x := by
      funext κ_in; unfold annulusPushforward
      change (∑ c ∈ _, a * x _) = a * _
      rw [← Finset.mul_sum]
    rw [hsmul]; exact Submodule.smul_mem _ a ih

/--Pinched-ring (`FaceWalk`) generalization of `TileTreeSubpatchAnnulus` (`SlicePortTree` annulus):
`T : TileTree K_tiles` is an abstract tree of `K_tiles` `T_6` slices (with no injectivity assumption
on `tileOf : Fin K_tiles → Fin 20`), and the inner boundary `W_in : FaceWalk M_ann r_in ρ_in` may
have arbitrary vertex pinches and folds. -/
structure TileTreeFaceWalkAnnulus (K_tiles n r_in : ℕ) (T : TileTree K_tiles) where
  I : Finset (Fin K_tiles × Fin 6)
  hits_every_tile : ∀ t : Fin K_tiles, ∃ j : Fin 6, (t, j) ∈ I
  M_ann : SphericalMap n
  H : SimpleGraph (Fin n)
  H_le : H ≤ M_ann.graph
  ρ_out : ℕ → Fin n
  ρ_in : ℕ → Fin n
  R_out : RingFace M_ann (2 * (K_tiles + 2)) ρ_out
  W_in : FaceWalk M_ann r_in ρ_in
  rings_distinct : M_ann.faceOf (ringDart R_out 0) ≠ M_ann.faceOf (walkDart W_in 0)
  toAnn : TileTree.Vert K_tiles → Fin n
  toAnn_out : ∀ j : Fin (2 * (K_tiles + 2)), toAnn (.inl j) = ρ_out j.val
  pullback_ann_edges : ∀ (u v : TileTree.Vert K_tiles),
    (TileTree.graph T).Adj u v → (∀ p ∈ I, u ≠ .inr p) → (∀ p ∈ I, v ≠ .inr p) →
    H.Adj (toAnn u) (toAnn v)
  pushforward_witness : ∀ cT : TileTree.Vert K_tiles → Fin 4,
    (∀ u v : TileTree.Vert K_tiles, (TileTree.graph T).Adj u v →
      (∀ p ∈ I, u ≠ .inr p) → (∀ p ∈ I, v ≠ .inr p) → cT u ≠ cT v) →
    ∃ cH : Fin n → Fin 4,
      (∀ u v, H.Adj u v → cH u ≠ cH v) ∧
      (∀ j : Fin (2 * (K_tiles + 2)), cH (ρ_out j.val) = cT (.inl j))
  S0_patch : (Fin r_in → Fin 4) → Prop
  paste_sound : ∀ (κ_in : Fin r_in → Fin 4), S0_patch κ_in →
    ∀ (cH : Fin n → Fin 4),
      (∀ u v, H.Adj u v → cH u ≠ cH v) →
      (∀ i : Fin r_in, cH (ρ_in i.val) = κ_in i) →
      TileTree.S0 T (fun j : Fin (2 * (K_tiles + 2)) => cH (ρ_out j.val))
  ring_in_edges : ∀ t : ℕ, H.Adj (ρ_in t) (ρ_in (t + 1))

/-- **END-TO-END PINCHED-RING (`FaceWalk`) SUB-PATCH ZERO-KEMPE OBSTRUCTION THEOREM (`ℤ`, `ℚ`, `ℝ`)**:
Every pinched/folded sub-patch `(I, W_in)` inside any `TileTree K_tiles` hitting every slice of `T`
admits an exact non-negative planar-span ghost `g_K ∈ Col_ℤ(P_{r_in})` vanishing on `S0_patch` and
strictly positive on a bad proper `FaceWalk` colouring `κ₀`, blocking all Zero-Kempe Farkas
certificates over any strictly ordered commutative ring `R` (`ℤ`, `ℚ`, `ℝ`)! -/
theorem tileTree_faceWalk_subpatch_no_zero_kempe_farkas
    {K_tiles n r_in : ℕ} {T : TileTree K_tiles}
    (A : TileTreeFaceWalkAnnulus K_tiles n r_in T)
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    let g_K := annulusPushforward A.H (fun j : Fin (2 * (K_tiles + 2)) => A.ρ_out j.val)
      (fun i : Fin r_in => A.ρ_in i.val) (TileTree.gTree T)
    g_K ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := r_in) (q := 4))) ∧
    (∀ κ : Fin r_in → Fin 4, 0 ≤ g_K κ) ∧
    (∀ κ : Fin r_in → Fin 4, A.S0_patch κ → g_K κ = 0) ∧
    (∃ κ₀ : Fin r_in → Fin 4, ProperRingColoring r_in 4 κ₀ ∧ ¬ A.S0_patch κ₀ ∧ 0 < g_K κ₀) ∧
    ¬ ∃ w : (Fin r_in → Fin 4) → R,
      (∀ κ, ¬ ProperRingColoring r_in 4 κ → w κ = 0) ∧
      (∀ π : NCPartition r_in, π.Proper →
        ∑ κ : Fin r_in → Fin 4, w κ * (ncBasisVec π κ : R) = 0) ∧
      (∀ κ : Fin r_in → Fin 4, ProperRingColoring r_in 4 κ → ¬ A.S0_patch κ → 0 < w κ) := by
  classical
  dsimp only
  set g_K := annulusPushforward A.H (fun j : Fin (2 * (K_tiles + 2)) => A.ρ_out j.val)
    (fun i : Fin r_in => A.ρ_in i.val) (TileTree.gTree T)
  have hg_span : g_K ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := r_in) (q := 4))) :=
    faceWalk_annulusPushforward_mem_colP A.M_ann A.R_out A.W_in A.rings_distinct A.H A.H_le
      (TileTree.gTree_mem_planarSpan T)
  have hg_nn : ∀ κ : Fin r_in → Fin 4, 0 ≤ g_K κ := fun κ => by
    unfold g_K annulusPushforward
    exact Finset.sum_nonneg fun c _ => TileTree.gTree_nonneg T _
  have hg_zero : ∀ κ : Fin r_in → Fin 4, A.S0_patch κ → g_K κ = 0 := fun κ hS => by
    unfold g_K annulusPushforward
    apply Finset.sum_eq_zero; intro c hc
    obtain ⟨hc_prop, hc_in⟩ := (Finset.mem_filter.mp hc).2
    exact TileTree.gTree_zero_on_S0 T _ (A.paste_sound κ hS c hc_prop hc_in)
  have hg_pos : ∃ κ₀ : Fin r_in → Fin 4, ProperRingColoring r_in 4 κ₀ ∧ ¬ A.S0_patch κ₀ ∧ 0 < g_K κ₀ := by
    obtain ⟨cT, hcT_bd, _, _, hcT_prop⟩ := tileTree_annulus_colorable T A.I A.hits_every_tile
    obtain ⟨cH, hcH_prop, hcH_out⟩ := A.pushforward_witness cT hcT_prop
    let κ₀ : Fin r_in → Fin 4 := fun i => cH (A.ρ_in i.val)
    have hκ₀_prop : ProperRingColoring r_in 4 κ₀ := by
      intro i
      change cH (A.ρ_in i.val) ≠ cH (A.ρ_in ((i.val + 1) % r_in))
      have hper_in : ∀ t, A.ρ_in (t % r_in) = A.ρ_in t := fun t => by
        conv_rhs => rw [← Nat.mod_add_div t r_in]
        induction t / r_in with
        | zero => simp
        | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, A.W_in.per, ih]
      rw [hper_in]
      exact hcH_prop _ _ (A.ring_in_edges i.val)
    have hg_pos₀ : 0 < g_K κ₀ := by
      unfold g_K annulusPushforward
      have hcH_mem : cH ∈ Finset.univ.filter (fun c : Fin n → Fin 4 =>
          (∀ u v, A.H.Adj u v → c u ≠ c v) ∧ (∀ i : Fin r_in, c (A.ρ_in i.val) = κ₀ i)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcH_prop, fun _ => rfl⟩
      have hout_eq : (fun j : Fin (2 * (K_tiles + 2)) => cH (A.ρ_out j.val)) =
          TileTree.altBoundary (2 * (K_tiles + 2)) :=
        funext fun j => (hcH_out j).trans (hcT_bd j)
      refine Finset.sum_pos' (fun c _ => TileTree.gTree_nonneg T _) ⟨cH, hcH_mem, ?_⟩
      rw [hout_eq]
      exact TileTree.gTree_pos_alt T
    have hκ₀_not : ¬ A.S0_patch κ₀ := fun hS => by
      have := hg_zero κ₀ hS; omega
    exact ⟨κ₀, hκ₀_prop, hκ₀_not, hg_pos₀⟩
  exact ⟨hg_span, hg_nn, hg_zero, hg_pos,
    no_zero_kempe_farkas_cert_orderedRing (R := R) hg_span (fun κ _ => hg_nn κ) hg_zero hg_pos⟩

/-- Every `TileTreeSubpatchAnnulus` lifts immediately to `TileTreeFaceWalkAnnulus` via `RingFace.toFaceWalk`. -/
def TileTreeSubpatchAnnulus.toFaceWalkAnnulus {K_tiles n r_in : ℕ} {T : TileTree K_tiles}
    (A : TileTreeSubpatchAnnulus K_tiles n r_in T) :
    TileTreeFaceWalkAnnulus K_tiles n r_in T where
  I := A.I
  hits_every_tile := A.hits_every_tile
  M_ann := A.M_ann
  H := A.H
  H_le := A.H_le
  ρ_out := A.ρ_out
  ρ_in := A.ρ_in
  R_out := A.R_out
  W_in := A.R_in.toFaceWalk
  rings_distinct := A.rings_distinct
  toAnn := A.toAnn
  toAnn_out := A.toAnn_out
  pullback_ann_edges := A.pullback_ann_edges
  pushforward_witness := A.pushforward_witness
  S0_patch := A.S0_patch
  paste_sound := A.paste_sound
  ring_in_edges := A.ring_in_edges

end FourColor.ZeroKempe.G132FaceWalkImpossibility
