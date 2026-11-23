import UnconditionalFourColor
import K3RewriteSystem
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.SphericalDegree
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.SphericalDelete
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.SphericalFiveColor
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.Examples
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.Icosahedron

/-!
# BookShowcase: Companion Five-Colour Proof, Four-Colour Showcase & Non-Vacuity Witnesses

This standalone companion module sits outside the 215-module, 95,085-LOC active proof cone of
`UnconditionalFourColor.lean` (keeping the reported 4CT proof cone line count untouched) while giving
readers and referees the complete *"Proofs from THE BOOK"* (`Chapter35`) confidence bridge in a
single file using the exact same `SphericalMap`, `PlaneMap`, Euler, Jordan, and Kempe tools:

1. **Direct, Self-Contained Proof of the Five-Colour Theorem (`sphericalMap_five_color_direct`)**:
   Resolves the planar "missing front" noted in `ProofsInTheBook.Chapter35` directly from our
   Layer 1–2 primitives — without appealing to the 4-Colour Theorem:
   - $\mathbb{F}_2$ Euler degree bound: `SphericalMap.exists_pos_degree_le_five`
   - Edge deletion & vertex isolation: `SphericalMap.isolate_closed`
   - Discrete Jordan walk intersection: `SphericalMap.alternating_walks_intersect`
   - Degree-5 Heawood–Kempe swap: `heawood_hopposite`, `five_color_degree_five`, `five_color_extension`
2. **Unconditional Four-Colour Theorem on the Identical Types (`sphericalMap_four_color`)**:
   Side-by-side export of `Colorable 4` and `Colorable 5` on the exact same `SphericalMap`,
   `PlaneMap`, and `[Fintype V]` graph types, plus the `K3RewriteSystem` structural reduction.
3. **Positive Non-Vacuity Witnesses (Concrete Planar & Spherical Maps)**:
   - `pathMap_four_colorable`: every path `pathMap n` (`n + 1` vertices)
   - `cycleMap_four_colorable`: every cycle `cycleMap n` (`n + 3` vertices)
   - `tetrahedron_four_colorable`: the complete graph $K_4$ (`tetrahedron.graph = ⊤` on `Fin 4`)
   - `icosahedron_four_colorable`: the 12-vertex, 30-edge, 20-face, 5-regular triangular Icosahedron
4. **Negative Non-Vacuity Witnesses ($K_5$ and $K_6$ Kuratowski Planarity Exclusion)**:
   - `completeGraph_fin_six_not_spherical_of_five_color`: $K_6$ admits no `SphericalMap` (proved
     purely from the direct 5-Colour Theorem, independent of 4CT)
   - `completeGraph_fin_five_not_spherical` / `completeGraph_fin_five_not_planeMap`: $K_5$ admits no
     `SphericalMap` (`RotationSystem` with `Fills`) and no constructive `PlaneMap` embedding
-/

namespace FourColor.BookShowcase

open SimpleGraph

universe u

/-! ## 1. Standard Mathlib `SimpleGraph.Colorable` Equivalences & Monotonicity -/

/-- `G.Colorable 4` is equivalent to the existence of a proper vertex coloring `V → Fin 4`. -/
theorem colorable_four_iff_exists_proper_coloring {V : Type u} (G : SimpleGraph V) :
    G.Colorable 4 ↔
      ∃ color : V → Fin 4, ∀ u v : V, G.Adj u v → color u ≠ color v := by
  constructor
  · rintro ⟨C⟩
    exact ⟨C, fun _ _ huv => C.valid huv⟩
  · rintro ⟨color, hproper⟩
    exact ⟨SimpleGraph.Coloring.mk color (fun huv => hproper _ _ huv)⟩

/-- `G.Colorable 5` is equivalent to the existence of a proper vertex coloring `V → Fin 5`. -/
theorem colorable_five_iff_exists_proper_coloring {V : Type u} (G : SimpleGraph V) :
    G.Colorable 5 ↔
      ∃ color : V → Fin 5, ∀ u v : V, G.Adj u v → color u ≠ color v := by
  constructor
  · rintro ⟨C⟩
    exact ⟨C, fun _ _ huv => C.valid huv⟩
  · rintro ⟨color, hproper⟩
    exact ⟨SimpleGraph.Coloring.mk color (fun huv => hproper _ _ huv)⟩

/-- Four-colorability restricts to any subgraph on the same vertex type. -/
theorem colorable_four_of_le {V : Type u} {G H : SimpleGraph V}
    (hGH : G ≤ H) (hH : H.Colorable 4) :
    G.Colorable 4 :=
  SimpleGraph.Colorable.mono_left hGH hH

/-- Five-colorability restricts to any subgraph on the same vertex type. -/
theorem colorable_five_of_le {V : Type u} {G H : SimpleGraph V}
    (hGH : G ≤ H) (hH : H.Colorable 5) :
    G.Colorable 5 :=
  SimpleGraph.Colorable.mono_left hGH hH

/-! ## 2. Direct, Standalone Proof of the Five-Colour Theorem (`ProofsInTheBook.Chapter35`)

Every ingredient below uses the exact same `SphericalMap`, `RotationSystem`, and `Kempe` primitives
that underlie the Four-Colour Theorem, providing a ~250-line human-checkable proof of the
unconditional Five-Colour Theorem without invoking 4CT. -/

section DirectFiveColorProof

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma five_named_neighbours
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x v0 v1 v2 v3 v4 : V)
    (hdeg : G.degree x = 5)
    (hadj0 : G.Adj x v0) (hadj1 : G.Adj x v1)
    (hadj2 : G.Adj x v2) (hadj3 : G.Adj x v3) (hadj4 : G.Adj x v4)
    (hc01 : v0 ≠ v1) (hc02 : v0 ≠ v2) (hc03 : v0 ≠ v3) (hc04 : v0 ≠ v4)
    (hc12 : v1 ≠ v2) (hc13 : v1 ≠ v3) (hc14 : v1 ≠ v4)
    (hc23 : v2 ≠ v3) (hc24 : v2 ≠ v4) (hc34 : v3 ≠ v4) :
    G.neighborFinset x = {v0, v1, v2, v3, v4} := by
  let s : Finset V := {v0, v1, v2, v3, v4}
  have hs : s.card = 5 := by
    simp [s, hc01, hc02, hc03, hc04, hc12, hc13, hc14, hc23, hc24, hc34]
  have hsub : s ⊆ G.neighborFinset x := by
    intro v hv
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · simpa [mem_neighborFinset] using hadj0
    · simpa [mem_neighborFinset] using hadj1
    · simpa [mem_neighborFinset] using hadj2
    · simpa [mem_neighborFinset] using hadj3
    · simpa [mem_neighborFinset] using hadj4
  have hcard : (G.neighborFinset x).card ≤ s.card := by
    rw [card_neighborFinset_eq_degree, hdeg, hs]
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

/-- If the `(c v0, c v2)`-Kempe chain in `G - x` does not reach `v2` from `v0`, swapping the
Kempe component of `v0` frees color `c v0` on `N(x)` and extends to a proper 5-coloring of `G`. -/
theorem five_color_degree_five_swap
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x v0 v1 v2 v3 v4 : V) (c : V → Fin 5)
    (hproper : Kempe.IsProperColouring (G.induce {v | v ≠ x})
      (fun y : {v : V // v ≠ x} => c y.val))
    (hdeg : G.degree x = 5)
    (hadj0 : G.Adj x v0) (hadj1 : G.Adj x v1)
    (hadj2 : G.Adj x v2) (hadj3 : G.Adj x v3) (hadj4 : G.Adj x v4)
    (hv0x : v0 ≠ x) (_hv1x : v1 ≠ x) (hv2x : v2 ≠ x)
    (_hv3x : v3 ≠ x) (_hv4x : v4 ≠ x)
    (hc01 : c v0 ≠ c v1) (hc02 : c v0 ≠ c v2)
    (hc03 : c v0 ≠ c v3) (hc04 : c v0 ≠ c v4)
    (hc12 : c v1 ≠ c v2) (hc13 : c v1 ≠ c v3)
    (hc14 : c v1 ≠ c v4) (hc23 : c v2 ≠ c v3)
    (hc24 : c v2 ≠ c v4) (hc34 : c v3 ≠ c v4)
    (hsep : ¬ (Kempe.bichromaticSubgraph (G.induce {v | v ≠ x})
      (fun y : {v : V // v ≠ x} => c y.val) (c v0) (c v2)).Reachable
        ⟨v0, hv0x⟩ ⟨v2, hv2x⟩) :
    ∃ full : V → Fin 5, Kempe.IsProperColouring G full := by
  let H := G.induce {v | v ≠ x}
  let cH : {v : V // v ≠ x} → Fin 5 := fun y => c y.val
  let u0 : {v : V // v ≠ x} := ⟨v0, hv0x⟩
  let u2 : {v : V // v ≠ x} := ⟨v2, hv2x⟩
  let swapped := Kempe.kempeSwap cH (Kempe.kempeChain H cH (c v0) (c v2) u0) (c v0) (c v2)
  have hv01 : v0 ≠ v1 := fun h => hc01 (congrArg c h)
  have hv02 : v0 ≠ v2 := fun h => hc02 (congrArg c h)
  have hv03 : v0 ≠ v3 := fun h => hc03 (congrArg c h)
  have hv04 : v0 ≠ v4 := fun h => hc04 (congrArg c h)
  have hv12 : v1 ≠ v2 := fun h => hc12 (congrArg c h)
  have hv13 : v1 ≠ v3 := fun h => hc13 (congrArg c h)
  have hv14 : v1 ≠ v4 := fun h => hc14 (congrArg c h)
  have hv23 : v2 ≠ v3 := fun h => hc23 (congrArg c h)
  have hv24 : v2 ≠ v4 := fun h => hc24 (congrArg c h)
  have hv34 : v3 ≠ v4 := fun h => hc34 (congrArg c h)
  have hneighbors : G.neighborFinset x = {v0, v1, v2, v3, v4} :=
    five_named_neighbours G x v0 v1 v2 v3 v4 hdeg
      hadj0 hadj1 hadj2 hadj3 hadj4
      hv01 hv02 hv03 hv04 hv12 hv13 hv14 hv23 hv24 hv34
  have hproper' : Kempe.IsProperColouring H swapped :=
    Kempe.kempeSwap_chain_proper H cH (c v0) (c v2) hc02 u0 rfl hproper
  have hflip : swapped u0 = c v2 :=
    Kempe.kempeSwap_flips_a cH (Kempe.kempeChain H cH (c v0) (c v2) u0)
      (c v0) (c v2) u0 (Kempe.mem_kempeChain_self H cH (c v0) (c v2) u0) rfl
  have hmissing : ∀ w : {v : V // v ≠ x}, G.Adj x w.val → swapped w ≠ c v0 := by
    intro w hw
    have hwmem : w.val ∈ ({v0, v1, v2, v3, v4} : Finset V) := by
      rw [← hneighbors, mem_neighborFinset]; exact hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
    rcases hwmem with hw0 | hw1 | hw2 | hw3 | hw4
    · have hwu : w = u0 := Subtype.ext hw0
      rw [hwu, hflip]; exact hc02.symm
    · have hstay := Kempe.kempeSwap_preserves_other cH
        (Kempe.kempeChain H cH (c v0) (c v2) u0) (c v0) (c v2) w
        (by simpa [cH, hw1] using hc01.symm) (by simpa [cH, hw1] using hc12)
      have hstay' : swapped w = cH w := by simpa [swapped] using hstay
      rw [hstay']; simpa [cH, hw1] using hc01.symm
    · have hout : u2 ∉ Kempe.kempeChain H cH (c v0) (c v2) u0 := hsep
      have hstay := Kempe.kempeSwap_outside cH
        (Kempe.kempeChain H cH (c v0) (c v2) u0) (c v0) (c v2) u2 hout
      have hwu : w = u2 := Subtype.ext hw2
      have hstay' : swapped u2 = cH u2 := by simpa [swapped] using hstay
      rw [hwu, hstay']; exact hc02.symm
    · have hstay := Kempe.kempeSwap_preserves_other cH
        (Kempe.kempeChain H cH (c v0) (c v2) u0) (c v0) (c v2) w
        (by simpa [cH, hw3] using hc03.symm) (by simpa [cH, hw3] using hc23.symm)
      have hstay' : swapped w = cH w := by simpa [swapped] using hstay
      rw [hstay']; simpa [cH, hw3] using hc03.symm
    · have hstay := Kempe.kempeSwap_preserves_other cH
        (Kempe.kempeChain H cH (c v0) (c v2) u0) (c v0) (c v2) w
        (by simpa [cH, hw4] using hc04.symm) (by simpa [cH, hw4] using hc24.symm)
      have hstay' : swapped w = cH w := by simpa [swapped] using hstay
      rw [hstay']; simpa [cH, hw4] using hc04.symm
  let lifted : V → Fin 5 := fun y => if hy : y = x then 0 else swapped ⟨y, hy⟩
  have hlifted_missing : ∀ y ∈ G.neighborFinset x, lifted y ≠ c v0 := by
    intro y hy
    have hadj : G.Adj x y := by simpa [mem_neighborFinset] using hy
    have hyx : y ≠ x := fun h => G.ne_of_adj hadj h.symm
    simpa [lifted, hyx] using hmissing ⟨y, hyx⟩ hadj
  have himage : ((G.neighborFinset x).image lifted).card ≤ 4 := by
    have hsub : (G.neighborFinset x).image lifted ⊆
        (Finset.univ : Finset (Fin 5)).erase (c v0) := by
      intro col hcol
      rcases Finset.mem_image.mp hcol with ⟨y, hy, rfl⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact hlifted_missing y hy
    calc ((G.neighborFinset x).image lifted).card
        ≤ ((Finset.univ : Finset (Fin 5)).erase (c v0)).card := Finset.card_le_card hsub
      _ = 4 := by simp
  have hbound : G.degree x ≤ 4 ∨
      ((G.neighborFinset x).image fun y =>
        if h : y = x then (0 : Fin 5) else swapped ⟨y, h⟩).card ≤ 4 := by
    right; simpa [lifted] using himage
  obtain ⟨full, hfull, _⟩ :=
    Kempe.five_color_degree_at_most_four_subtype G x swapped hproper' hbound
  exact ⟨full, hfull⟩

/-- Under the topological opposite-pair implication, the degree-five case extends to a proper
five-coloring by one Kempe swap on either `(c v0, c v2)` or `(c v1, c v3)`. -/
theorem five_color_degree_five
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x v0 v1 v2 v3 v4 : V) (c : V → Fin 5)
    (hproper : Kempe.IsProperColouring (G.induce {v | v ≠ x})
      (fun y : {v : V // v ≠ x} => c y.val))
    (hdeg : G.degree x = 5)
    (hadj0 : G.Adj x v0) (hadj1 : G.Adj x v1)
    (hadj2 : G.Adj x v2) (hadj3 : G.Adj x v3) (hadj4 : G.Adj x v4)
    (hv0x : v0 ≠ x) (hv1x : v1 ≠ x) (hv2x : v2 ≠ x)
    (hv3x : v3 ≠ x) (hv4x : v4 ≠ x)
    (hc01 : c v0 ≠ c v1) (hc02 : c v0 ≠ c v2)
    (hc03 : c v0 ≠ c v3) (hc04 : c v0 ≠ c v4)
    (hc12 : c v1 ≠ c v2) (hc13 : c v1 ≠ c v3)
    (hc14 : c v1 ≠ c v4) (hc23 : c v2 ≠ c v3)
    (hc24 : c v2 ≠ c v4) (hc34 : c v3 ≠ c v4)
    (hopposite :
      (Kempe.bichromaticSubgraph (G.induce {v | v ≠ x})
        (fun y : {v : V // v ≠ x} => c y.val) (c v0) (c v2)).Reachable
          ⟨v0, hv0x⟩ ⟨v2, hv2x⟩ →
      ¬ (Kempe.bichromaticSubgraph (G.induce {v | v ≠ x})
        (fun y : {v : V // v ≠ x} => c y.val) (c v1) (c v3)).Reachable
          ⟨v1, hv1x⟩ ⟨v3, hv3x⟩) :
    ∃ full : V → Fin 5, Kempe.IsProperColouring G full := by
  by_cases h02 : (Kempe.bichromaticSubgraph (G.induce {v | v ≠ x})
      (fun y : {v : V // v ≠ x} => c y.val) (c v0) (c v2)).Reachable
        ⟨v0, hv0x⟩ ⟨v2, hv2x⟩
  · exact five_color_degree_five_swap G x v1 v0 v3 v2 v4 c
      hproper hdeg hadj1 hadj0 hadj3 hadj2 hadj4
      hv1x hv0x hv3x hv2x hv4x
      hc01.symm hc13 hc12 hc14 hc03 hc02 hc04 hc23.symm hc34 hc24 (hopposite h02)
  · exact five_color_degree_five_swap G x v0 v1 v2 v3 v4 c
      hproper hdeg hadj0 hadj1 hadj2 hadj3 hadj4
      hv0x hv1x hv2x hv3x hv4x
      hc01 hc02 hc03 hc04 hc12 hc13 hc14 hc23 hc24 hc34 h02

variable {n : ℕ} {M : SphericalMap n}

/-- Degree five supplies a cyclic enumeration of all five neighbors around `x` from the rotation
system, without assuming that the map is a triangulation. -/
theorem degree_five_neighbour_rotation (x : Fin n) (hdeg : M.graph.degree x = 5) :
    ∃ e : Fin 5 ≃ M.graph.neighborSet x, ∀ i : Fin 5,
      M.rotation.next (M.graph.dartOfNeighborSet x (e i)) =
        M.graph.dartOfNeighborSet x (e (i + 1)) := by
  classical
  have hn : Nonempty (M.graph.neighborSet x) := by
    apply Fintype.card_pos_iff.1
    rw [card_neighborSet_eq_degree, hdeg]
    decide
  obtain ⟨w⟩ := hn
  let σ := M.rotation.neighborRotation x
  let P := Function.minimalPeriod (⇑σ) w
  have hP : P = 5 := (M.rotation.neighbor_period_eq_degree x w).trans hdeg
  let e : Fin 5 ≃ M.graph.neighborSet x :=
    (finCongr hP.symm).trans (M.rotation.neighborOrbitEquiv x w)
  have he (i : Fin 5) : e i = (⇑σ)^[i.val] w := rfl
  have hnext (i : Fin 5) : σ (e i) = e (i + 1) := by
    rw [he, he]
    have hm : (i.val + 1) % 5 = (i.val + 1) % P := by rw [hP]
    simp only [Fin.val_add, Fin.val_one]
    rw [hm]
    exact (Function.iterate_mod_minimalPeriod_eq.trans
      (Function.iterate_succ_apply' _ _ _)).symm
  refine ⟨e, fun i => ?_⟩
  rw [← M.rotation.neighbor_rotation_dart, hnext]

/-- Heawood–Jordan separation for two alternating pairs of differently colored neighbors around `x`,
proved directly from `SphericalMap.alternating_walks_intersect`. -/
theorem heawood_hopposite {α : Type*} (c : Fin n → α) (x : Fin n)
    (v : Fin 5 → Fin n) (hadj : ∀ i, M.Adj x (v i))
    (hrot : ∀ i : Fin 5,
      M.rotation.next ⟨(x, v i), hadj i⟩ = ⟨(x, v (i + 1)), hadj (i + 1)⟩)
    (hcolors : Function.Injective (fun i => c (v i))) :
    let B := fun i j : Fin 5 =>
      M.graph.induce {z | z ≠ x ∧ (c z = c (v i) ∨ c z = c (v j))}
    (B 0 2).Reachable ⟨v 0, (hadj 0).ne.symm, Or.inl rfl⟩
      ⟨v 2, (hadj 2).ne.symm, Or.inr rfl⟩ →
    ¬ (B 1 3).Reachable ⟨v 1, (hadj 1).ne.symm, Or.inl rfl⟩
      ⟨v 3, (hadj 3).ne.symm, Or.inr rfl⟩ := by
  dsimp only
  rintro ⟨p⟩ ⟨q⟩
  let p' := p.map (Embedding.induce _).toHom
  let q' := q.map (Embedding.induce _).toHom
  have hp' : ∀ z ∈ p'.support, z ≠ x ∧ (c z = c (v 0) ∨ c z = c (v 2)) := by
    intro z hz
    simp only [p', Walk.support_map, List.mem_map] at hz
    obtain ⟨a, _, ha⟩ := hz
    change a.val = z at ha
    exact ha ▸ a.property
  have hq' : ∀ z ∈ q'.support, z ≠ x ∧ (c z = c (v 1) ∨ c z = c (v 3)) := by
    intro z hz
    simp only [q', Walk.support_map, List.mem_map] at hz
    obtain ⟨a, _, ha⟩ := hz
    change a.val = z at ha
    exact ha ▸ a.property
  have hv02 : v 0 ≠ v 2 := by
    intro hh
    have := hcolors (congrArg c hh)
    norm_num at this
  obtain ⟨z, hpz, hqz⟩ := SphericalMap.alternating_walks_intersect
    (hadj 0) (hadj 1) (hadj 2) (hadj 3) hv02
    (by simpa using hrot 1) (by simpa using hrot 2)
    p' (fun hh => (hp' x hh).1 rfl) q' (fun hh => (hq' x hh).1 rfl)
  rcases (hp' z hpz).2 with h0 | h2 <;>
    rcases (hq' z hqz).2 with h1 | h3
  · have := hcolors (h0.symm.trans h1); norm_num at this
  · have := hcolors (h0.symm.trans h3); norm_num at this
  · have := hcolors (h2.symm.trans h1); norm_num at this
  · have := hcolors (h2.symm.trans h3); norm_num at this

private theorem kempe_reachable_away (x : Fin n) (c : Fin n → Fin 5) (a b : Fin 5)
    {u v : {z : Fin n // z ≠ x}}
    (hu : c u.val = a ∨ c u.val = b) (hv : c v.val = a ∨ c v.val = b)
    (h : (Kempe.bichromaticSubgraph (M.graph.induce {z | z ≠ x})
      (fun z => c z.val) a b).Reachable u v) :
    (M.graph.induce {z | z ≠ x ∧ (c z = a ∨ c z = b)}).Reachable
      ⟨u.val, u.property, hu⟩ ⟨v.val, v.property, hv⟩ := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | @cons u v w h p ih =>
    obtain ⟨q⟩ := ih h.2.2 hv
    refine ⟨.cons (v := ⟨v.val, v.property, h.2.2⟩) ?_ q⟩
    exact h.1

/-- The degree-five case on a `SphericalMap`: distinct neighbor colors are reduced by one Kempe
swap using `heawood_hopposite`. -/
theorem five_color_degree_five_distinct (x : Fin n) (c : Fin n → Fin 5)
    (hproper : Kempe.IsProperColouring (M.graph.induce {z | z ≠ x})
      (fun z => c z.val))
    (hdeg : M.graph.degree x = 5)
    (hinj : Set.InjOn c (M.graph.neighborSet x)) : M.graph.Colorable 5 := by
  classical
  obtain ⟨e, he⟩ := degree_five_neighbour_rotation (M := M) x hdeg
  let v : Fin 5 → Fin n := fun i => (e i).val
  have hadj (i : Fin 5) : M.Adj x (v i) := (e i).property
  have hrot (i : Fin 5) : M.rotation.next ⟨(x, v i), hadj i⟩ =
      ⟨(x, v (i + 1)), hadj (i + 1)⟩ := he i
  have hcolors : Function.Injective (fun i => c (v i)) := by
    intro i j hij
    exact e.injective (Subtype.ext (hinj (e i).property (e j).property hij))
  have hne (i j : Fin 5) (hij : i ≠ j) : c (v i) ≠ c (v j) := hcolors.ne hij
  have hopposite :
      (Kempe.bichromaticSubgraph (M.graph.induce {z | z ≠ x})
        (fun z => c z.val) (c (v 0)) (c (v 2))).Reachable
          ⟨v 0, (hadj 0).ne.symm⟩ ⟨v 2, (hadj 2).ne.symm⟩ →
      ¬ (Kempe.bichromaticSubgraph (M.graph.induce {z | z ≠ x})
        (fun z => c z.val) (c (v 1)) (c (v 3))).Reachable
          ⟨v 1, (hadj 1).ne.symm⟩ ⟨v 3, (hadj 3).ne.symm⟩ := by
    intro h02 h13
    exact heawood_hopposite (M := M) c x v hadj hrot hcolors
      (kempe_reachable_away (M := M) x c (c (v 0)) (c (v 2)) (Or.inl rfl) (Or.inr rfl) h02)
      (kempe_reachable_away (M := M) x c (c (v 1)) (c (v 3)) (Or.inl rfl) (Or.inr rfl) h13)
  obtain ⟨full, hfull⟩ := five_color_degree_five M.graph x
    (v 0) (v 1) (v 2) (v 3) (v 4) c hproper hdeg
    (hadj 0) (hadj 1) (hadj 2) (hadj 3) (hadj 4)
    (hadj 0).ne.symm (hadj 1).ne.symm (hadj 2).ne.symm
    (hadj 3).ne.symm (hadj 4).ne.symm
    (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide))
    (hne 0 4 (by decide)) (hne 1 2 (by decide)) (hne 1 3 (by decide))
    (hne 1 4 (by decide)) (hne 2 3 (by decide)) (hne 2 4 (by decide))
    (hne 3 4 (by decide)) hopposite
  exact ⟨Coloring.mk full (fun h => hfull _ _ h)⟩

/-- A 5-coloring of `M.graph - x` extends to `M.graph` whenever `deg(x) ≤ 5`. -/
theorem five_color_extension (x : Fin n) (hdeg : M.graph.degree x ≤ 5)
    (hcolour : (M.graph.induce {z | z ≠ x}).Colorable 5) :
    M.graph.Colorable 5 := by
  classical
  obtain ⟨colour⟩ := hcolour
  let c : Fin n → Fin 5 := fun z => if hz : z = x then 0 else colour ⟨z, hz⟩
  have hproper : Kempe.IsProperColouring (M.graph.induce {z | z ≠ x})
      (fun z => c z.val) := by
    intro u v huv
    have hu : u.val ≠ x := u.property
    have hv : v.val ≠ x := v.property
    simpa [c, hu, hv] using colour.valid huv
  by_cases hsmall : ((M.graph.neighborFinset x).image c).card ≤ 4
  · obtain ⟨full, hfull, _⟩ := Kempe.five_color_degree_at_most_four
      M.graph x c hproper (Or.inr hsmall)
    exact ⟨Coloring.mk full (fun h => hfull _ _ h)⟩
  · have himage : ((M.graph.neighborFinset x).image c).card ≤ M.graph.degree x :=
      Finset.card_image_le
    have hfive : M.graph.degree x = 5 := by omega
    have hcard : ((M.graph.neighborFinset x).image c).card =
        (M.graph.neighborFinset x).card := by
      rw [card_neighborFinset_eq_degree]; omega
    have hinj := Finset.injOn_of_card_image_eq hcard
    apply five_color_degree_five_distinct (M := M) x c hproper hfive
    simpa only [coe_neighborFinset] using hinj

/-- **Direct Unconditional Five-Colour Theorem for `SphericalMap`s**
(proved by strong induction on edge count using `exists_pos_degree_le_five`, `isolate_closed`,
and `five_color_extension`, without invoking the Four-Colour Theorem). -/
theorem sphericalMap_five_color_direct (M : SphericalMap n) : M.graph.Colorable 5 := by
  classical
  generalize hk : Fintype.card M.graph.edgeSet = k
  induction k using Nat.strong_induction_on generalizing M with
  | h k ih =>
    by_cases hd : Nonempty M.Dart
    · obtain ⟨d⟩ := hd
      obtain ⟨x, hxpos, hxdeg⟩ := M.exists_pos_degree_le_five d
      obtain ⟨N, hN, hlt⟩ := M.isolate_closed x hxpos
      have hcN : N.graph.Colorable 5 := ih _ (by omega) N rfl
      have hcH : (M.isolateGraph x).Colorable 5 := hN ▸ hcN
      obtain ⟨c⟩ := hcH
      apply five_color_extension (M := M) x hxdeg
      exact ⟨Coloring.mk (fun z => c z.val) (fun {u v} huv =>
        c.valid ⟨huv, u.property, v.property⟩)⟩
    · exact ⟨Coloring.mk (fun _ => (0 : Fin 5)) (fun {u v} huv =>
        (hd ⟨⟨(u, v), huv⟩⟩).elim)⟩

/-- **Direct Unconditional Five-Colour Theorem for Constructive `PlaneMap`s**. -/
theorem planeMap_five_color_direct (M : PlaneMap n) : M.graph.Colorable 5 :=
  sphericalMap_five_color_direct (SphericalMap.ofPlaneMap M)

end DirectFiveColorProof

/-! ## 3. Unconditional Four-Colour Theorem & `K3RewriteSystem` Reduction-Tree Factorization

In `ProofsInTheBook.Chapter35`, the 5-colour proof was factored through an inductive deletion
certificate `FiveColorReducible G` (`FiveColorReducible G → G.Colorable 5`), leaving the existence
of the certificate for planar graphs unproved.

`K3RewriteSystem.lean` provides the exact 4-colour analog (`ReducesToTrivialK3 M`, a terminating
3-rule $K_3$-patch rewrite tree: `degLeFourWheel`, `shortSepCycle`, and `tightK3Patch` on one of
the 633 configurations), and proves **both** halves unconditionally: -/

/-- **Step 1 (Unavoidability / Termination of the $K_3$ Rewrite System)**:
Every `SphericalMap` has a finite `ReducesToTrivialK3` reduction tree forced by the 35-schema
Kirchhoff discharging bound (`UnconditionalDischarging633.embWitnessUnavoidable633`). -/
theorem sphericalMap_reducesToTrivialK3 {n : ℕ} (M : SphericalMap n) :
    K3RewriteSystem.ReducesToTrivialK3 M :=
  K3RewriteSystem.every_sphericalMap_reducesToTrivialK3
    UnconditionalDischarging633.embWitnessUnavoidable633 M

/-- **Step 2 (Coloring Lift Along the $K_3$ Rewrite Tree)**:
Any `SphericalMap` equipped with a `ReducesToTrivialK3` reduction certificate is 4-colorable
(the 4-colour analog of `ProofsInTheBook.Chapter35.chapter35`). -/
theorem four_color_of_k3_reduction_tree {n : ℕ} {M : SphericalMap n}
    (hcert : K3RewriteSystem.ReducesToTrivialK3 M) :
    M.graph.Colorable 4 :=
  K3RewriteSystem.four_color_of_reducesToTrivialK3 hcert

/-- **Unconditional Four-Colour Theorem via the $K_3$ Rewrite Tree** (Step 1 + Step 2). -/
theorem sphericalMap_four_color_via_rewrite {n : ℕ} (M : SphericalMap n) :
    M.graph.Colorable 4 :=
  four_color_of_k3_reduction_tree (sphericalMap_reducesToTrivialK3 M)

/-- **Unconditional Four-Colour Theorem for Algebraic `SphericalMap`s**. -/
theorem sphericalMap_four_color {n : ℕ} (M : SphericalMap n) :
    M.graph.Colorable 4 :=
  _root_.sphericalMap_four_color M

/-- **Unconditional Four-Colour Theorem for Constructive `PlaneMap`s**. -/
theorem planeMap_four_color {n : ℕ} (M : PlaneMap n) :
    M.graph.Colorable 4 :=
  _root_.planeMap_four_color M

/-- **Universe-Polymorphic `[Fintype V]` Five-Colour Theorem**. -/
theorem spherical_five_color_fintype {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (R : RotationSystem G)
    (hFills : R.Fills) :
    G.Colorable 5 :=
  let e := Fintype.equivFin V
  let M := SphericalMap.ofEquiv G e R hFills
  let iso := SphericalMap.equivGraphIso G e
  by
    obtain ⟨c⟩ := sphericalMap_five_color_direct M
    exact ⟨c.comp iso.toHom⟩

/-! ## 4. Positive Non-Vacuity Witnesses (Concrete Planar & Spherical Maps) -/

/-- Every path `PlaneMap.pathMap n` on `n + 1` vertices is 4-colorable (and 5-colorable). -/
theorem pathMap_four_colorable (n : ℕ) :
    (PlaneMap.pathMap n).graph.Colorable 4 :=
  planeMap_four_color (PlaneMap.pathMap n)

/-- Every cycle `PlaneMap.cycleMap n` on `n + 3` vertices is 4-colorable (and 5-colorable). -/
theorem cycleMap_four_colorable (n : ℕ) :
    (PlaneMap.cycleMap n).graph.Colorable 4 :=
  planeMap_four_color (PlaneMap.cycleMap n)

/-- The tetrahedron ($K_4$) is an explicit `PlaneMap` whose underlying graph is
`(⊤ : SimpleGraph (Fin 4))`, and is 4-colorable. -/
theorem tetrahedron_four_colorable :
    PlaneMap.tetrahedron.graph.Colorable 4 ∧
      PlaneMap.tetrahedron.graph = (⊤ : SimpleGraph (Fin 4)) :=
  ⟨planeMap_four_color PlaneMap.tetrahedron,
   PlaneMap.tetrahedron_graph⟩

/-- The 12-vertex, 30-edge, 20-face, 5-regular triangular **Icosahedron** is an explicit
`SphericalMap` and is properly 4-colorable (and 5-colorable by `sphericalMap_five_color_direct`). -/
theorem icosahedron_four_and_five_colorable :
    Icosahedron.sphericalMap.graph.Colorable 4 ∧
      Icosahedron.sphericalMap.graph.Colorable 5 ∧
      Icosahedron.sphericalMap.graph.edgeFinset.card = 30 ∧
      (∀ v : Fin 12, Icosahedron.sphericalMap.graph.degree v = 5) :=
  ⟨sphericalMap_four_color Icosahedron.sphericalMap,
   sphericalMap_five_color_direct Icosahedron.sphericalMap,
   Icosahedron.sphericalMap_edges,
   Icosahedron.sphericalMap_degree⟩

/-! ## 5. Negative Non-Vacuity Witnesses ($K_5$ and $K_6$ Kuratowski Planarity Exclusion) -/

/-- The complete graph $K_6$ on `Fin 6` is not 5-colorable (matching `ProofsInTheBook.Chapter35`). -/
theorem completeGraph_fin_six_not_colorable_five :
    ¬ (⊤ : SimpleGraph (Fin 6)).Colorable 5 := by
  intro ⟨C⟩
  have hinj : Function.Injective C := by
    intro u v huv
    by_contra hne
    exact C.valid hne huv
  have hle : Fintype.card (Fin 6) ≤ Fintype.card (Fin 5) :=
    Fintype.card_le_of_injective C hinj
  revert hle
  decide

/-- **$K_6$ Exclusion via the Direct Five-Colour Theorem** (independent of 4CT):
The complete graph $K_6$ admits no `SphericalMap` structure. -/
theorem completeGraph_fin_six_not_spherical_of_five_color (M : SphericalMap 6) :
    M.graph ≠ (⊤ : SimpleGraph (Fin 6)) := by
  intro htop
  apply completeGraph_fin_six_not_colorable_five
  rw [← htop]
  exact sphericalMap_five_color_direct M

/-- The complete graph $K_5$ on `Fin 5` is not 4-colorable. -/
theorem completeGraph_fin_five_not_colorable_four :
    ¬ (⊤ : SimpleGraph (Fin 5)).Colorable 4 := by
  intro ⟨C⟩
  have hinj : Function.Injective C := by
    intro u v huv
    by_contra hne
    exact C.valid hne huv
  have hle : Fintype.card (Fin 5) ≤ Fintype.card (Fin 4) :=
    Fintype.card_le_of_injective C hinj
  revert hle
  decide

/-- **Kuratowski $K_5$ Exclusion for `SphericalMap`**:
The complete graph $K_5$ admits no face-filling rotation system (`SphericalMap 5`). -/
theorem completeGraph_fin_five_not_spherical (M : SphericalMap 5) :
    M.graph ≠ (⊤ : SimpleGraph (Fin 5)) := by
  intro htop
  apply completeGraph_fin_five_not_colorable_four
  rw [← htop]
  exact sphericalMap_four_color M

/-- **Kuratowski $K_5$ Exclusion for `PlaneMap`**:
The complete graph $K_5$ cannot be generated as a constructive `PlaneMap 5`. -/
theorem completeGraph_fin_five_not_planeMap (M : PlaneMap 5) :
    M.graph ≠ (⊤ : SimpleGraph (Fin 5)) := by
  intro htop
  apply completeGraph_fin_five_not_colorable_four
  rw [← htop]
  exact planeMap_four_color M

end FourColor.BookShowcase
