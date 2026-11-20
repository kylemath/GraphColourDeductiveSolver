import DCheckPinchGeom
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.OccToRing
/-! Job 26 step (iii), the D-glue half (exploratory): **D-reducibility for an occurrence whose ring is only a face
walk.** `ConfigOccW` is `ConfigOcc` with the ring a `FaceWalk` of the deleted map `G` (distinct darts; vertices may
repeat: pinches and folds of the third ring). The gluing `colorable_of_ext` never used ring injectivity, so it is
restated verbatim. `KempeMatching` comes from `FaceWalk.kempeMatching` (DCheckPinchGeom) instead of the ring-face
route. The result `ConfigOccW.colorable_of_dReducible*` is the face-walk form of `ConfigOcc.colorable_of_dReducible*`.

What is left for step (iii): producing a `ConfigOccW` from an appearing 2-ball (the third ring as a face walk of the
outside map, with distinct darts). -/

namespace SimpleGraph.SphericalMap
open KempeSlide ShortCycleFill SphericalTriangulation DCheck DCheck.R2

variable {n : ℕ}

/-- An occurrence of a configuration with interior `ι` whose ring `ρ` is a face walk of the deleted map `G`. -/
structure ConfigOccW (T G : SphericalMap n) (r m : ℕ) (ρ : ℕ → Fin n) (ι : Fin m → Fin n)
    (intAdj : Fin m → Fin m → Bool) (ringAdj : Fin m → ℕ → Bool) : Prop where
  ring : FaceWalk G r ρ
  ιinj : Function.Injective ι
  ringOff : ∀ t a, ρ t ≠ ι a
  hG : ∀ x y, G.Adj x y ↔ T.Adj x y ∧ (∀ a, x ≠ ι a) ∧ (∀ a, y ≠ ι a)
  nbr : ∀ a w, T.Adj (ι a) w →
    (∃ b, w = ι b ∧ intAdj a b = true) ∨ (∃ t, t < r ∧ w = ρ t ∧ ringAdj a t = true)
  pos : 0 < m

variable {T G : SphericalMap n} {r m : ℕ} {ρ : ℕ → Fin n} {ι : Fin m → Fin n}
  {intAdj : Fin m → Fin m → Bool} {ringAdj : Fin m → ℕ → Bool}

/-- A ring face is a face walk (vertex injectivity gives dart injectivity). -/
theorem RingFace.toFaceWalk (R : RingFace G r ρ) : FaceWalk G r ρ :=
  ⟨R.pos, R.per, R.adj, R.step, fun s t hs ht e _ => R.inj s t hs ht e⟩

/-- A face walk from its facts below the period (as `RingFace.mk_lt`, with dart injectivity in place of vertex
injectivity). -/
theorem FaceWalk.mk_lt (hr : 0 < r) (hper : ∀ t, ρ (t + r) = ρ t) (hadj : ∀ t, t < r → G.Adj (ρ t) (ρ (t + 1)))
    (hstep : ∀ t, t < r → ∀ h1 h2, G.rotation.faceNext ⟨(ρ t, ρ (t + 1)), h1⟩ = ⟨(ρ (t + 1), ρ (t + 2)), h2⟩)
    (hdinj : ∀ s t, s < r → t < r → ρ s = ρ t → ρ (s + 1) = ρ (t + 1) → s = t) : FaceWalk G r ρ := by
  have hm : ∀ t, ρ t = ρ (t % r) := fun t => (per_mod' hper t).symm
  have m1 : ∀ t, ρ (t + 1) = ρ (t % r + 1) := fun t => per_cong hper (Nat.ModEq.add_right 1 (Nat.mod_modEq t r)).symm
  have m2 : ∀ t, ρ (t + 2) = ρ (t % r + 2) := fun t => per_cong hper (Nat.ModEq.add_right 2 (Nat.mod_modEq t r)).symm
  have adj' : ∀ t, G.Adj (ρ t) (ρ (t + 1)) := fun t => by
    rw [hm t, m1 t]; exact hadj _ (Nat.mod_lt _ hr)
  refine ⟨hr, hper, adj', fun t => ?_, hdinj⟩
  have h1 : G.Adj (ρ (t % r)) (ρ (t % r + 1)) := hadj _ (Nat.mod_lt _ hr)
  have h2 : G.Adj (ρ (t % r + 1)) (ρ (t % r + 1 + 1)) := adj' _
  have key := hstep _ (Nat.mod_lt _ hr) h1 h2
  have e1 : (⟨(ρ t, ρ (t + 1)), adj' t⟩ : G.Dart) = ⟨(ρ (t % r), ρ (t % r + 1)), h1⟩ := by
    apply Dart.ext; apply Prod.ext
    · exact hm t
    · exact m1 t
  have e2 : (⟨(ρ (t + 1), ρ (t + 2)), adj' (t + 1)⟩ : G.Dart) =
      ⟨(ρ (t % r + 1), ρ (t % r + 2)), h2⟩ := by
    apply Dart.ext; apply Prod.ext
    · exact m1 t
    · exact m2 t
  rw [e1, key, e2]

/-- The rotation step is a function (as AppearsOcc's `nx_func`, which the build overlay lacks). -/
theorem nx_func {M : SphericalMap n} {u v w w' : Fin n} (h : Nx M u v w) (h' : Nx M u v w') : w = w' := by
  obtain ⟨h1, e1⟩ := h
  obtain ⟨h2, e2⟩ := h'
  exact e1.symm.trans e2

/-- **A full rotation chain has distinct entries.** At a vertex of degree `d`, a chain `x 0, …, x (d-1)` of
consecutive neighbours (`Nx`) lists each neighbour once (the rotation at `v` is a single `d`-cycle). -/
theorem chain_inj {M : SphericalMap n} {v : Fin n} {d : ℕ} (hd : M.graph.degree v = d) {x : ℕ → Fin n}
    (h0 : M.Adj v (x 0)) (hchain : ∀ j, j + 1 < d → Nx M v (x j) (x (j + 1))) :
    ∀ i j, i < d → j < d → x i = x j → i = j := by
  classical
  intro i j hi hj e
  let R := M.rotation
  let σ := R.neighborRotation v
  let w : M.graph.neighborSet v := ⟨x 0, h0⟩
  have hsemi : Function.Semiconj (M.graph.dartOfNeighborSet v) σ R.next := R.neighbor_rotation_dart v
  have hit : ∀ k, (⇑R.next)^[k] ⟨(v, x 0), h0⟩ = M.graph.dartOfNeighborSet v (σ^[k] w) := fun k =>
    (hsemi.iterate_right k w).symm
  have hp : Function.minimalPeriod σ w = d := by rw [R.neighbor_period_eq_degree, hd]
  obtain ⟨hi', ei⟩ := iterate_chain h0 (k := d - 1) (fun j hj => hchain j (by omega)) i (by omega)
  obtain ⟨hj', ej⟩ := iterate_chain h0 (k := d - 1) (fun j hj => hchain j (by omega)) j (by omega)
  have hij : (⇑R.next)^[i] ⟨(v, x 0), h0⟩ = (⇑R.next)^[j] ⟨(v, x 0), h0⟩ := by
    rw [ei, ej]; apply Dart.ext; apply Prod.ext
    · rfl
    · exact e
  rw [hit, hit] at hij
  exact Function.iterate_injOn_Iio_minimalPeriod (by rw [hp]; exact hi) (by rw [hp]; exact hj)
    (M.graph.dartOfNeighborSet_injective _ hij)

def ConfigOccW.hole (_O : ConfigOccW T G r m ρ ι intAdj ringAdj) : Fin n := ι ⟨0, _O.pos⟩

theorem ConfigOccW.ring_ne_hole (O : ConfigOccW T G r m ρ ι intAdj ringAdj) (t : ℕ) : ρ t ≠ O.hole :=
  O.ringOff t _

theorem ConfigOccW.ring_proper (O : ConfigOccW T G r m ρ ι intAdj ringAdj) {c : Fin n → Fin 4}
    (hc : ProperOff G.graph O.hole c) (t : ℕ) : c (ρ t) ≠ c (ρ (t + 1)) :=
  hc (O.ring.adj t) (O.ring_ne_hole t) (O.ring_ne_hole (t + 1))

theorem ConfigOccW.ring_proper_wrap (O : ConfigOccW T G r m ρ ι intAdj ringAdj)
    {c : Fin n → Fin 4} (hc : ProperOff G.graph O.hole c) (t : ℕ) (ht : t + 1 = r) :
    c (ρ t) ≠ c (ρ 0) := by
  have e : ρ (t + 1) = ρ 0 := by rw [ht, show r = 0 + r by omega]; exact O.ring.per 0
  have := O.ring_proper hc t
  rwa [e] at this

/-- **Gluing** (verbatim `ConfigOcc.colorable_of_ext`; the ring enters only through `ringOff` and `nbr`). -/
theorem ConfigOccW.colorable_of_ext (O : ConfigOccW T G r m ρ ι intAdj ringAdj)
    {c : Fin n → Fin 4} (hc : ProperOff G.graph O.hole c) (σ : Equiv.Perm (Fin 4))
    (κ : ℕ → Fin 4) (hκ : ∀ t, t < r → c (ρ t) = σ (κ t)) (lam : Fin m → Fin 4)
    (hint : ∀ a b, intAdj a b = true → lam a ≠ lam b)
    (hring : ∀ a t, t < r → ringAdj a t = true → lam a ≠ κ t)
    (hsym : ∀ a b, intAdj a b = true → intAdj b a = true) : T.graph.Colorable 4 := by
  classical
  let col : Fin n → Fin 4 := fun x =>
    if hx : ∃ a, x = ι a then σ (lam (Classical.choose hx)) else c x
  have col_int : ∀ a, col (ι a) = σ (lam a) := by
    intro a
    have hx : ∃ b, ι a = ι b := ⟨a, rfl⟩
    simp only [col, dif_pos hx]
    rw [← O.ιinj (Classical.choose_spec hx)]
  have col_out : ∀ x, (∀ a, x ≠ ι a) → col x = c x := by
    intro x hx
    have hx' : ¬ ∃ a, x = ι a := fun h => hx _ (Classical.choose_spec h)
    simp only [col, dif_neg hx']
  have int_edge : ∀ a w, T.Adj (ι a) w → col (ι a) ≠ col w := by
    intro a w haw
    rcases O.nbr a w haw with ⟨b, rfl, hab⟩ | ⟨t, ht, rfl, hat⟩
    · rw [col_int, col_int]; exact σ.injective.ne (hint a b hab)
    · rw [col_int, col_out _ (O.ringOff t), hκ t ht]
      exact σ.injective.ne (hring a t ht hat)
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro x y hxy
  by_cases hx : ∃ a, x = ι a
  · obtain ⟨a, rfl⟩ := hx
    exact int_edge a y hxy
  · by_cases hy : ∃ a, y = ι a
    · obtain ⟨a, rfl⟩ := hy
      exact (int_edge a x hxy.symm).symm
    · have hx' : ∀ a, x ≠ ι a := fun a h => hx ⟨a, h⟩
      have hy' : ∀ a, y ≠ ι a := fun a h => hy ⟨a, h⟩
      rw [col_out x hx', col_out y hy']
      exact hc ((O.hG x y).2 ⟨hxy, hx', hy'⟩) (hx' _) (hy' _)

end SimpleGraph.SphericalMap
