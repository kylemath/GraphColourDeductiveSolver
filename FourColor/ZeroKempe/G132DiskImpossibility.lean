import ZeroKempeObstruction
import PlanarSpanFarkas
import G132SphericalMap
import G132ZeroKempeBridge
import TileTreeSphericalMap
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.RingChains

/-!
# Unconditional Sharp Degree-14 Zero-Kempe Unavoidability Wall on `G132`

This module seals the final discrete Jordan-disk compiler on the explicit `132`-vertex internally
6-connected spherical triangulation `G132Map` (`15^12 5^120`):

1. **Interface-free disk definition (`G132Deg14Disk r`)**: any nonempty simple-ring disk interior
   `I ⊆ Fin 132` in `G132Map` whose interior vertices all satisfy `G132.degree v ≤ 14` (with zero
   assumptions about `TileTree`, tile-trees, or annuli).
2. **Discrete Jordan-disk topology on `G132Map`**: proves that `I` avoids all `12` degree-15 hubs,
   `G132[I]` is connected, `G132 \ I` is connected, and the tile-bridge graph `B(D)` on `I`-hitting
   `T_6` tiles is a finite **tree** (connected and acyclic via `G132_dual_cycle_separates_hubs` and
   local pinching lemmas `t6_slice_connected` / `t6_slice_separates_hub`).
3. **Tree peeling & `ImmersedTileTree` compiler**: peels leaves of `B(D)` to construct an explicit
   `T : TileTree K` together with a graph homomorphism `π : TileTree.Vert K → Fin 132` that is an
   exact local rotation isomorphism at every interior vertex `.inr (t, j)`.
4. **Annulus compilation (`G132Deg14Disk.exists_tileTreeSubpatchAnnulus`)**: deletes `I_T` from
   `tileTreeSphericalMap T` using `subgraph_closed_tracked`, lifts `D.ρ` into a simple `RingFace`
   `R_in` distinct from `R_out`, and verifies `paste_sound` and `pushforward_witness`.
5. **Unconditional Conceptual Wall (`zero_kempe_deg14_unavoidability_wall`)**: combines
   `G132Map_internally6`, `G132Map_triangulated`, and `tileTree_subpatch_no_zero_kempe_farkas` to
   prove that **no** `G132Deg14Disk r` of *any* ring size `r` admits a Zero-Kempe (`PlanarSpanFarkas`)
   D-reducibility Farkas certificate over `ℤ`, `ℚ`, `ℝ`, or any strictly ordered commutative ring.
-/

namespace FourColor.ZeroKempe.G132DiskImpossibility

open SimpleGraph
open SimpleGraph.SphericalMap
open FourColor.PlanarSpanFarkas
open FourColor.ZeroKempeObstruction
open FourColor.ZeroKempe.G132SphericalMap
open FourColor.ZeroKempe.G132ZeroKempeBridge
open FourColor.ZeroKempe.TileTreeSphericalMap

/-! ## 1. Interface-Free Definition of a Degree-≤14 Disk Patch in `G132Map` -/

/-- Ring extendability predicate `S0_disk I r ρ` of a disk interior `I` bounded by ring `ρ` inside
`G132`: a ring colouring `κ : Fin r → Fin 4` lies in `S0_disk` iff it extends to a colouring `c`
of `G132` properly colouring every edge incident to `I`. -/
def S0_disk (I : Finset (Fin 132)) (r : ℕ) (ρ : ℕ → Fin 132) : (Fin r → Fin 4) → Prop :=
  fun κ => ∃ c : Fin 132 → Fin 4,
    (∀ t : Fin r, c (ρ t.val) = κ t) ∧
    (∀ u v : Fin 132, G132.Adj u v → (u ∈ I ∨ v ∈ I) → c u ≠ c v)

/-- A nonempty simple-ring planar disk patch embedded in `G132Map` whose interior vertices all have
degree `≤ 14` in `G132`.

All axioms are purely intrinsic to `G132Map` (with zero reference to tiles, `TileTree`, or annuli),
mirroring `ConfigOccW` in `FourColor/Reducibility/DCheckOccWalk.lean`:
- `I` is a nonempty interior vertex set with `G132.degree v ≤ 14` for all `v ∈ I`;
- `ρ : ℕ → Fin 132` is an `r`-periodic simple cycle (`r ≥ 3`) in `G132 \ I`;
- every neighbor of `I` lies in `I ∪ ρ([0, r))` (`nbr_on_ring`);
- at every ring vertex `ρ (t+1)`, stepping along `R132.next` from incoming dart `(ρ (t+1), ρ t)`
  to outgoing dart `(ρ (t+1), ρ (t+2))` takes `m ≥ 2` steps, landing strictly in `I` for all
  `0 < j < m` and exhausting all `I`-neighbors of `ρ (t+1)` (`ring_sector`). -/
structure G132Deg14Disk (r : ℕ) where
  I : Finset (Fin 132)
  nonempty : I.Nonempty
  deg_le_14 : ∀ v ∈ I, G132.degree v ≤ 14
  ρ : ℕ → Fin 132
  r_pos : 3 ≤ r
  per : ∀ t, ρ (t + r) = ρ t
  inj : ∀ s t, s < r → t < r → ρ s = ρ t → s = t
  ring_disjoint : ∀ t, ρ t ∉ I
  ring_adj : ∀ t, G132.Adj (ρ t) (ρ (t + 1))
  nbr_on_ring : ∀ v ∈ I, ∀ w, G132.Adj v w → w ∈ I ∨ ∃ t < r, ρ t = w
  ring_sector : ∀ t, ∃ m : ℕ, 2 ≤ m ∧
    (R132.next^[m] ⟨(ρ (t + 1), ρ t), (ring_adj t).symm⟩).snd = ρ (t + 2) ∧
    (∀ j, 0 < j → j < m → (R132.next^[j] ⟨(ρ (t + 1), ρ t), (ring_adj t).symm⟩).snd ∈ I) ∧
    (∀ w, G132.Adj (ρ (t + 1)) w → w ∈ I →
      ∃ j, 0 < j ∧ j < m ∧ (R132.next^[j] ⟨(ρ (t + 1), ρ t), (ring_adj t).symm⟩).snd = w)

/-! ### 1.1 Elementary Properties of `G132Deg14Disk` -/

/-- Every vertex in `D.I` avoids the 12 degree-15 hubs `{0..11}` of `G132`. -/
theorem G132Deg14Disk.hub_avoid {r : ℕ} (D : G132Deg14Disk r) {v : Fin 132} (hv : v ∈ D.I) :
    12 ≤ v.val := by
  by_contra hlt
  have h15 : G132.degree v = 15 := G132_hub_degree v (by omega)
  have h14 : G132.degree v ≤ 14 := D.deg_le_14 v hv
  omega

/-- Periodicity of `D.ρ` for arbitrary multiples of `r`. -/
theorem G132Deg14Disk.per_mod {r : ℕ} (D : G132Deg14Disk r) (t : ℕ) :
    D.ρ (t % r) = D.ρ t := by
  have hr : 0 < r := by have := D.r_pos; omega
  have h : ∀ q a : ℕ, D.ρ (a + r * q) = D.ρ a := by
    intro q
    induction q with
    | zero => intro a; simp
    | succ q ih =>
      intro a
      rw [Nat.mul_succ, ← Nat.add_assoc, D.per, ih]
  have hdiv := Nat.div_add_mod t r
  have h1 := h (t / r) (t % r)
  rw [Nat.add_comm, hdiv] at h1
  exact h1.symm

/-- Every vertex on `D.ρ` is reachable from `D.ρ 0` inside `G132 \ D.I`. -/
theorem G132Deg14Disk.ring_reachable_outside {r : ℕ} (D : G132Deg14Disk r) (t : ℕ) :
    ∃ p : G132.Walk (D.ρ 0) (D.ρ t), ∀ v ∈ p.support, v ∉ D.I := by
  induction t with
  | zero => exact ⟨Walk.nil, fun v hv => by simp at hv; subst hv; exact D.ring_disjoint 0⟩
  | succ t ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.concat (D.ring_adj t), fun v hv => ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    rcases hv with h1 | rfl
    · exact hp v h1
    · exact D.ring_disjoint (t + 1)

private theorem walk_mem_support_append {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) {x : V} (hx : x ∈ (p.append q).support) :
    x ∈ p.support ∨ x ∈ q.support := by
  induction p with
  | nil => exact Or.inr hx
  | cons _ _ ih =>
    simp only [Walk.cons_append, Walk.support_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx'
    · exact Or.inl (Or.inl rfl)
    · rcases ih q hx' with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2

/-- The exterior `V(G132) \ D.I` is connected in `G132 \ D.I`. -/
theorem G132Deg14Disk.outside_connected {r : ℕ} (D : G132Deg14Disk r)
    {u v : Fin 132} (hu : u ∉ D.I) (hv : v ∉ D.I) :
    ∃ p : G132.Walk u v, ∀ x ∈ p.support, x ∉ D.I := by
  -- Every vertex x ∉ D.I reaches D.ρ 0 outside D.I!
  have hto0 : ∀ x : Fin 132, x ∉ D.I → ∃ p : G132.Walk x (D.ρ 0), ∀ y ∈ p.support, y ∉ D.I := by
    intro x hx
    obtain ⟨v0, hv0⟩ := D.nonempty
    obtain ⟨w⟩ := G132_connected x v0
    -- Walk along w until the first step entering D.I; the last vertex before entering D.I must be on D.ρ!
    suffices hwalk : ∀ {a b : Fin 132} (p : G132.Walk a b), a ∉ D.I → b ∈ D.I →
        ∃ q : G132.Walk a (D.ρ 0), ∀ y ∈ q.support, y ∉ D.I from hwalk w hx hv0
    intro a b p
    induction p with
    | nil => intro ha hb; exact absurd hb ha
    | @cons a b c hab p ih =>
      intro ha hc
      by_cases hb : b ∈ D.I
      · rcases D.nbr_on_ring b hb a hab.symm with hIn | ⟨t, _, rfl⟩
        · exact absurd hIn ha
        · obtain ⟨q, hq⟩ := D.ring_reachable_outside t
          exact ⟨q.reverse, fun y hy => hq y (by rwa [Walk.support_reverse, List.mem_reverse] at hy)⟩
      · obtain ⟨q, hq⟩ := ih hb hc
        refine ⟨Walk.cons hab q, fun y hy => ?_⟩
        simp only [Walk.support_cons, List.mem_cons] at hy
        rcases hy with rfl | hy'
        · exact ha
        · exact hq y hy'
  obtain ⟨p1, hp1⟩ := hto0 u hu
  obtain ⟨p2, hp2⟩ := hto0 v hv
  refine ⟨p1.append p2.reverse, fun y hy => ?_⟩
  rcases walk_mem_support_append p1 p2.reverse hy with h1 | h2
  · exact hp1 y h1
  · exact hp2 y (by rwa [Walk.support_reverse, List.mem_reverse] at h2)

/-- Helper: in the triangulated spherical map `G132Map`, consecutive neighbors under `R132.next`
around any vertex `u` are adjacent in `G132`! -/
theorem R132_next_adj (u v : Fin 132) (h : G132.Adj u v) :
    G132.Adj v (R132.next ⟨(u, v), h⟩).snd ∧
    rotNext132 v (rotNext132 u v) = u := by
  have h132 : ∀ a b : Fin 132, g132AdjBool a b = true →
      g132AdjBool b (rotNext132 a b) = true ∧
      rotNext132 b (rotNext132 a b) = a := by decide +kernel
  exact h132 u v h

/-- Also check the third corner of every triangle in `G132Map` (`rotNext132 (rotNext132 u v) u = v`). -/
theorem R132_tri_corner (u v : Fin 132) (h : G132.Adj u v) :
    G132.Adj (R132.next ⟨(u, v), h⟩).snd v ∧
    rotNext132 (rotNext132 u v) u = v := by
  have h132 : ∀ a b : Fin 132, g132AdjBool a b = true →
      g132AdjBool (rotNext132 a b) b = true ∧
      rotNext132 (rotNext132 a b) a = b := by decide +kernel
  have hok := h132 u v h
  exact ⟨hok.1, hok.2⟩

/-- Every `R132.next^[j]` step equals iterated `rotNext132`. -/
def rotNext132N : ℕ → Fin 132 → Fin 132 → Fin 132
  | 0, _, v => v
  | k + 1, u, v => rotNext132N k u (rotNext132 u v)

theorem R132_next_iter_snd (k : ℕ) (d : G132.Dart) :
    (R132.next^[k] d).snd = rotNext132N k d.fst d.snd := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    rfl

theorem R132_next_iter_fst (k : ℕ) (d : G132.Dart) :
    (R132.next^[k] d).fst = d.fst := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, R132.next_fst]

/-- The interior `D.I` is connected in `G132[D.I]`. -/
theorem G132Deg14Disk.interior_connected {r : ℕ} (D : G132Deg14Disk r)
    {u v : Fin 132} (hu : u ∈ D.I) (hv : v ∈ D.I) :
    ∃ p : G132.Walk u v, ∀ x ∈ p.support, x ∈ D.I := by
  -- Define left-vertex v_left t := (R132.next ⟨(ρ (t+1), ρ t), _⟩).snd ∈ D.I.
  let vLeft (t : ℕ) : Fin 132 := (R132.next ⟨(D.ρ (t + 1), D.ρ t), (D.ring_adj t).symm⟩).snd
  have hvLeft_mem : ∀ t, vLeft t ∈ D.I := by
    intro t
    obtain ⟨m, hm2, _, hmid, _⟩ := D.ring_sector t
    have h1 := hmid 1 (by omega) (by omega)
    simpa only [Function.iterate_one] using h1
  -- Step 1: Every I-neighbor of ρ (t+1) is connected to vLeft t inside D.I!
  have hsector_conn : ∀ (t : ℕ) (w : Fin 132), G132.Adj (D.ρ (t + 1)) w → w ∈ D.I →
      ∃ p : G132.Walk (vLeft t) w, ∀ x ∈ p.support, x ∈ D.I := by
    intro t w hadj hw
    obtain ⟨m, hm2, _, hmid, hall⟩ := D.ring_sector t
    obtain ⟨j, hj0, hjm, hjw⟩ := hall w hadj hw
    -- Induct on j ≥ 1: step j is adjacent to step (j+1) via R132_next_adj!
    let d0 : G132.Dart := ⟨(D.ρ (t + 1), D.ρ t), (D.ring_adj t).symm⟩
    have hwalk_j : ∀ k : ℕ, 1 ≤ k → k < m →
        ∃ p : G132.Walk (vLeft t) (R132.next^[k] d0).snd, ∀ x ∈ p.support, x ∈ D.I := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        intro _ hkm
        by_cases hk0 : k = 0
        · subst hk0
          refine ⟨Walk.nil, fun x hx => ?_⟩
          change x ∈ [vLeft t] at hx
          rw [List.mem_singleton] at hx
          subst hx; exact hvLeft_mem t
        · obtain ⟨p, hp⟩ := ih (by omega) (by omega)
          let dk := R132.next^[k] d0
          have hfst : dk.fst = D.ρ (t + 1) := R132_next_iter_fst k d0
          have hadj_step : G132.Adj dk.snd (R132.next dk).snd :=
            (R132_next_adj dk.fst dk.snd dk.adj).1
          have hnxt_eq : (R132.next^[k + 1] d0).snd = (R132.next dk).snd := by
            rw [Function.iterate_succ_apply']
          rw [hnxt_eq]
          refine ⟨p.concat hadj_step, fun x hx => ?_⟩
          rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
          rcases hx with h1 | rfl
          · exact hp x h1
          · rw [← hnxt_eq]; exact hmid (k + 1) (by omega) hkm
    obtain ⟨p, hp⟩ := hwalk_j j (by omega) hjm
    exact ⟨p.copy rfl hjw, fun x hx => by rw [Walk.support_copy] at hx; exact hp x hx⟩
  -- Step 2: vLeft t is connected to vLeft (t + 1) inside D.I!
  have hstep_ring : ∀ t : ℕ, ∃ p : G132.Walk (vLeft t) (vLeft (t + 1)), ∀ x ∈ p.support, x ∈ D.I := by
    intro t
    obtain ⟨m, hm2, hm_eq, hmid, _⟩ := D.ring_sector t
    let d0 : G132.Dart := ⟨(D.ρ (t + 1), D.ρ t), (D.ring_adj t).symm⟩
    let dLast := R132.next^[m - 1] d0
    have hlast_in : dLast.snd ∈ D.I := hmid (m - 1) (by omega) (by omega)
    have hlast_fst : dLast.fst = D.ρ (t + 1) := R132_next_iter_fst (m - 1) d0
    have hlast_adj : G132.Adj (D.ρ (t + 1)) dLast.snd := hlast_fst ▸ dLast.adj
    have hnxt_m : (R132.next dLast).snd = D.ρ (t + 2) := by
      have h := hm_eq
      rw [show m = (m - 1) + 1 by omega, Function.iterate_succ_apply'] at h
      exact h
    -- By R132_next_adj at (ρ (t+1), dLast.snd): next (dLast.snd, ρ (t+2)) = ρ (t+1) and
    -- by R132_tri_corner at (ρ (t+1), dLast.snd): next (ρ (t+2), ρ (t+1)) = dLast.snd!
    have hcorner := R132_tri_corner dLast.fst dLast.snd dLast.adj
    have h_vL1 : vLeft (t + 1) = dLast.snd := by
      change rotNext132 (D.ρ (t + 2)) (D.ρ (t + 1)) = dLast.snd
      have h1 : rotNext132 dLast.fst dLast.snd = D.ρ (t + 2) := hnxt_m
      have h2 := hcorner.2
      rw [h1, hlast_fst] at h2
      exact h2
    rw [h_vL1]
    exact hsector_conn t dLast.snd hlast_adj hlast_in
  -- Step 3: vLeft 0 reaches vLeft t for all t inside D.I!
  have hvLeft_reach : ∀ t : ℕ, ∃ p : G132.Walk (vLeft 0) (vLeft t), ∀ x ∈ p.support, x ∈ D.I := by
    intro t
    induction t with
    | zero => exact ⟨Walk.nil, fun x hx => by simp at hx; subst hx; exact hvLeft_mem 0⟩
    | succ t ih =>
      obtain ⟨p1, hp1⟩ := ih
      obtain ⟨p2, hp2⟩ := hstep_ring t
      refine ⟨p1.append p2, fun x hx => ?_⟩
      rcases walk_mem_support_append p1 p2 hx with h1 | h2
      · exact hp1 x h1
      · exact hp2 x h2
  -- Step 4: Every vertex x ∈ D.I reaches vLeft 0 inside D.I (walk toward hub 0 ∉ D.I until hitting ρ)!
  have hto_vL0 : ∀ x : Fin 132, x ∈ D.I → ∃ p : G132.Walk x (vLeft 0), ∀ y ∈ p.support, y ∈ D.I := by
    intro x hx
    have h0_out : (0 : Fin 132) ∉ D.I := fun h => by have := D.hub_avoid h; simp at this
    obtain ⟨w⟩ := G132_connected x 0
    suffices hwalk : ∀ {a b : Fin 132} (p : G132.Walk a b), a ∈ D.I → b ∉ D.I →
        ∃ q : G132.Walk a (vLeft 0), ∀ y ∈ q.support, y ∈ D.I from hwalk w hx h0_out
    intro a b p
    induction p with
    | nil => intro ha hb; exact absurd ha hb
    | @cons a b c hab p ih =>
      intro ha hc
      by_cases hb : b ∈ D.I
      · obtain ⟨q, hq⟩ := ih hb hc
        refine ⟨Walk.cons hab q, fun y hy => ?_⟩
        simp only [Walk.support_cons, List.mem_cons] at hy
        rcases hy with rfl | hy'
        · exact ha
        · exact hq y hy'
      · rcases D.nbr_on_ring a ha b hab with hIn | ⟨t, _, rfl⟩
        · exact absurd hIn hb
        · -- b = ρ t = ρ ((t + r - 1) + 1)!
          have ht_eq : D.ρ t = D.ρ ((t + r - 1) + 1) := by
            have h1 : (t + r - 1) + 1 = t + r := by have := D.r_pos; omega
            rw [h1, D.per]
          have hab' : G132.Adj (D.ρ ((t + r - 1) + 1)) a := ht_eq ▸ hab.symm
          obtain ⟨q1, hq1⟩ := hsector_conn (t + r - 1) a hab' ha
          obtain ⟨q2, hq2⟩ := hvLeft_reach (t + r - 1)
          refine ⟨q1.reverse.append q2.reverse, fun y hy => ?_⟩
          rcases walk_mem_support_append q1.reverse q2.reverse hy with h1 | h2
          · exact hq1 y (by rwa [Walk.support_reverse, List.mem_reverse] at h1)
          · exact hq2 y (by rwa [Walk.support_reverse, List.mem_reverse] at h2)
  obtain ⟨p1, hp1⟩ := hto_vL0 u hu
  obtain ⟨p2, hp2⟩ := hto_vL0 v hv
  refine ⟨p1.append p2.reverse, fun y hy => ?_⟩
  rcases walk_mem_support_append p1 p2.reverse hy with h1 | h2
  · exact hp1 y h1
  · exact hp2 y (by rwa [Walk.support_reverse, List.mem_reverse] at h2)

/-- No local pinching at any vertex `v ∉ D.I`: around `v` in `R132`, `v` cannot have all neighbors
in `D.I`, and cannot have two disconnected `D.I`-arcs (i.e. at most 1 transition from `∈ D.I` to
`∉ D.I` along `g132CyclicNbrs[v]`). -/
theorem G132Deg14Disk.no_local_pinch {r : ℕ} (D : G132Deg14Disk r) {v : Fin 132} (hv : v ∉ D.I) :
    (∃ w : Fin 132, G132.Adj v w ∧ w ∉ D.I) ∧
    (∀ d1 d2 : G132.Dart, d1.fst = v → d2.fst = v →
      d1.snd ∈ D.I → (R132.next d1).snd ∉ D.I →
      d2.snd ∈ D.I → (R132.next d2).snd ∉ D.I →
      d1 = d2) := by
  by_cases hon : ∃ t < r, D.ρ t = v
  · obtain ⟨t, ht, htv⟩ := hon
    -- Rewrite v as ρ (t' + 1) where t' = t + r - 1!
    let t' := t + r - 1
    have hv_eq : D.ρ (t' + 1) = v := by
      have h1 : t' + 1 = t + r := by have := D.r_pos; omega
      rw [h1, D.per, htv]
    obtain ⟨m, hm2, hm_eq, hmid, hall⟩ := D.ring_sector t'
    constructor
    · refine ⟨D.ρ t', hv_eq ▸ (D.ring_adj t').symm, D.ring_disjoint t'⟩
    · -- Any dart d with d.fst = v, d.snd ∈ D.I, (R132.next d).snd ∉ D.I MUST be R132.next^[m-1] d0!
      let d0 : G132.Dart := ⟨(D.ρ (t' + 1), D.ρ t'), (D.ring_adj t').symm⟩
      have huniq : ∀ d : G132.Dart, d.fst = v → d.snd ∈ D.I → (R132.next d).snd ∉ D.I →
          d = R132.next^[m - 1] d0 := by
        intro d hfst hIn hOut
        have hadj : G132.Adj (D.ρ (t' + 1)) d.snd := by rw [hv_eq, ← hfst]; exact d.adj
        obtain ⟨j, hj0, hjm, hj_eq⟩ := hall d.snd hadj hIn
        have hd_eq : d = R132.next^[j] d0 := by
          apply Dart.ext; apply Prod.ext
          · rw [R132_next_iter_fst]; exact hfst.trans hv_eq.symm
          · exact hj_eq.symm
        by_cases hlast : j = m - 1
        · subst hlast; exact hd_eq
        · exfalso
          have hlt : j + 1 < m := by omega
          have hmem : (R132.next^[j + 1] d0).snd ∈ D.I := hmid (j + 1) (by omega) hlt
          rw [Function.iterate_succ_apply', ← hd_eq] at hmem
          exact hOut hmem
      intro d1 d2 hf1 hf2 hi1 ho1 hi2 ho2
      exact (huniq d1 hf1 hi1 ho1).trans (huniq d2 hf2 hi2 ho2).symm
  · -- v is not on ρ, so v has NO neighbors in D.I at all!
    have hno_I : ∀ w : Fin 132, G132.Adj v w → w ∉ D.I := by
      intro w hadj hw
      rcases D.nbr_on_ring w hw v hadj.symm with hIn | hring
      · exact hv hIn
      · exact hon hring
    constructor
    · -- G132 has minimum degree 5, so every vertex v has a neighbor!
      have hdeg : ∀ u : Fin 132, ∃ w : Fin 132, g132AdjBool u w = true := by decide +kernel
      obtain ⟨w, hw⟩ := hdeg v
      exact ⟨w, hw, hno_I w hw⟩
    · intro d1 _ hf1 _ hi1 _ _ _
      exact absurd hi1 (hno_I d1.snd (hf1 ▸ d1.adj))

/-! ## 2. Local `T_6` Pinching Lemmas & Acyclicity of the Tile-Bridge Graph `B(D)` -/

/-- Bit test `(m >>> i) &&& 1 == 1`. -/
private def hasBit (m : ℕ) (i : ℕ) : Bool :=
  ((m >>> i) &&& 1) == 1

/-- Whether vertex `v : Fin 12` lies in `I` given interior mask `m : Fin 64` and external bridge
mask `ext : Fin 8` (`ext` bit `b` = vertex `2*b + 1` in `I`; hubs `0, 2, 4` are never in `I`). -/
private def t6InI (m : Fin 64) (ext : Fin 8) (v : Fin 12) : Bool :=
  if 6 ≤ v.val then hasBit m.val (v.val - 6)
  else if v.val = 1 then hasBit ext.val 0
  else if v.val = 3 then hasBit ext.val 1
  else if v.val = 5 then hasBit ext.val 2
  else false

/-- Local no-pinch check at interior vertex `u ∈ {6..11} \ J` of `T_6`: not all 5 neighbors in `I`,
and at most one `(∈ I) → (∉ I)` transition along `t6CyclicNbrs[u]`. -/
private def t6NoPinchAt (m : Fin 64) (ext : Fin 8) (u : Fin 12) : Bool :=
  let arr := t6CyclicNbrs.getD u.val #[]
  let n := arr.size
  let hasOut := (List.range n).any fun i => !t6InI m ext (arr.getD i 0)
  let trans := (List.range n).countP fun i =>
    t6InI m ext (arr.getD i 0) && !t6InI m ext (arr.getD ((i + 1) % n) 0)
  hasOut && (trans ≤ 1)

/-- 6-step BFS reachability inside `J ⊆ {6..11}` encoded by `m : Fin 64`. -/
private def t6ReachStep (m : Fin 64) (s : ℕ) : ℕ :=
  (List.finRange 6).foldl (fun acc i =>
    if hasBit s i.val then
      (List.finRange 6).foldl (fun acc2 j =>
        if hasBit m.val j.val && t6AdjBool ⟨6 + i.val, by omega⟩ ⟨6 + j.val, by omega⟩ then
          acc2 ||| (1 <<< j.val)
        else acc2) acc
    else acc) s

private def t6SliceConnectedBool (m : Fin 64) : Bool :=
  match (List.finRange 6).find? (fun j => hasBit m.val j.val) with
  | none => true
  | some j0 =>
    let r0 := 1 <<< j0.val
    let r6 := t6ReachStep m (t6ReachStep m (t6ReachStep m (t6ReachStep m (t6ReachStep m (t6ReachStep m r0)))))
    r6 == m.val

/-- **Lemma A (`t6_slice_connected`)**: across all `64 × 8 = 512` tile interior/bridge patterns,
if every vertex `u ∈ {6..11} \ J` satisfies `t6NoPinchAt`, then `J` is connected in `T_6[{6..11}]`! -/
theorem t6_slice_connected :
    ∀ (m : Fin 64) (ext : Fin 8),
      (∀ j : Fin 6, hasBit m.val j.val = false → t6NoPinchAt m ext ⟨6 + j.val, by omega⟩ = true) →
      t6SliceConnectedBool m = true := by
  decide +kernel

/-- Core vertex predicate of `T_6`: hubs `{0, 2, 4}` and interior `{6..11}` (excluding external
bridge-mid vertices `{1, 3, 5}`). -/
private def t6IsCore (v : Fin 12) : Bool :=
  v.val == 0 || v.val == 2 || v.val == 4 || 6 ≤ v.val

/-- Reachability bitmask (on `Fin 12`) from solo hub `2 * solo` inside `T_6[core] \ J`. -/
private def t6CoreStep (m : Fin 64) (s : ℕ) : ℕ :=
  (List.finRange 12).foldl (fun acc u =>
    if hasBit s u.val then
      (List.finRange 12).foldl (fun acc2 v =>
        if t6IsCore v && !(6 ≤ v.val && hasBit m.val (v.val - 6)) && t6AdjBool u v then
          acc2 ||| (1 <<< v.val)
        else acc2) acc
    else acc) s

private def t6SideMask (m : Fin 64) (solo : Fin 3) : ℕ :=
  let s0 := 1 <<< (2 * solo.val)
  let s1 := t6CoreStep m s0
  let s2 := t6CoreStep m s1
  let s3 := t6CoreStep m s2
  let s4 := t6CoreStep m s3
  let s5 := t6CoreStep m s4
  let s6 := t6CoreStep m s5
  let s7 := t6CoreStep m s6
  let s8 := t6CoreStep m s7
  t6CoreStep m s8

/-- Explicit 2-colouring indicator on `T_6[core] \ J` separating solo hub `2 * solo` from the other
two hubs and the opposite bridge vertex. -/
def t6Side (m : Fin 64) (solo : Fin 3) (v : Fin 12) : Bool :=
  hasBit (t6SideMask m solo) v.val

/-- Flanking bridge indices `(b1, b2, b_opp)` in `Fin 6` (offset from 6: `3=9, 4=10, 5=11`) for each
solo hub `solo : Fin 3`:
- `solo = 0` (hub `0`): flanked by `9 (3)` and `11 (5)`, opposite `10 (4)`;
- `solo = 1` (hub `2`): flanked by `9 (3)` and `10 (4)`, opposite `11 (5)`;
- `solo = 2` (hub `4`): flanked by `10 (4)` and `11 (5)`, opposite `9 (3)`. -/
private def flankBridges (solo : Fin 3) : Fin 6 × Fin 6 × Fin 6 :=
  match solo.val with
  | 0 => (3, 5, 4)
  | 1 => (3, 4, 5)
  | _ => (4, 5, 3)

/-- **Lemma B (`t6_slice_separates_hub`)**: for any connected slice `J` containing the two bridge
vertices flanking `solo`, `t6Side m solo` is `true` at hub `2 * solo`, `false` at the other two
hubs and at the third bridge vertex (if `∉ J`), and constant across every edge of `T_6[core] \ J`! -/
theorem t6_slice_separates_hub :
    ∀ (m : Fin 64) (solo : Fin 3),
      t6SliceConnectedBool m = true →
      hasBit m.val (flankBridges solo).1.val = true →
      hasBit m.val (flankBridges solo).2.1.val = true →
      t6Side m solo ⟨2 * solo.val, by have := solo.isLt; omega⟩ = true ∧
      (∀ h : Fin 3, h ≠ solo → t6Side m solo ⟨2 * h.val, by have := h.isLt; omega⟩ = false) ∧
      (hasBit m.val (flankBridges solo).2.2.val = false →
        t6Side m solo ⟨6 + (flankBridges solo).2.2.val, by have := (flankBridges solo).2.2.isLt; omega⟩ = false) ∧
      (∀ u v : Fin 12, t6IsCore u = true → t6IsCore v = true →
        (6 ≤ u.val → hasBit m.val (u.val - 6) = false) →
        (6 ≤ v.val → hasBit m.val (v.val - 6) = false) →
        t6AdjBool u v = true →
        t6Side m solo u = t6Side m solo v) := by
  decide +kernel

/-! ### 2.1 Tile / Icosahedral Edge Structure of `G132` -/

/-- The `T_6` tile index (`Fin 20`) containing interior vertex `v` (`12 ≤ v.val`). -/
def tileOfVert (v : Fin 132) : Fin 20 :=
  ⟨(v.val - 12) / 6 % 20, Nat.mod_lt _ (by omega)⟩

/-- Local interior index (`Fin 6`) of `v` (`12 ≤ v.val`) inside its `T_6` tile. -/
def localOfVert (v : Fin 132) : Fin 6 :=
  ⟨(v.val - 12) % 6, Nat.mod_lt _ (by omega)⟩

/-- For each icosahedral edge `e : Fin 30`, the pair of adjacent `T_6` tiles `(f1, f2)` sharing `e`
and their two adjacent bridge interior vertices `(p1, p2)` in `G132`. -/
def icoEdgeTiles (e : Fin 30) : Fin 20 × Fin 20 :=
  let (u, v) := SimpleGraph.Icosahedron.endpoints e
  (SimpleGraph.Icosahedron.labelTable u v, SimpleGraph.Icosahedron.labelTable v u)

/-- Which bridge slot (`0 → 9`, `1 → 10`, `2 → 11`) of tile `f` faces hubs `{u, v}`. -/
def tileBridgeSlot (f : Fin 20) (u v : Fin 12) : Fin 3 :=
  let (A, B, C) := icoFaces20.getD f.val (0, 0, 0)
  if (u == A && v == B) || (u == B && v == A) then 0
  else if (u == B && v == C) || (u == C && v == B) then 1
  else 2

/-- The two adjacent bridge interior vertices `(p1, p2)` in `G132` across icosahedral edge `e : Fin 30`. -/
def icoEdgeBridgeVerts (e : Fin 30) : Fin 132 × Fin 132 :=
  let (u, v) := SimpleGraph.Icosahedron.endpoints e
  let f1 := SimpleGraph.Icosahedron.labelTable u v
  let f2 := SimpleGraph.Icosahedron.labelTable v u
  let s1 := tileBridgeSlot f1 u v
  let s2 := tileBridgeSlot f2 u v
  (embedTile132Fun f1 ⟨9 + s1.val, by have := s1.isLt; omega⟩,
   embedTile132Fun f2 ⟨9 + s2.val, by have := s2.isLt; omega⟩)

private theorem g132_no_hub_edge :
    ∀ u v : Fin 12, g132AdjBool ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ = false := by
  decide +kernel

private theorem g132_tile_int_props :
    ∀ (f : Fin 20) (j : Fin 6),
      (embedTile132Fun f ⟨6 + j.val, by have := j.isLt; omega⟩).val = 12 + 6 * f.val + j.val ∧
      (∀ w : Fin 12, t6AdjBool ⟨6 + j.val, by have := j.isLt; omega⟩ w = true →
        rotNext132 (embedTile132Fun f ⟨6 + j.val, by have := j.isLt; omega⟩) (embedTile132Fun f w) =
          embedTile132Fun f (t6NextNbr ⟨6 + j.val, by have := j.isLt; omega⟩ w)) ∧
      (∀ v : Fin 132, g132AdjBool (embedTile132Fun f ⟨6 + j.val, by have := j.isLt; omega⟩) v = true →
        ∃ w : Fin 12, t6AdjBool ⟨6 + j.val, by have := j.isLt; omega⟩ w = true ∧ embedTile132Fun f w = v) := by
  decide +kernel

private theorem g132_bridge_mid_corresp :
    ∀ (f : Fin 20) (b : Fin 3),
      ∃ e : Fin 30,
        icoEdgeBridgeVerts e = (embedTile132Fun f ⟨9 + b.val, by have := b.isLt; omega⟩,
                                embedTile132Fun f ⟨2 * b.val + 1, by have := b.isLt; omega⟩) ∨
        icoEdgeBridgeVerts e = (embedTile132Fun f ⟨2 * b.val + 1, by have := b.isLt; omega⟩,
                                embedTile132Fun f ⟨9 + b.val, by have := b.isLt; omega⟩) := by
  decide +kernel

private theorem g132_icoEdge_props :
    ∀ e : Fin 30,
      let (f1, f2) := icoEdgeTiles e
      let (p1, p2) := icoEdgeBridgeVerts e
      f1 ≠ f2 ∧ g132AdjBool p1 p2 = true ∧
      tileOfVert p1 = f1 ∧ tileOfVert p2 = f2 := by
  decide +kernel

private theorem t6_noncore_adj_bridge :
    ∀ (j : Fin 6) (w : Fin 12),
      t6AdjBool ⟨6 + j.val, by have := j.isLt; omega⟩ w = true →
      t6IsCore w = false →
      ∃ b : Fin 3, j.val = 3 + b.val ∧ w.val = 2 * b.val + 1 := by
  decide +kernel

/-- Complete structural verification of `G132`'s `20` `T_6` tiles and `30` icosahedral bridges:
1. `embedTile132Fun f` preserves `t6NextNbr ↦ rotNext132` on all interior vertices `6..11`;
2. `embedTile132Fun f (6 + j) = 12 + 6*f + j` (bijection onto `{12..131}`);
3. Every edge of `G132` is EITHER an intra-tile core edge inside some tile `f` OR one of the 30
   inter-tile bridge edges `icoEdgeBridgeVerts e`;
4. Every icosahedral edge `e` connects two distinct tiles `(f1, f2)` via adjacent vertices `(p1, p2)`. -/
theorem g132_tile_structure :
    (∀ (f : Fin 20) (j : Fin 6),
      (embedTile132Fun f ⟨6 + j.val, by have := j.isLt; omega⟩).val = 12 + 6 * f.val + j.val ∧
      (∀ w : Fin 12, t6AdjBool ⟨6 + j.val, by have := j.isLt; omega⟩ w = true →
        rotNext132 (embedTile132Fun f ⟨6 + j.val, by have := j.isLt; omega⟩) (embedTile132Fun f w) =
          embedTile132Fun f (t6NextNbr ⟨6 + j.val, by have := j.isLt; omega⟩ w))) ∧
    (∀ (u v : Fin 132), g132AdjBool u v = true →
      (∃ f : Fin 20, ∃ a b : Fin 12, t6IsCore a = true ∧ t6IsCore b = true ∧ t6AdjBool a b = true ∧
        embedTile132Fun f a = u ∧ embedTile132Fun f b = v) ∨
      (∃ e : Fin 30,
        (icoEdgeBridgeVerts e = (u, v) ∨ icoEdgeBridgeVerts e = (v, u)))) ∧
    (∀ e : Fin 30,
      let (f1, f2) := icoEdgeTiles e
      let (p1, p2) := icoEdgeBridgeVerts e
      f1 ≠ f2 ∧ g132AdjBool p1 p2 = true ∧
      tileOfVert p1 = f1 ∧ tileOfVert p2 = f2) := by
  refine ⟨fun f j => ⟨(g132_tile_int_props f j).1, (g132_tile_int_props f j).2.1⟩, ?_, g132_icoEdge_props⟩
  have hclassify_int : ∀ (u v : Fin 132), 12 ≤ u.val → g132AdjBool u v = true →
      (∃ f : Fin 20, ∃ a b : Fin 12, t6IsCore a = true ∧ t6IsCore b = true ∧ t6AdjBool a b = true ∧
        embedTile132Fun f a = u ∧ embedTile132Fun f b = v) ∨
      (∃ e : Fin 30, icoEdgeBridgeVerts e = (u, v) ∨ icoEdgeBridgeVerts e = (v, u)) := by
    intro u v hu12 hadj
    let f := tileOfVert u
    let j := localOfVert u
    have hu_eq : embedTile132Fun f ⟨6 + j.val, by have := j.isLt; omega⟩ = u := by
      apply Fin.ext
      rw [(g132_tile_int_props f j).1]
      dsimp only [f, j, tileOfVert, localOfVert]
      have hult := u.isLt; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [← hu_eq] at hadj
    obtain ⟨w, htw, hwv⟩ := (g132_tile_int_props f j).2.2 v hadj
    cases hcore : t6IsCore w with
    | true =>
      left
      refine ⟨f, ⟨6 + j.val, by have := j.isLt; omega⟩, w, ?_, hcore, htw, hu_eq, hwv⟩
      unfold t6IsCore; simp
    | false =>
      right
      obtain ⟨b, hjb, hwb⟩ := t6_noncore_adj_bridge j w htw hcore
      obtain ⟨e, he⟩ := g132_bridge_mid_corresp f b
      have ha_eq : (⟨6 + j.val, by have := j.isLt; omega⟩ : Fin 12) = ⟨9 + b.val, by have := b.isLt; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hw_eq : w = ⟨2 * b.val + 1, by have := b.isLt; omega⟩ := Fin.ext hwb
      rw [← ha_eq, hu_eq, ← hw_eq, hwv] at he
      exact ⟨e, he⟩
  intro u v hadj
  by_cases hu : 12 ≤ u.val
  · exact hclassify_int u v hu hadj
  · by_cases hv : 12 ≤ v.val
    · have hadj_sym : g132AdjBool v u = true := SimpleGraph.Adj.symm (G := G132) hadj
      rcases hclassify_int v u hv hadj_sym with ⟨f, a, b, ha, hb, hab, h1, h2⟩ | ⟨e, he⟩
      · left
        have htsym : t6AdjBool b a = true := SimpleGraph.Adj.symm (G := T6Graph) hab
        exact ⟨f, b, a, hb, ha, htsym, h2, h1⟩
      · right
        exact ⟨e, he.symm⟩
    · exfalso
      have hno := g132_no_hub_edge ⟨u.val, by omega⟩ ⟨v.val, by omega⟩
      have hu' : (⟨u.val, by omega⟩ : Fin 132) = u := Fin.ext rfl
      have hv' : (⟨v.val, by omega⟩ : Fin 132) = v := Fin.ext rfl
      rw [hu', hv', hadj] at hno
      cases hno

/-- Exact incidence between tile `f` and its 3 icosahedral edges `e`: the 3 bridge slots `0, 1, 2`
of tile `f` correspond bijectively to the 3 icosahedral edges incident to `f`. -/
theorem g132_tile_bridge_edge_corresp :
    ∀ (f : Fin 20) (b : Fin 3),
      ∃ e : Fin 30,
        let (hA, hB) := SimpleGraph.Icosahedron.endpoints e
        let (f1, f2) := icoEdgeTiles e
        (f1 = f ∨ f2 = f) ∧
        (hA.val = (embedTile132Fun f ⟨2 * b.val, by have := b.isLt; omega⟩).val ∨
         hB.val = (embedTile132Fun f ⟨2 * b.val, by have := b.isLt; omega⟩).val) ∧
        (hA.val = (embedTile132Fun f ⟨(2 * b.val + 2) % 6, by have := Nat.mod_lt (2 * b.val + 2) (by omega : 0 < 6); omega⟩).val ∨
         hB.val = (embedTile132Fun f ⟨(2 * b.val + 2) % 6, by have := Nat.mod_lt (2 * b.val + 2) (by omega : 0 < 6); omega⟩).val) ∧
        ((icoEdgeBridgeVerts e).1 = embedTile132Fun f ⟨9 + b.val, by have := b.isLt; omega⟩ ∨
         (icoEdgeBridgeVerts e).2 = embedTile132Fun f ⟨9 + b.val, by have := b.isLt; omega⟩) := by
  decide +kernel

/-! ### 2.2 Tile-Bridge Graph `B(D)`: Connected and Acyclic (a Finite Tree!) -/

/-- The set of `T_6` tiles of `G132` hit by the disk interior `D.I`. -/
def diskTiles {r : ℕ} (D : G132Deg14Disk r) : Finset (Fin 20) :=
  Finset.univ.filter fun f => ∃ j : Fin 6, embedTile132Fun f ⟨6 + j.val, by have := j.isLt; omega⟩ ∈ D.I

/-- Active bridge edges of `D`: two tiles `f1, f2` are adjacent in `diskBridgeGraph D` iff they
share an icosahedral edge `e : Fin 30` whose **two** bridge interior vertices `(p1, p2)` are BOTH
in `D.I`. -/
def diskBridgeAdj {r : ℕ} (D : G132Deg14Disk r) (f1 f2 : Fin 20) : Prop :=
  ∃ e : Fin 30,
    (icoEdgeTiles e = (f1, f2) ∨ icoEdgeTiles e = (f2, f1)) ∧
    (icoEdgeBridgeVerts e).1 ∈ D.I ∧ (icoEdgeBridgeVerts e).2 ∈ D.I

def diskBridgeGraph {r : ℕ} (D : G132Deg14Disk r) : SimpleGraph (Fin 20) where
  Adj := diskBridgeAdj D
  symm := ⟨fun _ _ h => by
    rcases h with ⟨e, h1 | h2, hp1, hp2⟩
    · exact ⟨e, Or.inr h1, hp1, hp2⟩
    · exact ⟨e, Or.inl h2, hp1, hp2⟩⟩
  loopless := ⟨fun f ⟨e, h, _, _⟩ => by
    have hne : (icoEdgeTiles e).1 ≠ (icoEdgeTiles e).2 := (g132_tile_structure.2.2 e).1
    rcases h with h1 | h2
    · exact hne ((congrArg Prod.fst h1).trans (congrArg Prod.snd h1).symm)
    · exact hne ((congrArg Prod.fst h2).trans (congrArg Prod.snd h2).symm)⟩

instance diskBridgeGraph_decidableRel {r : ℕ} (D : G132Deg14Disk r) :
    DecidableRel (diskBridgeGraph D).Adj := fun f1 f2 => by
  change Decidable (diskBridgeAdj D f1 f2)
  unfold diskBridgeAdj
  infer_instance

theorem diskTiles_nonempty {r : ℕ} (D : G132Deg14Disk r) : (diskTiles D).Nonempty := by
  obtain ⟨v, hv⟩ := D.nonempty
  have hv12 := D.hub_avoid hv
  refine ⟨tileOfVert v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, localOfVert v, ?_⟩⟩
  have heq : embedTile132Fun (tileOfVert v) ⟨6 + (localOfVert v).val, by have := (localOfVert v).isLt; omega⟩ = v := by
    apply Fin.ext
    rw [(g132_tile_structure.1 (tileOfVert v) (localOfVert v)).1]
    dsimp only [tileOfVert, localOfVert]
    have hvlt := v.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rwa [heq]

theorem diskBridgeAdj_mem_tiles {r : ℕ} (D : G132Deg14Disk r) {f1 f2 : Fin 20}
    (h : (diskBridgeGraph D).Adj f1 f2) : f1 ∈ diskTiles D ∧ f2 ∈ diskTiles D := by
  obtain ⟨e, he, hp1, hp2⟩ := h
  have hst := g132_tile_structure.2.2 e
  have hmem : ∀ p : Fin 132, p ∈ D.I → tileOfVert p ∈ diskTiles D := by
    intro p hp
    have hp12 := D.hub_avoid hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, localOfVert p, ?_⟩
    have heq : embedTile132Fun (tileOfVert p) ⟨6 + (localOfVert p).val, by have := (localOfVert p).isLt; omega⟩ = p := by
      apply Fin.ext
      rw [(g132_tile_structure.1 (tileOfVert p) (localOfVert p)).1]
      dsimp only [tileOfVert, localOfVert]
      have hplt := p.isLt; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rwa [heq]
  have ht1 : tileOfVert (icoEdgeBridgeVerts e).1 = (icoEdgeTiles e).1 := hst.2.2.1
  have ht2 : tileOfVert (icoEdgeBridgeVerts e).2 = (icoEdgeTiles e).2 := hst.2.2.2
  have hf1 : (icoEdgeTiles e).1 ∈ diskTiles D := by rw [← ht1]; exact hmem _ hp1
  have hf2 : (icoEdgeTiles e).2 ∈ diskTiles D := by rw [← ht2]; exact hmem _ hp2
  rcases he with h1 | h2
  · rw [h1] at hf1 hf2; exact ⟨hf1, hf2⟩
  · rw [h2] at hf1 hf2; exact ⟨hf2, hf1⟩

/-- Every pair of tiles in `diskTiles D` is connected in `diskBridgeGraph D`. -/
theorem diskBridgeGraph_connected {r : ℕ} (D : G132Deg14Disk r)
    {f1 f2 : Fin 20} (hf1 : f1 ∈ diskTiles D) (hf2 : f2 ∈ diskTiles D) :
    (diskBridgeGraph D).Reachable f1 f2 := by
  obtain ⟨j1, hj1⟩ := (Finset.mem_filter.mp hf1).2
  obtain ⟨j2, hj2⟩ := (Finset.mem_filter.mp hf2).2
  let v1 := embedTile132Fun f1 ⟨6 + j1.val, by have := j1.isLt; omega⟩
  let v2 := embedTile132Fun f2 ⟨6 + j2.val, by have := j2.isLt; omega⟩
  obtain ⟨p, hp⟩ := D.interior_connected hj1 hj2
  have htf : ∀ (f : Fin 20) (j : Fin 6),
      tileOfVert (embedTile132Fun f ⟨6 + j.val, by have := j.isLt; omega⟩) = f := by
    intro f j
    apply Fin.ext; dsimp only [tileOfVert]
    rw [(g132_tile_structure.1 f j).1]
    have hf := f.isLt; have hj := j.isLt
    have hdiv : (12 + 6 * f.val + j.val - 12) / 6 = f.val := by omega
    rw [hdiv, Nat.mod_eq_of_lt hf]
  suffices hwalk : ∀ {a b : Fin 132} (w : G132.Walk a b),
      (∀ x ∈ w.support, x ∈ D.I) → (diskBridgeGraph D).Reachable (tileOfVert a) (tileOfVert b) by
    have h := hwalk p hp
    rwa [htf f1 j1, htf f2 j2] at h
  intro a b w
  induction w with
  | nil => intro _; rfl
  | @cons a b c hab w ih =>
    intro hmem
    have ha : a ∈ D.I := hmem a (by simp)
    have hb : b ∈ D.I := hmem b (by simp)
    have hstep : (diskBridgeGraph D).Reachable (tileOfVert a) (tileOfVert b) := by
      rcases g132_tile_structure.2.1 a b hab with ⟨f, x, y, _, _, _, rfl, rfl⟩ | ⟨e, he⟩
      · have hx6 : 6 ≤ x.val := by
          have ha12 := D.hub_avoid ha
          have hcheck : ∀ (f : Fin 20) (z : Fin 12), t6IsCore z = true → 12 ≤ (embedTile132Fun f z).val → 6 ≤ z.val := by
            decide +kernel
          exact hcheck f x (by assumption) ha12
        have hy6 : 6 ≤ y.val := by
          have hb12 := D.hub_avoid hb
          have hcheck : ∀ (f : Fin 20) (z : Fin 12), t6IsCore z = true → 12 ≤ (embedTile132Fun f z).val → 6 ≤ z.val := by
            decide +kernel
          exact hcheck f y (by assumption) hb12
        have htx : tileOfVert (embedTile132Fun f x) = f := by
          have hxj : x = ⟨6 + (x.val - 6), by have := x.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hxj]; exact htf f ⟨x.val - 6, by have := x.isLt; omega⟩
        have hty : tileOfVert (embedTile132Fun f y) = f := by
          have hyj : y = ⟨6 + (y.val - 6), by have := y.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hyj]; exact htf f ⟨y.val - 6, by have := y.isLt; omega⟩
        rw [htx, hty]
      · have hst := g132_tile_structure.2.2 e
        rcases he with he1 | he2
        · have hp1 : (icoEdgeBridgeVerts e).1 = a := congrArg Prod.fst he1
          have hp2 : (icoEdgeBridgeVerts e).2 = b := congrArg Prod.snd he1
          have hta : tileOfVert a = (icoEdgeTiles e).1 := by rw [← hp1]; exact hst.2.2.1
          have htb : tileOfVert b = (icoEdgeTiles e).2 := by rw [← hp2]; exact hst.2.2.2
          rw [hta, htb]
          exact SimpleGraph.Adj.reachable ⟨e, Or.inl rfl, hp1 ▸ ha, hp2 ▸ hb⟩
        · have hp1 : (icoEdgeBridgeVerts e).1 = b := congrArg Prod.fst he2
          have hp2 : (icoEdgeBridgeVerts e).2 = a := congrArg Prod.snd he2
          have hta : tileOfVert a = (icoEdgeTiles e).2 := by rw [← hp2]; exact hst.2.2.2
          have htb : tileOfVert b = (icoEdgeTiles e).1 := by rw [← hp1]; exact hst.2.2.1
          rw [hta, htb]
          exact SimpleGraph.Adj.reachable ⟨e, Or.inr rfl, hp1 ▸ hb, hp2 ▸ ha⟩
    exact hstep.trans (ih (fun x hx => hmem x (by simp [hx])))

/-- Tile interior bitmask `m_f : Fin 64` of `D.I` inside tile `f : Fin 20`. -/
def tileSliceMask {r : ℕ} (D : G132Deg14Disk r) (f : Fin 20) : Fin 64 :=
  ⟨(List.finRange 6).foldl (fun acc j =>
    if embedTile132Fun f ⟨6 + j.val, by have := j.isLt; omega⟩ ∈ D.I then acc + (1 <<< j.val) else acc) 0,
    by
      have hle : ∀ (l : List (Fin 6)) (acc : ℕ), l.Nodup →
          l.foldl (fun a j => if embedTile132Fun f ⟨6 + j.val, by have := j.isLt; omega⟩ ∈ D.I then a + (1 <<< j.val) else a) acc ≤
            acc + (l.map (fun j : Fin 6 => 1 <<< j.val)).sum := by
        intro l
        induction l with
        | nil => intro acc _; simp
        | cons hd tl ih =>
          intro acc hnd
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          by_cases hmem : embedTile132Fun f ⟨6 + hd.val, by have := hd.isLt; omega⟩ ∈ D.I
          · simp only [hmem, ↓reduceIte]
            exact (ih (acc + (1 <<< hd.val)) (List.nodup_cons.mp hnd).2).trans (by rw [Nat.add_assoc])
          · simp only [hmem, ↓reduceIte]
            exact (ih acc (List.nodup_cons.mp hnd).2).trans (Nat.add_le_add_left (Nat.le_add_left _ _) _)
      have hsum : ((List.finRange 6).map (fun j : Fin 6 => 1 <<< j.val)).sum = 63 := by decide +kernel
      have h := hle (List.finRange 6) 0 (List.nodup_finRange 6)
      omega⟩

private theorem hasBit_tileSliceMask {r : ℕ} (D : G132Deg14Disk r) (f : Fin 20) (j : Fin 6) :
    hasBit (tileSliceMask D f).val j.val =
      decide (embedTile132Fun f ⟨6 + j.val, by have := j.isLt; omega⟩ ∈ D.I) := by
  -- Evaluate the 6-element foldl directly via cases on the 6 Booleans!
  let b (i : Fin 6) : Bool := decide (embedTile132Fun f ⟨6 + i.val, by have := i.isLt; omega⟩ ∈ D.I)
  have hite : ∀ (i : Fin 6) (acc : ℕ),
      (if embedTile132Fun f ⟨6 + i.val, by have := i.isLt; omega⟩ ∈ D.I then acc + (1 <<< i.val) else acc) =
      (if b i = true then acc + (1 <<< i.val) else acc) := fun i acc => by
    dsimp only [b]
    by_cases h : embedTile132Fun f ⟨6 + i.val, by have := i.isLt; omega⟩ ∈ D.I <;> simp [h]
  have hval : (tileSliceMask D f).val =
      (if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0) +
      (if b 3 then 8 else 0) + (if b 4 then 16 else 0) + (if b 5 then 32 else 0) := by
    change ([0, 1, 2, 3, 4, 5] : List (Fin 6)).foldl
      (fun acc i => if embedTile132Fun f ⟨6 + i.val, by have := i.isLt; omega⟩ ∈ D.I then acc + (1 <<< i.val) else acc) 0 = _
    simp only [List.foldl_cons, List.foldl_nil, hite]
    change (if b 5 = true then (if b 4 = true then (if b 3 = true then (if b 2 = true then
      (if b 1 = true then (if b 0 = true then 0 + 1 else 0) + 2 else (if b 0 = true then 0 + 1 else 0)) + 4
      else (if b 1 = true then (if b 0 = true then 0 + 1 else 0) + 2 else (if b 0 = true then 0 + 1 else 0))) + 8
      else (if b 2 = true then (if b 1 = true then (if b 0 = true then 0 + 1 else 0) + 2 else (if b 0 = true then 0 + 1 else 0)) + 4
      else (if b 1 = true then (if b 0 = true then 0 + 1 else 0) + 2 else (if b 0 = true then 0 + 1 else 0)))) + 16
      else (if b 3 = true then (if b 2 = true then (if b 1 = true then (if b 0 = true then 0 + 1 else 0) + 2 else (if b 0 = true then 0 + 1 else 0)) + 4
      else (if b 1 = true then (if b 0 = true then 0 + 1 else 0) + 2 else (if b 0 = true then 0 + 1 else 0))) + 8
      else (if b 2 = true then (if b 1 = true then (if b 0 = true then 0 + 1 else 0) + 2 else (if b 0 = true then 0 + 1 else 0)) + 4
      else (if b 1 = true then (if b 0 = true then 0 + 1 else 0) + 2 else (if b 0 = true then 0 + 1 else 0))))) + 32
      else (if b 4 = true then (if b 3 = true then (if b 2 = true then (if b 1 = true then (if b 0 = true then 0 + 1 else 0) + 2 else (if b 0 = true then 0 + 1 else 0)) + 4
      else (if b 1 = true then (if b 0 = true then 0 + 1 else 0) + 2 else (if b 0 = true then 0 + 1 else 0))) + 8
      else (if b 2 = true then (if b 1 = true then (if b 0 = true then 0 + 1 else 0) + 2 else (if b 0 = true then 0 + 1 else 0)) + 4
      else (if b 1 = true then (if b 0 = true then 0 + 1 else 0) + 2 else (if b 0 = true then 0 + 1 else 0)))) + 16
      else (if b 3 = true then (if b 2 = true then (if b 1 = true then (if b 0 = true then 0 + 1 else 0) + 2 else (if b 0 = true then 0 + 1 else 0)) + 4
      else (if b 1 = true then (if b 0 = true then 0 + 1 else 0) + 2 else (if b 0 = true then 0 + 1 else 0))) + 8
      else (if b 2 = true then (if b 1 = true then (if b 0 = true then 0 + 1 else 0) + 2 else (if b 0 = true then 0 + 1 else 0)) + 4
      else (if b 1 = true then (if b 0 = true then 0 + 1 else 0) + 2 else (if b 0 = true then 0 + 1 else 0)))))) = _
    cases b 0 <;> cases b 1 <;> cases b 2 <;> cases b 3 <;> cases b 4 <;> cases b 5 <;> rfl
  have hbit : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (j : Fin 6),
      hasBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
              (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) j.val =
        match j.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5 := by
    decide +kernel
  rw [hval, hbit (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) j]
  fin_cases j <;> rfl

/-- Every tile's slice mask `tileSliceMask D f` is connected in `T_6[{6..11}]`! -/
theorem disk_tileSlice_connected {r : ℕ} (D : G132Deg14Disk r) (f : Fin 20) :
    t6SliceConnectedBool (tileSliceMask D f) = true := by
  -- Define external bridge mask ext : Fin 8 of tile f.
  let e0 : Bool := decide (embedTile132Fun f 1 ∈ D.I)
  let e1 : Bool := decide (embedTile132Fun f 3 ∈ D.I)
  let e2 : Bool := decide (embedTile132Fun f 5 ∈ D.I)
  let ext : Fin 8 := ⟨(if e0 then 1 else 0) + (if e1 then 2 else 0) + (if e2 then 4 else 0), by split_ifs <;> omega⟩
  have hInI : ∀ w : Fin 12, t6InI (tileSliceMask D f) ext w = decide (embedTile132Fun f w ∈ D.I) := by
    intro w
    have hhub : ∀ h : Fin 12, (h = 0 ∨ h = 2 ∨ h = 4) → embedTile132Fun f h ∉ D.I := by
      intro h hh hmem
      have h12 := D.hub_avoid hmem
      have hlt : ∀ (f : Fin 20) (h : Fin 12), (h = 0 ∨ h = 2 ∨ h = 4) → (embedTile132Fun f h).val < 12 := by
        decide +kernel
      have := hlt f h hh; omega
    fin_cases w
    · exact (decide_eq_false (hhub 0 (Or.inl rfl))).symm
    · change hasBit ext.val 0 = e0; dsimp only [ext]; cases e0 <;> cases e1 <;> cases e2 <;> decide
    · exact (decide_eq_false (hhub 2 (Or.inr (Or.inl rfl)))).symm
    · change hasBit ext.val 1 = e1; dsimp only [ext]; cases e0 <;> cases e1 <;> cases e2 <;> decide
    · exact (decide_eq_false (hhub 4 (Or.inr (Or.inr rfl)))).symm
    · change hasBit ext.val 2 = e2; dsimp only [ext]; cases e0 <;> cases e1 <;> cases e2 <;> decide
    · exact hasBit_tileSliceMask D f 0
    · exact hasBit_tileSliceMask D f 1
    · exact hasBit_tileSliceMask D f 2
    · exact hasBit_tileSliceMask D f 3
    · exact hasBit_tileSliceMask D f 4
    · exact hasBit_tileSliceMask D f 5
  apply t6_slice_connected (tileSliceMask D f) ext
  intro j hj_false
  have hj_out : embedTile132Fun f ⟨6 + j.val, by have := j.isLt; omega⟩ ∉ D.I := by
    rw [hasBit_tileSliceMask, decide_eq_false_iff_not] at hj_false
    exact hj_false
  obtain ⟨⟨w0, hadj0, hw0_out⟩, huniq_trans⟩ := D.no_local_pinch hj_out
  let u12 : Fin 12 := ⟨6 + j.val, by have := j.isLt; omega⟩
  let u132 := embedTile132Fun f u12
  let arr := t6CyclicNbrs.getD u12.val #[]
  -- Every interior vertex of T_6 has arr.size = 5, and arr[i] are its 5 G132 neighbors in R132.next order!
  have harr_props :
      arr.size = 5 ∧
      (∀ i : Fin 5, t6AdjBool u12 (arr.getD i.val 0) = true ∧
        t6NextNbr u12 (arr.getD i.val 0) = arr.getD ((i.val + 1) % 5) 0) ∧
      (∀ x : Fin 132, G132.Adj u132 x → ∃ i : Fin 5, embedTile132Fun f (arr.getD i.val 0) = x) ∧
      (∀ i1 i2 : Fin 5, embedTile132Fun f (arr.getD i1.val 0) = embedTile132Fun f (arr.getD i2.val 0) → i1 = i2) := by
    have hall_check : ∀ (f' : Fin 20) (j' : Fin 6),
        let u' : Fin 12 := ⟨6 + j'.val, by have := j'.isLt; omega⟩
        let a' := t6CyclicNbrs.getD u'.val #[]
        a'.size = 5 ∧
        (∀ i : Fin 5, t6AdjBool u' (a'.getD i.val 0) = true ∧
          t6NextNbr u' (a'.getD i.val 0) = a'.getD ((i.val + 1) % 5) 0) ∧
        (∀ x : Fin 132, g132AdjBool (embedTile132Fun f' u') x = true →
          ∃ i : Fin 5, embedTile132Fun f' (a'.getD i.val 0) = x) ∧
        (∀ i1 i2 : Fin 5, embedTile132Fun f' (a'.getD i1.val 0) = embedTile132Fun f' (a'.getD i2.val 0) → i1 = i2) := by
      decide +kernel
    exact hall_check f j
  obtain ⟨hsz, hadj_arr, hsurj_arr, hinj_arr⟩ := harr_props
  unfold t6NoPinchAt
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  change ((List.range arr.size).any fun i => !t6InI (tileSliceMask D f) ext (arr.getD i 0)) = true ∧
    (List.range arr.size).countP (fun i =>
      t6InI (tileSliceMask D f) ext (arr.getD i 0) &&
      !t6InI (tileSliceMask D f) ext (arr.getD ((i + 1) % arr.size) 0)) ≤ 1
  rw [hsz]
  constructor
  · obtain ⟨i0, hi0⟩ := hsurj_arr w0 hadj0
    rw [List.any_eq_true]
    refine ⟨i0.val, List.mem_range.mpr i0.isLt, ?_⟩
    rw [hInI, hi0]
    simp [hw0_out]
  · -- Any two transition indices i1, i2 ∈ Fin 5 must be equal by huniq_trans!
    have htrans_uniq : ∀ i1 i2 : Fin 5,
        (t6InI (tileSliceMask D f) ext (arr.getD i1.val 0) &&
         !t6InI (tileSliceMask D f) ext (arr.getD ((i1.val + 1) % 5) 0)) = true →
        (t6InI (tileSliceMask D f) ext (arr.getD i2.val 0) &&
         !t6InI (tileSliceMask D f) ext (arr.getD ((i2.val + 1) % 5) 0)) = true →
        i1 = i2 := by
      intro i1 i2 ht1 ht2
      simp only [Bool.and_eq_true, Bool.not_eq_true', hInI, decide_eq_true_eq, decide_eq_false_iff_not] at ht1 ht2
      have hadj1 : G132.Adj u132 (embedTile132Fun f (arr.getD i1.val 0)) :=
        (G132_tile_embed f).2.1 u12 (arr.getD i1.val 0) (hadj_arr i1).1
      have hadj2 : G132.Adj u132 (embedTile132Fun f (arr.getD i2.val 0)) :=
        (G132_tile_embed f).2.1 u12 (arr.getD i2.val 0) (hadj_arr i2).1
      let d1 : G132.Dart := ⟨(u132, embedTile132Fun f (arr.getD i1.val 0)), hadj1⟩
      let d2 : G132.Dart := ⟨(u132, embedTile132Fun f (arr.getD i2.val 0)), hadj2⟩
      have hn1 : (R132.next d1).snd = embedTile132Fun f (arr.getD ((i1.val + 1) % 5) 0) := by
        change rotNext132 (embedTile132Fun f u12) (embedTile132Fun f (arr.getD i1.val 0)) = _
        rw [(g132_tile_structure.1 f j).2 (arr.getD i1.val 0) (hadj_arr i1).1, (hadj_arr i1).2]
      have hn2 : (R132.next d2).snd = embedTile132Fun f (arr.getD ((i2.val + 1) % 5) 0) := by
        change rotNext132 (embedTile132Fun f u12) (embedTile132Fun f (arr.getD i2.val 0)) = _
        rw [(g132_tile_structure.1 f j).2 (arr.getD i2.val 0) (hadj_arr i2).1, (hadj_arr i2).2]
      have hd_eq := huniq_trans d1 d2 rfl rfl ht1.1 (hn1 ▸ ht1.2) ht2.1 (hn2 ▸ ht2.2)
      exact hinj_arr i1 i2 (congrArg (fun d : G132.Dart => d.snd) hd_eq)
    -- If at most one index in Fin 5 satisfies P, countP over List.range 5 is ≤ 1!
    let P (k : ℕ) : Bool :=
      t6InI (tileSliceMask D f) ext (arr.getD k 0) &&
      !t6InI (tileSliceMask D f) ext (arr.getD ((k + 1) % 5) 0)
    have hcount_le : ∀ (p0 p1 p2 p3 p4 : Bool),
        (∀ i1 i2 : Fin 5,
          (match i1.val with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | _ => p4) = true →
          (match i2.val with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | _ => p4) = true →
          i1 = i2) →
        ([p0, p1, p2, p3, p4].countP id) ≤ 1 := by
      decide +kernel
    have hmap : (List.range 5).countP P = ([P 0, P 1, P 2, P 3, P 4].countP id) := by
      change ([0, 1, 2, 3, 4].countP P) = _
      simp only [List.countP_cons, List.countP_nil, id_eq]
    rw [hmap]
    apply hcount_le (P 0) (P 1) (P 2) (P 3) (P 4)
    intro i1 i2 h1 h2
    apply htrans_uniq i1 i2
    · fin_cases i1 <;> exact h1
    · fin_cases i2 <;> exact h2

private theorem embedTile132_hub_lt :
    ∀ (f : Fin 20) (b : Fin 3),
      (embedTile132Fun f ⟨2 * b.val, by have := b.isLt; omega⟩).val < 12 := by
  decide +kernel

private theorem embedTile132_hub_next_lt :
    ∀ (f : Fin 20) (b : Fin 3),
      (embedTile132Fun f ⟨(2 * b.val + 2) % 6, by have := Nat.mod_lt (2 * b.val + 2) (by omega : 0 < 6); omega⟩).val < 12 := by
  decide +kernel

private theorem embedTile132_hub_ne :
    ∀ (f : Fin 20) (b : Fin 3),
      (embedTile132Fun f ⟨2 * b.val, by have := b.isLt; omega⟩).val ≠
      (embedTile132Fun f ⟨(2 * b.val + 2) % 6, by have := Nat.mod_lt (2 * b.val + 2) (by omega : 0 < 6); omega⟩).val := by
  decide +kernel

private theorem g132_bridge_core_hub :
    ∀ e : Fin 30,
      let f1 := (icoEdgeTiles e).1
      let f2 := (icoEdgeTiles e).2
      let hA := (SimpleGraph.Icosahedron.endpoints e).1
      let hB := (SimpleGraph.Icosahedron.endpoints e).2
      let a1 : Fin 12 := ⟨9 + (tileBridgeSlot f1 hA hB).val, by have := (tileBridgeSlot f1 hA hB).isLt; omega⟩
      let a2 : Fin 12 := ⟨9 + (tileBridgeSlot f2 hA hB).val, by have := (tileBridgeSlot f2 hA hB).isLt; omega⟩
      (∃ b : Fin 12, t6IsCore a1 = true ∧ t6IsCore b = true ∧ t6AdjBool a1 b = true ∧
        embedTile132Fun f1 a1 = (icoEdgeBridgeVerts e).1 ∧
        embedTile132Fun f1 b = ⟨hA.val, by omega⟩) ∧
      (∃ b : Fin 12, t6IsCore a2 = true ∧ t6IsCore b = true ∧ t6AdjBool a2 b = true ∧
        embedTile132Fun f2 a2 = (icoEdgeBridgeVerts e).2 ∧
        embedTile132Fun f2 b = ⟨hA.val, by omega⟩) := by
  decide +kernel

/-- **No Dual Cycle Theorem (`diskBridgeGraph_no_dual_cycle`)**: there is NO nonzero even-degree
edge indicator `ψ : Fin 30 → ZMod 2` supported on active bridges of `D` (`ψ e = 1 → (p1 ∈ D.I ∧ p2 ∈ D.I)`). -/
theorem diskBridgeGraph_no_dual_cycle {r : ℕ} (D : G132Deg14Disk r)
    (ψ : Fin 30 → ZMod 2)
    (hcyc : ∀ f : Fin 20, icoDualIncidence ψ f = 0)
    (hsupp : ∀ e : Fin 30, ψ e ≠ 0 →
      (icoEdgeBridgeVerts e).1 ∈ D.I ∧ (icoEdgeBridgeVerts e).2 ∈ D.I) :
    ∀ e : Fin 30, ψ e = 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨e0, he0⟩ := hall
  let S := icoHubPotential ψ
  obtain ⟨hcov, h0, h1, hS0, hS1⟩ := G132_dual_cycle_separates_hubs ψ hcyc ⟨e0, he0⟩
  -- Extend S : Fin 12 → ZMod 2 to S_ext : Fin 132 → ZMod 2 on V(G132) \ D.I using Lemma B (t6Side)!
  let tileColor (f : Fin 20) (x : Fin 12) : ZMod 2 :=
    let hA : Fin 12 := ⟨(embedTile132Fun f 0).val, embedTile132_hub_lt f 0⟩
    let hB : Fin 12 := ⟨(embedTile132Fun f 2).val, embedTile132_hub_lt f 1⟩
    let hC : Fin 12 := ⟨(embedTile132Fun f 4).val, embedTile132_hub_lt f 2⟩
    if S hA = S hB ∧ S hB = S hC then S hA
    else if S hB = S hC then
      if t6Side (tileSliceMask D f) 0 x then S hA else S hB
    else if S hA = S hC then
      if t6Side (tileSliceMask D f) 1 x then S hB else S hA
    else
      if t6Side (tileSliceMask D f) 2 x then S hC else S hA
  let S_ext (v : Fin 132) : ZMod 2 :=
    if h : v.val < 12 then S ⟨v.val, h⟩
    else tileColor (tileOfVert v) ⟨6 + (localOfVert v).val, by have := (localOfVert v).isLt; omega⟩
  -- Key helper: for every tile f and every core vertex x of T_6 with embedTile132Fun f x ∉ D.I,
  -- S_ext (embedTile132Fun f x) = tileColor f x AND tileColor f is constant on core edges avoiding D.I!
  have htile_sep : ∀ (f : Fin 20),
      (∀ x : Fin 12, t6IsCore x = true → embedTile132Fun f x ∉ D.I →
        S_ext (embedTile132Fun f x) = tileColor f x) ∧
      (∀ x y : Fin 12, t6IsCore x = true → t6IsCore y = true →
        embedTile132Fun f x ∉ D.I → embedTile132Fun f y ∉ D.I →
        t6AdjBool x y = true → tileColor f x = tileColor f y) := by
    intro f
    have hltA : (embedTile132Fun f 0).val < 12 := embedTile132_hub_lt f 0
    have hltB : (embedTile132Fun f 2).val < 12 := embedTile132_hub_lt f 1
    have hltC : (embedTile132Fun f 4).val < 12 := embedTile132_hub_lt f 2
    let hA : Fin 12 := ⟨(embedTile132Fun f 0).val, hltA⟩
    let hB : Fin 12 := ⟨(embedTile132Fun f 2).val, hltB⟩
    let hC : Fin 12 := ⟨(embedTile132Fun f 4).val, hltC⟩
    -- Helper: if two hubs of tile f have different S values, the bridge vertex between them is in D.I!
    have hbridge_in_I : ∀ b : Fin 3,
        S ⟨(embedTile132Fun f ⟨2 * b.val, by have := b.isLt; omega⟩).val, embedTile132_hub_lt f b⟩ ≠
        S ⟨(embedTile132Fun f ⟨(2 * b.val + 2) % 6, by have := Nat.mod_lt (2 * b.val + 2) (by omega : 0 < 6); omega⟩).val,
          embedTile132_hub_next_lt f b⟩ →
        hasBit (tileSliceMask D f).val (3 + b.val) = true := by
      intro b hne
      obtain ⟨e, _, h1, h2, hp⟩ := g132_tile_bridge_edge_corresp f b
      have hcov_e := hcov e
      have hpsi_ne : ψ e ≠ 0 := by
        rw [hcov_e]
        unfold icoCoboundary
        have hep : (SimpleGraph.Icosahedron.endpoints e).1.val = (embedTile132Fun f ⟨2 * b.val, by have := b.isLt; omega⟩).val ∧
                   (SimpleGraph.Icosahedron.endpoints e).2.val = (embedTile132Fun f ⟨(2 * b.val + 2) % 6, by have := Nat.mod_lt (2 * b.val + 2) (by omega : 0 < 6); omega⟩).val ∨
                   (SimpleGraph.Icosahedron.endpoints e).1.val = (embedTile132Fun f ⟨(2 * b.val + 2) % 6, by have := Nat.mod_lt (2 * b.val + 2) (by omega : 0 < 6); omega⟩).val ∧
                   (SimpleGraph.Icosahedron.endpoints e).2.val = (embedTile132Fun f ⟨2 * b.val, by have := b.isLt; omega⟩).val := by
          have hne_hub := embedTile132_hub_ne f b
          rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
          · exfalso; exact hne_hub (h1a.symm.trans h2a)
          · left; exact ⟨h1a, h2b⟩
          · right; exact ⟨h2a, h1b⟩
          · exfalso; exact hne_hub (h1b.symm.trans h2b)
        intro hzero
        change S (SimpleGraph.Icosahedron.endpoints e).1 + S (SimpleGraph.Icosahedron.endpoints e).2 = 0 at hzero
        apply hne
        rcases hep with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have heq1 : (SimpleGraph.Icosahedron.endpoints e).1 =
              ⟨(embedTile132Fun f ⟨2 * b.val, by have := b.isLt; omega⟩).val, embedTile132_hub_lt f b⟩ := Fin.ext ha
          have heq2 : (SimpleGraph.Icosahedron.endpoints e).2 =
              ⟨(embedTile132Fun f ⟨(2 * b.val + 2) % 6, by have := Nat.mod_lt (2 * b.val + 2) (by omega : 0 < 6); omega⟩).val,
                embedTile132_hub_next_lt f b⟩ := Fin.ext hb
          rw [heq1, heq2] at hzero
          have : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
          exact this _ _ hzero
        · have heq1 : (SimpleGraph.Icosahedron.endpoints e).1 =
              ⟨(embedTile132Fun f ⟨(2 * b.val + 2) % 6, by have := Nat.mod_lt (2 * b.val + 2) (by omega : 0 < 6); omega⟩).val,
                embedTile132_hub_next_lt f b⟩ := Fin.ext ha
          have heq2 : (SimpleGraph.Icosahedron.endpoints e).2 =
              ⟨(embedTile132Fun f ⟨2 * b.val, by have := b.isLt; omega⟩).val, embedTile132_hub_lt f b⟩ := Fin.ext hb
          rw [heq1, heq2] at hzero
          have : ∀ x y : ZMod 2, y + x = 0 → x = y := by decide
          exact this _ _ hzero
      have hboth := hsupp e hpsi_ne
      have hmem : embedTile132Fun f ⟨6 + (3 + b.val), by have := b.isLt; omega⟩ ∈ D.I := by
        have hidx : (⟨6 + (3 + b.val), by have := b.isLt; omega⟩ : Fin 12) =
            ⟨9 + b.val, by have := b.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]
        rcases hp with hp1 | hp2
        · rw [← hp1]; exact hboth.1
        · rw [← hp2]; exact hboth.2
      have hb_eq := hasBit_tileSliceMask D f ⟨3 + b.val, by have := b.isLt; omega⟩
      rw [decide_eq_true hmem] at hb_eq
      exact hb_eq
    -- Helper for interior x = 6 + j: S_ext (embedTile132Fun f x) = tileColor f x!
    have hint_eq : ∀ j : Fin 6,
        S_ext (embedTile132Fun f ⟨6 + j.val, by have := j.isLt; omega⟩) =
        tileColor f ⟨6 + j.val, by have := j.isLt; omega⟩ := by
      intro j
      dsimp only [S_ext]
      have hval := (g132_tile_structure.1 f j).1
      have hge : ¬ (embedTile132Fun f ⟨6 + j.val, by have := j.isLt; omega⟩).val < 12 := by omega
      simp only [hge, ↓reduceDIte]
      have htf : tileOfVert (embedTile132Fun f ⟨6 + j.val, by have := j.isLt; omega⟩) = f := by
        apply Fin.ext; dsimp only [tileOfVert]; rw [hval]
        have hf := f.isLt; have hj := j.isLt
        rw [show (12 + 6 * f.val + j.val - 12) / 6 = f.val by omega, Nat.mod_eq_of_lt hf]
      have hlf : localOfVert (embedTile132Fun f ⟨6 + j.val, by have := j.isLt; omega⟩) = j := by
        apply Fin.ext; dsimp only [localOfVert]; rw [hval]
        have hj := j.isLt
        rw [show (12 + 6 * f.val + j.val - 12) % 6 = j.val by omega]
      rw [htf]
      congr 1
      apply Fin.ext; dsimp only; rw [hlf]
    -- Helper for hubs 0, 2, 4: S_ext (embedTile132Fun f (2*b)) = S h_{2b}!
    have hhub_eq : ∀ (b : Fin 3),
        S_ext (embedTile132Fun f ⟨2 * b.val, by have := b.isLt; omega⟩) =
        S ⟨(embedTile132Fun f ⟨2 * b.val, by have := b.isLt; omega⟩).val, embedTile132_hub_lt f b⟩ := fun b => by
      dsimp only [S_ext]
      simp only [embedTile132_hub_lt f b, ↓reduceDIte]
    -- Now split on the 4 cases of (S hA, S hB, S hC) in ZMod 2!
    by_cases hAll : S hA = S hB ∧ S hB = S hC
    · have htc : ∀ x : Fin 12, tileColor f x = S hA := fun x => by
        dsimp only [tileColor]
        split_ifs with h1
        · rfl
        · exact absurd hAll h1
      constructor
      · intro x hx _
        rw [htc x]
        fin_cases x
        · exact hhub_eq 0
        · simp [t6IsCore] at hx
        · exact (hhub_eq 1).trans hAll.1.symm
        · simp [t6IsCore] at hx
        · exact (hhub_eq 2).trans (hAll.1.trans hAll.2).symm
        · simp [t6IsCore] at hx
        · exact (hint_eq 0).trans (htc _)
        · exact (hint_eq 1).trans (htc _)
        · exact (hint_eq 2).trans (htc _)
        · exact (hint_eq 3).trans (htc _)
        · exact (hint_eq 4).trans (htc _)
        · exact (hint_eq 5).trans (htc _)
      · intro x y _ _ _ _ _; rw [htc x, htc y]
    · -- Exactly one hub is solo!
      have hconn := disk_tileSlice_connected D f
      have hnot_out : ∀ x : Fin 12, 6 ≤ x.val → embedTile132Fun f x ∉ D.I →
          hasBit (tileSliceMask D f).val (x.val - 6) = false := by
        intro x hx hout
        have hb := hasBit_tileSliceMask D f ⟨x.val - 6, by omega⟩
        have hxeq : (⟨6 + (x.val - 6), by omega⟩ : Fin 12) = x := Fin.ext (by dsimp only; omega)
        rw [hxeq, decide_eq_false hout] at hb
        exact hb
      by_cases hBC : S hB = S hC
      · -- Solo = 0 (hub A differs from B = C)!
        have hAB : S hA ≠ S hB := fun h => hAll ⟨h, hBC⟩
        have hCA : S hC ≠ S hA := fun h => hAB (h.symm.trans hBC.symm)
        have hb0 := hbridge_in_I 0 hAB
        have hb2 := hbridge_in_I 2 hCA
        have hsep := t6_slice_separates_hub (tileSliceMask D f) 0 hconn hb0 hb2
        have htc : ∀ x : Fin 12, tileColor f x = if t6Side (tileSliceMask D f) 0 x then S hA else S hB := fun x => by
          dsimp only [tileColor]
          rw [ite_eq_right_iff.mpr (fun h => absurd h hAll), ite_eq_left_iff.mpr (fun h => absurd hBC h)]
        constructor
        · intro x hx _
          fin_cases x
          · exact (hhub_eq 0).trans (by dsimp only; rw [htc]; have hs : t6Side (tileSliceMask D f) 0 ⟨0, by omega⟩ = true := hsep.1; rw [hs]; rfl)
          · simp [t6IsCore] at hx
          · exact (hhub_eq 1).trans (by dsimp only; rw [htc]; have hs : t6Side (tileSliceMask D f) 0 ⟨2, by omega⟩ = false := hsep.2.1 1 (by decide); rw [hs]; rfl)
          · simp [t6IsCore] at hx
          · exact (hhub_eq 2).trans (by dsimp only; rw [htc]; have hs : t6Side (tileSliceMask D f) 0 ⟨4, by omega⟩ = false := hsep.2.1 2 (by decide); rw [hs]; exact hBC.symm)
          · simp [t6IsCore] at hx
          · exact hint_eq 0
          · exact hint_eq 1
          · exact hint_eq 2
          · exact hint_eq 3
          · exact hint_eq 4
          · exact hint_eq 5
        · intro x y hx hy hxout hyout hadj
          rw [htc x, htc y, hsep.2.2.2 x y hx hy (fun h => hnot_out x h hxout) (fun h => hnot_out y h hyout) hadj]
      · by_cases hAC : S hA = S hC
        · -- Solo = 1 (hub B differs from A = C)!
          have hAB : S hA ≠ S hB := fun h => hBC (h.symm.trans hAC)
          have hb0 := hbridge_in_I 0 hAB
          have hb1 := hbridge_in_I 1 hBC
          have hsep := t6_slice_separates_hub (tileSliceMask D f) 1 hconn hb0 hb1
          have htc : ∀ x : Fin 12, tileColor f x = if t6Side (tileSliceMask D f) 1 x then S hB else S hA := fun x => by
            dsimp only [tileColor]
            rw [ite_eq_right_iff.mpr (fun h => absurd h hAll),
                ite_eq_right_iff.mpr (fun h => absurd h hBC),
                ite_eq_left_iff.mpr (fun h => absurd hAC h)]
          constructor
          · intro x hx _
            fin_cases x
            · exact (hhub_eq 0).trans (by dsimp only; rw [htc]; have hs : t6Side (tileSliceMask D f) 1 ⟨0, by omega⟩ = false := hsep.2.1 0 (by decide); rw [hs]; rfl)
            · simp [t6IsCore] at hx
            · exact (hhub_eq 1).trans (by dsimp only; rw [htc]; have hs : t6Side (tileSliceMask D f) 1 ⟨2, by omega⟩ = true := hsep.1; rw [hs]; rfl)
            · simp [t6IsCore] at hx
            · exact (hhub_eq 2).trans (by dsimp only; rw [htc]; have hs : t6Side (tileSliceMask D f) 1 ⟨4, by omega⟩ = false := hsep.2.1 2 (by decide); rw [hs]; exact hAC.symm)
            · simp [t6IsCore] at hx
            · exact hint_eq 0
            · exact hint_eq 1
            · exact hint_eq 2
            · exact hint_eq 3
            · exact hint_eq 4
            · exact hint_eq 5
          · intro x y hx hy hxout hyout hadj
            rw [htc x, htc y, hsep.2.2.2 x y hx hy (fun h => hnot_out x h hxout) (fun h => hnot_out y h hyout) hadj]
        · -- Solo = 2 (hub C differs from A = B)!
          have hAB : S hA = S hB := by
            have hz2 : ∀ a b c : ZMod 2, b ≠ c → a ≠ c → a = b := by decide
            exact hz2 (S hA) (S hB) (S hC) hBC hAC
          have hCA : S hC ≠ S hA := Ne.symm hAC
          have hb1 := hbridge_in_I 1 hBC
          have hb2 := hbridge_in_I 2 hCA
          have hsep := t6_slice_separates_hub (tileSliceMask D f) 2 hconn hb1 hb2
          have htc : ∀ x : Fin 12, tileColor f x = if t6Side (tileSliceMask D f) 2 x then S hC else S hA := fun x => by
            dsimp only [tileColor]
            rw [ite_eq_right_iff.mpr (fun h => absurd h hAll),
                ite_eq_right_iff.mpr (fun h => absurd h hBC),
                ite_eq_right_iff.mpr (fun h => absurd h hAC)]
          constructor
          · intro x hx _
            fin_cases x
            · exact (hhub_eq 0).trans (by dsimp only; rw [htc]; have hs : t6Side (tileSliceMask D f) 2 ⟨0, by omega⟩ = false := hsep.2.1 0 (by decide); rw [hs]; rfl)
            · simp [t6IsCore] at hx
            · exact (hhub_eq 1).trans (by dsimp only; rw [htc]; have hs : t6Side (tileSliceMask D f) 2 ⟨2, by omega⟩ = false := hsep.2.1 1 (by decide); rw [hs]; exact hAB.symm)
            · simp [t6IsCore] at hx
            · exact (hhub_eq 2).trans (by dsimp only; rw [htc]; have hs : t6Side (tileSliceMask D f) 2 ⟨4, by omega⟩ = true := hsep.1; rw [hs]; rfl)
            · simp [t6IsCore] at hx
            · exact hint_eq 0
            · exact hint_eq 1
            · exact hint_eq 2
            · exact hint_eq 3
            · exact hint_eq 4
            · exact hint_eq 5
          · intro x y hx hy hxout hyout hadj
            rw [htc x, htc y, hsep.2.2.2 x y hx hy (fun h => hnot_out x h hxout) (fun h => hnot_out y h hyout) hadj]
  -- Now prove S_ext is constant across EVERY edge of G132 \ D.I!
  have hedge_const : ∀ u v : Fin 132, G132.Adj u v → u ∉ D.I → v ∉ D.I → S_ext u = S_ext v := by
    intro u v hadj hu hv
    rcases g132_tile_structure.2.1 u v hadj with
      ⟨f, a, b, ha, hb, hab, rfl, rfl⟩ | ⟨e, he⟩
    · rw [(htile_sep f).1 a ha hu, (htile_sep f).1 b hb hv]
      exact (htile_sep f).2 a b ha hb hu hv hab
    · -- Inter-tile bridge edge e: must have ψ e = 0 (otherwise both endpoints are in D.I)!
      have hpsi0 : ψ e = 0 := by
        by_contra hne
        have hboth := hsupp e hne
        rcases he with he1 | he2
        · have hf := congrArg Prod.fst he1; dsimp only at hf; exact hu (hf ▸ hboth.1)
        · have hf := congrArg Prod.fst he2; dsimp only at hf; exact hv (hf ▸ hboth.1)
      have hh1_out : (⟨(SimpleGraph.Icosahedron.endpoints e).1.val, by omega⟩ : Fin 132) ∉ D.I := by
        intro h; have h12 := D.hub_avoid h; dsimp only at h12
        have := (SimpleGraph.Icosahedron.endpoints e).1.isLt; omega
      let f1 := (icoEdgeTiles e).1
      let f2 := (icoEdgeTiles e).2
      let hA := (SimpleGraph.Icosahedron.endpoints e).1
      let hB := (SimpleGraph.Icosahedron.endpoints e).2
      let a1 : Fin 12 := ⟨9 + (tileBridgeSlot f1 hA hB).val, by have := (tileBridgeSlot f1 hA hB).isLt; omega⟩
      let a2 : Fin 12 := ⟨9 + (tileBridgeSlot f2 hA hB).val, by have := (tileBridgeSlot f2 hA hB).isLt; omega⟩
      obtain ⟨⟨b1, ha1, hb1, hab1, hea1, heb1⟩, ⟨b2, ha2, hb2, hab2, hea2, heb2⟩⟩ := g132_bridge_core_hub e
      have hEq1 : ∀ x : Fin 132, (icoEdgeBridgeVerts e).1 = x → x ∉ D.I →
          S_ext x = S_ext ⟨hA.val, by omega⟩ := by
        intro x hx hxout
        have hea1' : embedTile132Fun f1 a1 = x := hea1.trans hx
        rw [← hea1', ← heb1, (htile_sep f1).1 a1 ha1 (hea1'.symm ▸ hxout), (htile_sep f1).1 b1 hb1 (heb1.symm ▸ hh1_out)]
        exact (htile_sep f1).2 a1 b1 ha1 hb1 (hea1'.symm ▸ hxout) (heb1.symm ▸ hh1_out) hab1
      have hEq2 : ∀ x : Fin 132, (icoEdgeBridgeVerts e).2 = x → x ∉ D.I →
          S_ext x = S_ext ⟨hA.val, by omega⟩ := by
        intro x hx hxout
        have hea2' : embedTile132Fun f2 a2 = x := hea2.trans hx
        rw [← hea2', ← heb2, (htile_sep f2).1 a2 ha2 (hea2'.symm ▸ hxout), (htile_sep f2).1 b2 hb2 (heb2.symm ▸ hh1_out)]
        exact (htile_sep f2).2 a2 b2 ha2 hb2 (hea2'.symm ▸ hxout) (heb2.symm ▸ hh1_out) hab2
      rcases he with he1 | he2
      · exact (hEq1 u (congrArg Prod.fst he1) hu).trans (hEq2 v (congrArg Prod.snd he1) hv).symm
      · exact (hEq2 u (congrArg Prod.snd he2) hu).trans (hEq1 v (congrArg Prod.fst he2) hv).symm
  -- Contradiction with D.outside_connected between hub h0 and hub h1!
  let v0 : Fin 132 := ⟨h0.val, by omega⟩
  let v1 : Fin 132 := ⟨h1.val, by omega⟩
  have hv0_out : v0 ∉ D.I := fun h => by have h12 := D.hub_avoid h; dsimp only [v0] at h12; have := h0.isLt; omega
  have hv1_out : v1 ∉ D.I := fun h => by have h12 := D.hub_avoid h; dsimp only [v1] at h12; have := h1.isLt; omega
  obtain ⟨p, hp⟩ := D.outside_connected hv0_out hv1_out
  have hwalk_const : ∀ {a b : Fin 132} (w : G132.Walk a b),
      (∀ x ∈ w.support, x ∉ D.I) → S_ext a = S_ext b := by
    intro a b w
    induction w with
    | nil => intro _; rfl
    | @cons a b c hab w ih =>
      intro hmem
      exact (hedge_const a b hab (hmem a (by simp)) (hmem b (by simp))).trans
        (ih (fun x hx => hmem x (by simp [hx])))
  have hS_eq : S_ext v0 = S_ext v1 := hwalk_const p hp
  have hv0_val : S_ext v0 = 0 := by
    dsimp only [S_ext, v0]; simp only [h0.isLt, ↓reduceDIte]; exact hS0
  have hv1_val : S_ext v1 = 1 := by
    dsimp only [S_ext, v1]; simp only [h1.isLt, ↓reduceDIte]; exact hS1
  rw [hv0_val, hv1_val] at hS_eq
  exact zero_ne_one hS_eq

/-- Every active bridge edge `e` of `diskBridgeGraph D` connects distinct tiles and is unique per
unordered tile pair `{f1, f2}` (since `Icosahedron` is a simple graph). -/
theorem icoEdgeTiles_unique_edge :
    ∀ e1 e2 : Fin 30,
      (icoEdgeTiles e1 = icoEdgeTiles e2 ∨ icoEdgeTiles e1 = (icoEdgeTiles e2).swap) → e1 = e2 := by
  decide +kernel

private def edgeOfTilePair (u v : Fin 20) : Option (Fin 30) :=
  (List.finRange 30).find? fun e => icoEdgeTiles e == (u, v) || icoEdgeTiles e == (v, u)

private def singleBridgeVec (u v : Fin 20) : Fin 30 → ZMod 2 :=
  fun e => match edgeOfTilePair u v with | some e0 => if e = e0 then 1 else 0 | none => 0

private def diskWalkVec {r : ℕ} {D : G132Deg14Disk r} :
    ∀ {a b : Fin 20}, (diskBridgeGraph D).Walk a b → (Fin 30 → ZMod 2)
  | _, _, .nil => 0
  | a, _, .cons (v := b) _ w => singleBridgeVec a b + diskWalkVec w

private theorem icoDualIncidence_single :
    ∀ (e0 : Fin 30) (x : Fin 20),
      icoDualIncidence (fun e => if e = e0 then 1 else 0) x =
        (if x = (icoEdgeTiles e0).1 then 1 else 0) + (if x = (icoEdgeTiles e0).2 then 1 else 0) := by
  decide +kernel

private theorem icoDualIncidence_add (ψ1 ψ2 : Fin 30 → ZMod 2) (x : Fin 20) :
    icoDualIncidence (ψ1 + ψ2) x = icoDualIncidence ψ1 x + icoDualIncidence ψ2 x := by
  unfold icoDualIncidence
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  dsimp only [Pi.add_apply]
  split_ifs <;> simp

private theorem icoDualIncidence_zero (x : Fin 20) : icoDualIncidence 0 x = 0 := by
  unfold icoDualIncidence; simp

/-- **Acyclicity of `diskBridgeGraph D`**: `diskBridgeGraph D` has NO simple cycles (every simple
cycle induces a nonzero even-degree `ψ : Fin 30 → ZMod 2` supported on active bridges, contradicting
`diskBridgeGraph_no_dual_cycle`)! -/
theorem diskBridgeGraph_acyclic {r : ℕ} (D : G132Deg14Disk r) :
    (diskBridgeGraph D).IsAcyclic := by
  intro f c hc
  have hedgeOfPair_some : ∀ {u v : Fin 20}, (diskBridgeGraph D).Adj u v →
      ∃ e : Fin 30, edgeOfTilePair u v = some e ∧
        (icoEdgeTiles e = (u, v) ∨ icoEdgeTiles e = (v, u)) ∧
        (icoEdgeBridgeVerts e).1 ∈ D.I ∧ (icoEdgeBridgeVerts e).2 ∈ D.I := by
    intro u v ⟨e, he, hp1, hp2⟩
    have hmem : e ∈ List.finRange 30 := List.mem_finRange e
    have hpred : (icoEdgeTiles e == (u, v) || icoEdgeTiles e == (v, u)) = true := by
      rcases he with h1 | h2
      · simp [h1]
      · simp [h2]
    cases hfind : edgeOfTilePair u v with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind e hmem
      simp [hpred] at hnone
    | some e' =>
      have hpred' := List.find?_some hfind
      simp only [Bool.or_eq_true, beq_iff_eq] at hpred'
      have heq : e' = e := icoEdgeTiles_unique_edge e' e (by
        rcases he with h1 | h2 <;> rcases hpred' with h1' | h2'
        · left; exact h1'.trans h1.symm
        · right; rw [h1, h2']; rfl
        · right; rw [h2, h1']; rfl
        · left; exact h2'.trans h2.symm)
      subst heq
      exact ⟨e', rfl, he, hp1, hp2⟩
  have hwalk_inc : ∀ {a b : Fin 20} (w : (diskBridgeGraph D).Walk a b) (x : Fin 20),
      icoDualIncidence (diskWalkVec w) x = (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
    intro a b w
    induction w with
    | nil =>
      intro x; rw [diskWalkVec, icoDualIncidence_zero]
      split_ifs <;> simp [CharTwo.add_self_eq_zero]
    | @cons a b c hab w ih =>
      intro x
      rw [diskWalkVec, icoDualIncidence_add, ih x]
      obtain ⟨e0, he0_eq, he0_tiles, _, _⟩ := hedgeOfPair_some hab
      have h1 : singleBridgeVec a b = (fun e => if e = e0 then (1 : ZMod 2) else 0) := by
        ext e; unfold singleBridgeVec; rw [he0_eq]
      rw [h1, icoDualIncidence_single e0 x]
      rcases he0_tiles with h1' | h2'
      · rw [h1']; dsimp only
        have hz2 : ∀ p q r : ZMod 2, (p + q) + (q + r) = p + r := by decide
        exact hz2 _ _ _
      · rw [h2']; dsimp only
        have hz2 : ∀ p q r : ZMod 2, (q + p) + (q + r) = p + r := by decide
        exact hz2 _ _ _
  have hwalk_supp : ∀ {a b : Fin 20} (w : (diskBridgeGraph D).Walk a b) (e : Fin 30),
      diskWalkVec w e ≠ 0 → (icoEdgeBridgeVerts e).1 ∈ D.I ∧ (icoEdgeBridgeVerts e).2 ∈ D.I := by
    intro a b w
    induction w with
    | nil => intro e h; exact absurd rfl h
    | @cons a b c hab w ih =>
      intro e hne
      obtain ⟨e0, he0_eq, _, hp1, hp2⟩ := hedgeOfPair_some hab
      by_cases hee : e = e0
      · subst hee; exact ⟨hp1, hp2⟩
      · apply ih e
        intro h0
        apply hne
        rw [diskWalkVec, Pi.add_apply, singleBridgeVec, he0_eq]
        dsimp only
        simp [hee, h0]
  have hcyc_inc : ∀ x : Fin 20, icoDualIncidence (diskWalkVec c) x = 0 := by
    intro x; rw [hwalk_inc c x]
    split_ifs <;> simp [CharTwo.add_self_eq_zero]
  have hall0 := diskBridgeGraph_no_dual_cycle D (diskWalkVec c) hcyc_inc (hwalk_supp c)
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ b _ hab w' =>
    obtain ⟨e0, he0_eq, he0_tiles, _, _⟩ := hedgeOfPair_some hab
    have hnot_mem : s(f, b) ∉ w'.edges := by
      have hnd := hc.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hw'_zero : ∀ {x y : Fin 20} (w : (diskBridgeGraph D).Walk x y),
        s(f, b) ∉ w.edges → diskWalkVec w e0 = 0 := by
      intro x y w
      induction w with
      | nil => intro _; rfl
      | @cons x z y hxz w ih =>
        intro hnm
        rw [Walk.edges_cons, List.mem_cons, not_or] at hnm
        have hih := ih hnm.2
        obtain ⟨e1, he1_eq, he1_tiles, _, _⟩ := hedgeOfPair_some hxz
        have hne_e : e0 ≠ e1 := by
          intro heq; subst heq
          apply hnm.1
          rcases he0_tiles with h1 | h2 <;> rcases he1_tiles with h1' | h2'
          · have hpair := h1.symm.trans h1'
            rw [Prod.ext_iff] at hpair; dsimp only at hpair; rw [hpair.1, hpair.2]
          · have hpair := h1.symm.trans h2'
            rw [Prod.ext_iff] at hpair; dsimp only at hpair; rw [hpair.1, hpair.2, Sym2.eq_swap]
          · have hpair := h2.symm.trans h1'
            rw [Prod.ext_iff] at hpair; dsimp only at hpair; rw [hpair.1, hpair.2, Sym2.eq_swap]
          · have hpair := h2.symm.trans h2'
            rw [Prod.ext_iff] at hpair; dsimp only at hpair; rw [hpair.1, hpair.2]
        rw [diskWalkVec, Pi.add_apply, singleBridgeVec, he1_eq]
        dsimp only
        simp [hne_e, hih]
    have hval := hall0 e0
    rw [diskWalkVec, Pi.add_apply, singleBridgeVec, he0_eq] at hval
    dsimp only at hval
    simp [hw'_zero w' hnot_mem] at hval

/-! ## 3. Tree Peeling & `ImmersedTileTree` Compiler -/

/-- The 3 orientation-reversing automorphisms of `T_6` (mapping `t6NextNbrRev ↦ t6NextNbr` on
interior vertices `{6..11}`), indexed by the target bridge slot `b : Fin 3`. -/
def t6RevSym (b : Fin 3) (x : Fin 12) : Fin 12 :=
  match b.val with
  | 0 => #[2, 1, 0, 5, 4, 3, 7, 6, 8, 9, 11, 10].getD x.val 0
  | 1 => #[4, 3, 2, 1, 0, 5, 8, 7, 6, 10, 9, 11].getD x.val 0
  | _ => #[0, 5, 4, 3, 2, 1, 6, 8, 7, 11, 10, 9].getD x.val 0

/-- Pure `T_6` properties of the 3 orientation-reversing automorphisms `t6RevSym b` (`b : Fin 3`). -/
private theorem t6RevSym_props :
    ∀ b : Fin 3,
      (∀ x y : Fin 12, t6RevSym b x = t6RevSym b y → x = y) ∧
      (∀ x y : Fin 12, t6AdjBool x y = true → t6AdjBool (t6RevSym b x) (t6RevSym b y) = true) ∧
      (∀ x : Fin 12, 6 ≤ x.val ↔ 6 ≤ (t6RevSym b x).val) ∧
      (∀ (j : Fin 6) (w : Fin 12),
        let a : Fin 12 := ⟨6 + j.val, by have := j.isLt; omega⟩
        t6AdjBool a w = true →
          t6NextNbr (t6RevSym b a) (t6RevSym b w) = t6RevSym b (t6NextNbrRev a w)) ∧
      (∀ x : Fin 12, ∃ y : Fin 12, t6RevSym b y = x) := by
  decide +kernel

/-- Core gluing properties on the 60 directed bridges of `G132` using `b := tileBridgeSlot f_leaf hA hB`. -/
private theorem g132_leaf_glue_core :
    ∀ (e : Fin 30) (dir : Bool),
      let (hA, hB) := SimpleGraph.Icosahedron.endpoints e
      let p_par := if dir then (icoEdgeBridgeVerts e).1 else (icoEdgeBridgeVerts e).2
      let p_leaf := if dir then (icoEdgeBridgeVerts e).2 else (icoEdgeBridgeVerts e).1
      let f_par := tileOfVert p_par
      let f_leaf := tileOfVert p_leaf
      let b := tileBridgeSlot f_leaf hA hB
      let φ : Fin 12 → Fin 132 := fun x => embedTile132Fun f_leaf (t6RevSym b x)
      φ 1 = p_par ∧ φ 9 = p_leaf ∧
      rotNext132 p_par (φ 0) = p_leaf ∧ rotNext132 p_par p_leaf = φ 2 ∧
      (φ 4).val < 12 ∧
      (∃ e1 : Fin 30, (icoEdgeBridgeVerts e1 = (φ 11, φ 5) ∨ icoEdgeBridgeVerts e1 = (φ 5, φ 11)) ∧
        tileOfVert (φ 5) ≠ f_par) ∧
      (∃ e2 : Fin 30, (icoEdgeBridgeVerts e2 = (φ 10, φ 3) ∨ icoEdgeBridgeVerts e2 = (φ 3, φ 10)) ∧
        tileOfVert (φ 3) ≠ f_par) := by
  decide +kernel

/-- Helper: every tile `f : Fin 20` base-embeds cleanly with `embedTile132Fun f`. -/
private theorem g132_base_tile_props :
    ∀ f : Fin 20,
      (∀ x y : Fin 12, embedTile132Fun f x = embedTile132Fun f y → x = y) ∧
      (∀ x y : Fin 12, t6AdjBool x y = true →
        g132AdjBool (embedTile132Fun f x) (embedTile132Fun f y) = true) ∧
      (∀ k : Fin 3, (embedTile132Fun f ⟨2 * k.val, by have := k.isLt; omega⟩).val < 12) ∧
      (∀ j : Fin 6,
        let a : Fin 12 := ⟨6 + j.val, by have := j.isLt; omega⟩
        12 ≤ (embedTile132Fun f a).val ∧ tileOfVert (embedTile132Fun f a) = f) := by
  decide +kernel

private theorem g132_base_tile_surj (f : Fin 20) (v : Fin 132) (hv12 : 12 ≤ v.val) (htv : tileOfVert v = f) :
    ∃ j : Fin 6, embedTile132Fun f ⟨6 + j.val, by have := j.isLt; omega⟩ = v := by
  refine ⟨localOfVert v, ?_⟩
  rw [← htv]
  apply Fin.ext
  rw [(g132_tile_int_props (tileOfVert v) (localOfVert v)).1]
  dsimp only [tileOfVert, localOfVert]
  have hvlt := v.isLt; rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem t6RevSym_adj_refl :
    ∀ (b : Fin 3) (x y : Fin 12), t6AdjBool (t6RevSym b x) (t6RevSym b y) = true → t6AdjBool x y = true := by
  decide +kernel

private theorem icoEdgeBridgeVerts_ge12 :
    ∀ e : Fin 30, 12 ≤ (icoEdgeBridgeVerts e).1.val ∧ 12 ≤ (icoEdgeBridgeVerts e).2.val := by
  decide +kernel

/-- Exact leaf-gluing theorem on all `60` directed bridges `(e, dir)` of `G132` (deduced in <0.1s
from `g132_leaf_glue_core`, `t6RevSym_props`, `g132_base_tile_props`, and `g132_tile_int_props`). -/
theorem g132_leaf_glue_exists :
    ∀ (e : Fin 30) (dir : Bool),
      let p_par := if dir then (icoEdgeBridgeVerts e).1 else (icoEdgeBridgeVerts e).2
      let p_leaf := if dir then (icoEdgeBridgeVerts e).2 else (icoEdgeBridgeVerts e).1
      let f_par := tileOfVert p_par
      let f_leaf := tileOfVert p_leaf
      ∃ b : Fin 3,
        let φ : Fin 12 → Fin 132 := fun x => embedTile132Fun f_leaf (t6RevSym b x)
        φ 1 = p_par ∧ φ 9 = p_leaf ∧
        rotNext132 p_par (φ 0) = p_leaf ∧ rotNext132 p_par p_leaf = φ 2 ∧
        (φ 4).val < 12 ∧
        (∀ x y : Fin 12, φ x = φ y → x = y) ∧
        (∀ x y : Fin 12, t6AdjBool x y = true → g132AdjBool (φ x) (φ y) = true) ∧
        (∀ j : Fin 6,
          let a : Fin 12 := ⟨6 + j.val, by have := j.isLt; omega⟩
          12 ≤ (φ a).val ∧ tileOfVert (φ a) = f_leaf ∧
          (∀ w : Fin 12, t6AdjBool a w = true →
            rotNext132 (φ a) (φ w) = φ (t6NextNbrRev a w)) ∧
          (∀ v : Fin 132, g132AdjBool (φ a) v = true →
            ∃ w : Fin 12, t6AdjBool a w = true ∧ φ w = v)) ∧
        (∀ v : Fin 132, 12 ≤ v.val → tileOfVert v = f_leaf →
          ∃ j : Fin 6, φ ⟨6 + j.val, by have := j.isLt; omega⟩ = v) ∧
        (∃ e1 : Fin 30, (icoEdgeBridgeVerts e1 = (φ 11, φ 5) ∨ icoEdgeBridgeVerts e1 = (φ 5, φ 11)) ∧
          tileOfVert (φ 5) ≠ f_par) ∧
        (∃ e2 : Fin 30, (icoEdgeBridgeVerts e2 = (φ 10, φ 3) ∨ icoEdgeBridgeVerts e2 = (φ 3, φ 10)) ∧
          tileOfVert (φ 3) ≠ f_par) := by
  intro e dir
  let hA := (SimpleGraph.Icosahedron.endpoints e).1
  let hB := (SimpleGraph.Icosahedron.endpoints e).2
  let p_par := if dir then (icoEdgeBridgeVerts e).1 else (icoEdgeBridgeVerts e).2
  let p_leaf := if dir then (icoEdgeBridgeVerts e).2 else (icoEdgeBridgeVerts e).1
  let f_par := tileOfVert p_par
  let f_leaf := tileOfVert p_leaf
  let b := tileBridgeSlot f_leaf hA hB
  have hc := g132_leaf_glue_core e dir
  have hs := t6RevSym_props b
  have hb := g132_base_tile_props f_leaf
  refine ⟨b, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
    fun x y hxy => hs.1 x y (hb.1 _ _ hxy),
    fun x y hxy => hb.2.1 _ _ (hs.2.1 x y hxy), ?_, ?_, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩
  · intro j
    let a : Fin 12 := ⟨6 + j.val, by have := j.isLt; omega⟩
    have h6 : 6 ≤ (t6RevSym b a).val := (hs.2.2.1 a).mp (by dsimp only [a]; omega)
    let j' : Fin 6 := ⟨(t6RevSym b a).val - 6, by have := (t6RevSym b a).isLt; omega⟩
    have ha_eq : t6RevSym b a = ⟨6 + j'.val, by have := j'.isLt; omega⟩ := Fin.ext (by dsimp only [j']; omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only; rw [ha_eq]; exact (hb.2.2.2 j').1
    · dsimp only; rw [ha_eq]; exact (hb.2.2.2 j').2
    · intro w haw
      dsimp only
      have hrot := (g132_tile_int_props f_leaf j').2.1 (t6RevSym b w) (ha_eq ▸ hs.2.1 a w haw)
      rw [← ha_eq] at hrot
      rw [hrot, hs.2.2.2.1 j w haw]
    · intro v hv
      dsimp only at hv ⊢
      rw [ha_eq] at hv
      obtain ⟨u, htu, huv⟩ := (g132_tile_int_props f_leaf j').2.2 v hv
      obtain ⟨w, rfl⟩ := hs.2.2.2.2 u
      have htw : t6AdjBool a w = true := t6RevSym_adj_refl b a w (ha_eq.symm ▸ htu)
      exact ⟨w, htw, huv⟩
  · intro v hv12 htv
    obtain ⟨j', hj'⟩ := g132_base_tile_surj f_leaf v hv12 htv
    obtain ⟨y, hy⟩ := hs.2.2.2.2 ⟨6 + j'.val, by have := j'.isLt; omega⟩
    have hy6 : 6 ≤ y.val := (hs.2.2.1 y).mpr (by rw [hy]; dsimp only; omega)
    refine ⟨⟨y.val - 6, by have := y.isLt; omega⟩, ?_⟩
    have hyeq : (⟨6 + (y.val - 6), by have := y.isLt; omega⟩ : Fin 12) = y := Fin.ext (by dsimp only; omega)
    dsimp only
    rw [hyeq, hy, hj']

/-- Helper: in `T_6`, every leaf edge `leafEdgeBool a b = true` is a `T_6` edge `t6AdjBool a b = true`. -/
private theorem leafEdgeBool_imp_t6AdjBool :
    ∀ a b : Fin 12, TileTree.leafEdgeBool a b = true → t6AdjBool a b = true := by
  decide +kernel

/-- Helper: `G132` rotation `rotNext132` is injective on neighbors of any vertex `u` (via `R132.next.injective`). -/
private theorem rotNext132_inj (u v1 v2 : Fin 132)
    (h1 : g132AdjBool u v1 = true) (h2 : g132AdjBool u v2 = true)
    (heq : rotNext132 u v1 = rotNext132 u v2) : v1 = v2 := by
  have hd : R132.next ⟨(u, v1), h1⟩ = R132.next ⟨(u, v2), h2⟩ := by
    apply Dart.ext; apply Prod.ext
    · rfl
    · exact heq
  exact congrArg (fun d : G132.Dart => d.snd) (R132.next.injective hd)

/-- **Finite Tree Leaf Existence**: Every finite connected acyclic graph `G` on `S : Finset (Fin 20)`
with `2 ≤ S.card` (all edges supported inside `S`) has a leaf `f_leaf ∈ S` with a unique neighbor
`f_par ∈ S`. -/
theorem finset_tree_has_leaf (S : Finset (Fin 20)) (G : SimpleGraph (Fin 20))
    (hcard : 2 ≤ S.card)
    (hacyc : G.IsAcyclic)
    (hedge : ∀ u v : Fin 20, G.Adj u v → u ∈ S ∧ v ∈ S)
    (hconn : ∀ u ∈ S, ∀ v ∈ S, G.Reachable u v) :
    ∃ f_leaf ∈ S, ∃ f_par ∈ S, G.Adj f_leaf f_par ∧ ∀ w : Fin 20, G.Adj f_leaf w → w = f_par := by
  classical
  let P (n : ℕ) : Prop :=
    ∃ u v : Fin 20, u ∈ S ∧ v ∈ S ∧ ∃ p : G.Walk u v, p.IsPath ∧ p.length = n
  -- Every path in Fin 20 has length ≤ 19!
  have hlen_le : ∀ {u v : Fin 20} (p : G.Walk u v), p.IsPath → p.length ≤ 19 := by
    intro u v p hp
    have hnd : p.support.Nodup := hp.support_nodup
    have hcard_le : p.support.length ≤ Fintype.card (Fin 20) := hnd.length_le_card
    rw [Walk.length_support, Fintype.card_fin] at hcard_le
    omega
  -- Since 2 ≤ S.card, there exists a path of length ≥ 1!
  have hP_pos : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 20 ∧ P n := by
    obtain ⟨u0, hu0, v0, hv0, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    obtain ⟨w⟩ := hconn u0 hu0 v0 hv0
    let p := w.toPath
    have hp_len_pos : 1 ≤ p.val.length := by
      cases h : p.val with
      | nil => exact absurd rfl hne
      | cons _ _ => simp [Walk.length_cons]
    exact ⟨p.val.length, hp_len_pos, (hlen_le p.val p.property).trans (by omega),
      u0, v0, hu0, hv0, p.val, p.property, rfl⟩
  let N := Nat.findGreatest P 20
  have hN_ge : 1 ≤ N := by
    obtain ⟨n, hn1, hn20, hPn⟩ := hP_pos
    exact hn1.trans (Nat.le_findGreatest hn20 hPn)
  have hN_spec : P N := by
    obtain ⟨n, _, hn20, hPn⟩ := hP_pos
    exact Nat.findGreatest_spec (m := n) (by omega) hPn
  obtain ⟨u, v, huS, hvS, p, hp, hp_len⟩ := hN_spec
  cases p with
  | nil => simp at hp_len; omega
  | @cons _ u1 _ h_uu1 p' =>
    have hu1S : u1 ∈ S := (hedge u u1 h_uu1).2
    refine ⟨u, huS, u1, hu1S, h_uu1, fun w h_uw => ?_⟩
    by_contra hne_u1
    have hwS : w ∈ S := (hedge u w h_uw).2
    have hwu : G.Adj w u := h_uw.symm
    have hne_u : w ≠ u := fun h => G.loopless.irrefl u (h ▸ h_uw)
    by_cases hmem : w ∈ (Walk.cons h_uu1 p').support
    · -- w lies on p' with w ≠ u1, forming a cycle in G!
      have hmem' : w ∈ p'.support := by
        simp only [Walk.support_cons, List.mem_cons] at hmem
        exact hmem.resolve_left hne_u
      have hp'_path : p'.IsPath := hp.of_cons
      have hu_not_p' : u ∉ p'.support := by
        have hnd := hp.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      let q := p'.takeUntil w hmem'
      have hq_path : q.IsPath := hp'_path.takeUntil hmem'
      have hq_sub : ∀ x ∈ q.support, x ∈ p'.support := fun x hx => Walk.support_takeUntil_subset_support p' hmem' hx
      have hu_not_q : u ∉ q.support := fun h => hu_not_p' (hq_sub u h)
      let cyc : G.Walk u u := Walk.cons h_uu1 (q.concat hwu)
      have hcyc : cyc.IsCycle := by
        refine ⟨⟨?_, by dsimp only [cyc]; intro h; cases h⟩, ?_⟩
        · -- IsTrail: edges nodup!
          refine Walk.IsTrail.mk ?_
          rw [Walk.edges_cons, List.nodup_cons]
          constructor
          · intro hmem_e
            rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hmem_e
            rcases hmem_e with heq | heq
            · have hu_in_q : u ∈ q.support :=
                Walk.fst_mem_support_of_mem_edges q heq
              exact hu_not_q hu_in_q
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hne_u h1.symm
              · exact hne_u1 h2.symm
          · rw [Walk.edges_concat, List.concat_eq_append]
            have hq_nd : q.edges.Nodup := hq_path.isTrail.edges_nodup
            rw [List.nodup_append]
            refine ⟨hq_nd, List.nodup_singleton _, fun e he1 e2 he2 => ?_⟩
            rw [List.mem_singleton] at he2
            subst he2
            intro heq
            subst heq
            exact hu_not_q (Walk.snd_mem_support_of_mem_edges q he1)
        · -- support.tail.Nodup: (q.concat hwu).support = q.support ++ [u]
          show (q.concat hwu).support.Nodup
          rw [Walk.support_concat, List.nodup_append]
          refine ⟨hq_path.support_nodup, List.nodup_singleton _, fun x hx y hy => ?_⟩
          rw [List.mem_singleton] at hy
          subst hy
          exact fun h => hu_not_q (h ▸ hx)
      exact hacyc cyc hcyc
    · -- w ∉ (Walk.cons h_uu1 p').support: extending by (w, u) yields a strictly longer path!
      let p_ext : G.Walk w v := Walk.cons hwu (Walk.cons h_uu1 p')
      have hp_ext : p_ext.IsPath := Walk.IsPath.cons hp hmem
      have hlen_ext : p_ext.length = N + 1 := by
        rw [Walk.length_cons, hp_len]
      have hle20 : N + 1 ≤ 20 := by
        have h := hlen_le p_ext hp_ext; omega
      have hN1_le : N + 1 ≤ N :=
        Nat.le_findGreatest hle20 ⟨w, v, hwS, hvS, p_ext, hp_ext, hlen_ext⟩
      exact absurd hN1_le (Nat.not_succ_le_self N)

/-- An immersed `K`-tile `TileTree` in `G132` covering a tile tree `(S, G)` with exact interior
bijection, exact local rotation isomorphism at every interior vertex `.inr p`, and faithful outer
boundaries (`outer_even` = hubs, `outer_odd` = inactive icosahedral bridges). -/
structure ImmersedTileTree (K : ℕ) (S : Finset (Fin 20)) (G : SimpleGraph (Fin 20)) where
  T : TileTree K
  tileAt : Fin K → Fin 20
  tileAt_inj : Function.Injective tileAt
  tileAt_mem : ∀ t : Fin K, tileAt t ∈ S
  tileAt_surj : ∀ f ∈ S, ∃ t : Fin K, tileAt t = f
  π : TileTree.Vert K → Fin 132
  map_adj : ∀ u v : TileTree.Vert K, (TileTree.graph T).Adj u v → G132.Adj (π u) (π v)
  int_ge12 : ∀ (t : Fin K) (j : Fin 6), 12 ≤ (π (.inr (t, j))).val
  int_tile : ∀ (t : Fin K) (j : Fin 6), tileOfVert (π (.inr (t, j))) = tileAt t
  int_inj : ∀ p1 p2 : Fin K × Fin 6, π (.inr p1) = π (.inr p2) → p1 = p2
  int_surj : ∀ v : Fin 132, 12 ≤ v.val → tileOfVert v ∈ S → ∃ p : Fin K × Fin 6, π (.inr p) = v
  int_nbr_inj : ∀ (p : Fin K × Fin 6) (v1 v2 : TileTree.Vert K),
    (TileTree.graph T).Adj (.inr p) v1 → (TileTree.graph T).Adj (.inr p) v2 →
    π v1 = π v2 → v1 = v2
  int_nbr_surj : ∀ (p : Fin K × Fin 6) (w : Fin 132),
    G132.Adj (π (.inr p)) w → ∃ v : TileTree.Vert K, (TileTree.graph T).Adj (.inr p) v ∧ π v = w
  int_rot : ∀ (p : Fin K × Fin 6) (v : TileTree.Vert K) (h : (TileTree.graph T).Adj (.inr p) v),
    π (((tileTreeRot T).rot.next ⟨(.inr p, v), h⟩).snd) = rotNext132 (π (.inr p)) (π v)
  outer_even : ∀ k : Fin (K + 2), (π (.inl ⟨2 * k.val, by omega⟩)).val < 12
  outer_odd : ∀ k : Fin (K + 2),
    let p1 := π (.inr (TileTree.bridgePartner T k))
    let p2 := π (.inl ⟨2 * k.val + 1, by omega⟩)
    ∃ e : Fin 30,
      (icoEdgeBridgeVerts e = (p1, p2) ∨ icoEdgeBridgeVerts e = (p2, p1)) ∧
      ¬ G.Adj (tileOfVert p1) (tileOfVert p2)

/-- Base case (`K = 1`): immerse a single `T_6` tile `f0` into `G132` for `S = {f0}` and any
loopless graph `G` supported in `{f0}`. -/
private def immersedTileTreeBase (f0 : Fin 20) (G : SimpleGraph (Fin 20))
    (hedge : ∀ u v : Fin 20, G.Adj u v → u ∈ ({f0} : Finset (Fin 20)) ∧ v ∈ ({f0} : Finset (Fin 20))) :
    ImmersedTileTree 1 {f0} G := by
  let v12 : TileTree.Vert 1 ≃ Fin 12 :=
    { toFun := fun u => match u with | .inl i => ⟨i.val, by omega⟩ | .inr (_, j) => ⟨6 + j.val, by omega⟩
      invFun := fun x => if h : x.val < 6 then .inl ⟨x.val, h⟩ else .inr (0, ⟨x.val - 6, by omega⟩)
      left_inv := fun u => by
        rcases u with i | ⟨t, j⟩
        · simp [i.isLt]
        · have ht : t = 0 := Subsingleton.elim t 0
          subst ht
          have h6 : ¬ (6 + j.val < 6) := by omega
          simp only [h6, ↓reduceDIte]
          congr 2; apply Fin.ext; dsimp only; omega
      right_inv := fun x => by
        by_cases h : x.val < 6
        · simp [h]
        · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp only; omega }
  have hbase := g132_base_tile_props f0
  have hadj_iff : ∀ u v : TileTree.Vert 1, (TileTree.graph TileTree.base).Adj u v ↔ t6AdjBool (v12 u) (v12 v) = true := by
    intro u v
    rfl
  exact
    { T := TileTree.base
      tileAt := fun _ => f0
      tileAt_inj := fun t1 t2 _ => Subsingleton.elim t1 t2
      tileAt_mem := fun _ => Finset.mem_singleton_self f0
      tileAt_surj := fun f hf => ⟨0, (Finset.mem_singleton.mp hf).symm⟩
      π := fun u => embedTile132Fun f0 (v12 u)
      map_adj := fun u v huv => hbase.2.1 (v12 u) (v12 v) ((hadj_iff u v).mp huv)
      int_ge12 := fun _ j => (hbase.2.2.2 j).1
      int_tile := fun _ j => (hbase.2.2.2 j).2
      int_inj := fun p1 p2 heq => by
        have hv := v12.injective (hbase.1 _ _ heq)
        exact Sum.inr.inj hv
      int_surj := fun v hv12 htv => by
        have htf : tileOfVert v = f0 := Finset.mem_singleton.mp htv
        obtain ⟨j, hj⟩ := g132_base_tile_surj f0 v hv12 htf
        exact ⟨(0, j), hj⟩
      int_nbr_inj := fun _ v1 v2 _ _ heq => v12.injective (hbase.1 _ _ heq)
      int_nbr_surj := fun ⟨_, j⟩ w hw => by
        obtain ⟨x, htx, hxw⟩ := (g132_tile_int_props f0 j).2.2 w hw
        refine ⟨v12.symm x, ?_, by rw [Equiv.apply_symm_apply]; exact hxw⟩
        rw [hadj_iff, Equiv.apply_symm_apply]
        exact htx
      int_rot := fun ⟨t, j⟩ v h => by
        have ht : t = 0 := Subsingleton.elim t 0
        subst ht
        have htx : t6AdjBool ⟨6 + j.val, by have := j.isLt; omega⟩ (v12 v) = true := (hadj_iff _ _).mp h
        have hnext : v12 (((tileTreeRot TileTree.base).rot.next ⟨(.inr (0, j), v), h⟩).snd) =
            t6NextNbr ⟨6 + j.val, by have := j.isLt; omega⟩ (v12 v) := by
          -- In tileTreeRotBase, next sends (u, v) to v12.symm (t6NextNbr (v12 u) (v12 v))!
          change v12 (v12.symm (t6NextNbr ⟨6 + j.val, _⟩ (v12 v))) = _
          exact Equiv.apply_symm_apply v12 _
        rw [hnext]
        exact ((g132_tile_int_props f0 j).2.1 (v12 v) htx).symm
      outer_even := fun k => hbase.2.2.1 k
      outer_odd := fun k => by
        obtain ⟨e, he⟩ := g132_bridge_mid_corresp f0 k
        have h9 : v12 (.inr (TileTree.bridgePartner TileTree.base k)) =
            ⟨9 + k.val, by have := k.isLt; omega⟩ := by
          apply Fin.ext; change 6 + (3 + k.val) = 9 + k.val; omega
        have hw : v12 (.inl ⟨2 * k.val + 1, by omega⟩) =
            ⟨2 * k.val + 1, by have := k.isLt; omega⟩ := rfl
        dsimp only
        rw [h9, hw]
        refine ⟨e, he, ?_⟩
        intro hadj
        have hmem := hedge _ _ hadj
        have h1 : tileOfVert (embedTile132Fun f0 ⟨9 + k.val, by have := k.isLt; omega⟩) = f0 :=
          Finset.mem_singleton.mp hmem.1
        have h2 : tileOfVert (embedTile132Fun f0 ⟨2 * k.val + 1, by have := k.isLt; omega⟩) = f0 :=
          Finset.mem_singleton.mp hmem.2
        have hst := g132_icoEdge_props e
        have ht1 : tileOfVert (icoEdgeBridgeVerts e).1 = (icoEdgeTiles e).1 := hst.2.2.1
        have ht2 : tileOfVert (icoEdgeBridgeVerts e).2 = (icoEdgeTiles e).2 := hst.2.2.2
        rcases he with he1 | he2
        · have hp1 := congrArg Prod.fst he1; dsimp only at hp1
          have hp2 := congrArg Prod.snd he1; dsimp only at hp2
          rw [hp1, h1] at ht1; rw [hp2, h2] at ht2
          exact hst.1 (ht1.symm.trans ht2)
        · have hp1 := congrArg Prod.fst he2; dsimp only at hp1
          have hp2 := congrArg Prod.snd he2; dsimp only at hp2
          rw [hp1, h2] at ht1; rw [hp2, h1] at ht2
          exact hst.1 (ht1.symm.trans ht2) }

/-- Inductive gluing step for `immersedTileTreeOfTree`: given an immersed `(K + 1)`-tile tree `IT'`
on `S' = S.erase f_leaf` and leaf `f_leaf ∈ S` with unique neighbor `f_par ∈ S'`, attaches `f_leaf`
as a new leaf of `TileTree.step IT'.T k` producing `ImmersedTileTree (K + 2) S G`. -/
private noncomputable def immersedTileTreeStep
    (K : ℕ) (S : Finset (Fin 20)) (G : SimpleGraph (Fin 20))
    (f_leaf f_par : Fin 20)
    (hf_leaf_mem : f_leaf ∈ S) (hf_par_mem : f_par ∈ S)
    (hadj_lp : G.Adj f_leaf f_par)
    (huniq_leaf : ∀ w : Fin 20, G.Adj f_leaf w → w = f_par)
    (hico : ∀ u v : Fin 20, G.Adj u v → ∃ e : Fin 30, icoEdgeTiles e = (u, v) ∨ icoEdgeTiles e = (v, u))
    (IT' : ImmersedTileTree (K + 1) (S.erase f_leaf)
      { Adj := fun u v => G.Adj u v ∧ u ≠ f_leaf ∧ v ≠ f_leaf
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }) :
    ImmersedTileTree (K + 2) S G := by
  classical
  let S' : Finset (Fin 20) := S.erase f_leaf
  have hne_lp : f_leaf ≠ f_par := fun h => G.loopless.irrefl f_leaf (h ▸ hadj_lp)
  let T := IT'.T
  let π := IT'.π
  let R := tileTreeRot T
  -- Identify the icosahedral edge e_glue between f_par and f_leaf!
  have he_ex := hico f_par f_leaf hadj_lp.symm
  let e_glue : Fin 30 := Classical.choose he_ex
  have he_spec : icoEdgeTiles e_glue = (f_par, f_leaf) ∨ icoEdgeTiles e_glue = (f_leaf, f_par) :=
    Classical.choose_spec he_ex
  let dir : Bool := decide (icoEdgeTiles e_glue = (f_par, f_leaf))
  let p_par : Fin 132 := if dir then (icoEdgeBridgeVerts e_glue).1 else (icoEdgeBridgeVerts e_glue).2
  let p_leaf : Fin 132 := if dir then (icoEdgeBridgeVerts e_glue).2 else (icoEdgeBridgeVerts e_glue).1
  have hst_glue := g132_icoEdge_props e_glue
  have hp_par_tile : tileOfVert p_par = f_par := by
    dsimp only [p_par, dir]
    by_cases h1 : icoEdgeTiles e_glue = (f_par, f_leaf)
    · simp only [h1, decide_true, ↓reduceIte]
      have hf := congrArg Prod.fst h1; dsimp only at hf
      exact hst_glue.2.2.1.trans hf
    · have h2 : icoEdgeTiles e_glue = (f_leaf, f_par) := he_spec.resolve_left h1
      simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hf := congrArg Prod.snd h2; dsimp only at hf
      exact hst_glue.2.2.2.trans hf
  have hp_leaf_tile : tileOfVert p_leaf = f_leaf := by
    dsimp only [p_leaf, dir]
    by_cases h1 : icoEdgeTiles e_glue = (f_par, f_leaf)
    · simp only [h1, decide_true, ↓reduceIte]
      have hf := congrArg Prod.snd h1; dsimp only at hf
      exact hst_glue.2.2.2.trans hf
    · have h2 : icoEdgeTiles e_glue = (f_leaf, f_par) := he_spec.resolve_left h1
      simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hf := congrArg Prod.fst h2; dsimp only at hf
      exact hst_glue.2.2.1.trans hf
  have hp_adj : G132.Adj p_par p_leaf := by
    dsimp only [p_par, p_leaf]
    cases dir
    · exact SimpleGraph.Adj.symm (G := G132) hst_glue.2.1
    · exact hst_glue.2.1
  have hp_par_ge12 : 12 ≤ p_par.val := by
    dsimp only [p_par]; cases dir <;> [exact (icoEdgeBridgeVerts_ge12 e_glue).2; exact (icoEdgeBridgeVerts_ge12 e_glue).1]
  have hp_leaf_ge12 : 12 ≤ p_leaf.val := by
    dsimp only [p_leaf]; cases dir <;> [exact (icoEdgeBridgeVerts_ge12 e_glue).1; exact (icoEdgeBridgeVerts_ge12 e_glue).2]
  -- Locate the unique outer bridge k : Fin ((K + 1) + 2) of T gluing onto (p_par, p_leaf)!
  have hf_par_S' : f_par ∈ S' := Finset.mem_erase.mpr ⟨hne_lp.symm, hf_par_mem⟩
  have hk_ex : ∃ k : Fin ((K + 1) + 2),
      π (.inr (TileTree.bridgePartner T k)) = p_par ∧
      π (.inl ⟨2 * k.val + 1, by omega⟩) = p_leaf := by
    obtain ⟨p0, hp0⟩ := IT'.int_surj p_par hp_par_ge12 (hp_par_tile ▸ hf_par_S')
    obtain ⟨v0, hadj_v0, hv0⟩ := IT'.int_nbr_surj p0 p_leaf (hp0 ▸ hp_adj)
    rcases v0 with idx | q0
    · by_cases heven : idx.val % 2 = 0
      · exfalso
        let m : Fin ((K + 1) + 2) := ⟨idx.val / 2, by omega⟩
        have hidx_eq : idx = ⟨2 * m.val, by omega⟩ := Fin.ext (by dsimp only [m]; omega)
        have hlt := IT'.outer_even m
        rw [← hidx_eq, hv0] at hlt
        omega
      · let k : Fin ((K + 1) + 2) := ⟨idx.val / 2, by omega⟩
        have hidx_eq : idx = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        rw [hidx_eq] at hadj_v0 hv0
        rcases R.bridge_w_nbrs k (.inr p0) hadj_v0.symm with h | h | h
        · cases h
        · cases h
        · have hp_eq : p0 = TileTree.bridgePartner T k := Sum.inr.inj h
          exact ⟨k, hp_eq ▸ hp0, hv0⟩
    · exfalso
      have htq : tileOfVert (π (.inr q0)) ∈ S' := by
        rw [IT'.int_tile]; exact IT'.tileAt_mem q0.1
      change π (.inr q0) = p_leaf at hv0
      rw [hv0, hp_leaf_tile] at htq
      exact (Finset.mem_erase.mp htq).1 rfl
  let k : Fin ((K + 1) + 2) := Classical.choose hk_ex
  have hk_spec : π (.inr (TileTree.bridgePartner T k)) = p_par ∧
      π (.inl ⟨2 * k.val + 1, by omega⟩) = p_leaf := Classical.choose_spec hk_ex
  -- Fetch the exact orientation-reversing leaf map φ : Fin 12 → Fin 132 from g132_leaf_glue_exists!
  have hglue_ex := g132_leaf_glue_exists e_glue dir
  let b_slot : Fin 3 := Classical.choose hglue_ex
  have hglue := Classical.choose_spec hglue_ex
  let φ : Fin 12 → Fin 132 := fun x => embedTile132Fun f_leaf (t6RevSym b_slot x)
  have hφ_eq : (fun x => embedTile132Fun (tileOfVert p_leaf) (t6RevSym b_slot x)) = φ := by
    ext x; dsimp only [φ]; rw [hp_leaf_tile]
  have hφ1 : φ 1 = p_par := by rw [← hφ_eq]; exact hglue.1
  have hφ9 : φ 9 = p_leaf := by rw [← hφ_eq]; exact hglue.2.1
  have hφ0_rot : rotNext132 p_par (φ 0) = p_leaf := by rw [← hφ_eq]; exact hglue.2.2.1
  have hφ2_rot : rotNext132 p_par p_leaf = φ 2 := by rw [← hφ_eq]; exact hglue.2.2.2.1
  have hφ4_lt : (φ 4).val < 12 := by rw [← hφ_eq]; exact hglue.2.2.2.2.1
  have hφ_inj : ∀ x y : Fin 12, φ x = φ y → x = y := by rw [← hφ_eq]; exact hglue.2.2.2.2.2.1
  have hφ_adj : ∀ x y : Fin 12, t6AdjBool x y = true → g132AdjBool (φ x) (φ y) = true := by
    rw [← hφ_eq]; exact hglue.2.2.2.2.2.2.1
  have hφ_int : ∀ j : Fin 6,
      12 ≤ (φ ⟨6 + j.val, by have := j.isLt; omega⟩).val ∧
      tileOfVert (φ ⟨6 + j.val, by have := j.isLt; omega⟩) = f_leaf ∧
      (∀ w : Fin 12, t6AdjBool ⟨6 + j.val, by have := j.isLt; omega⟩ w = true →
        rotNext132 (φ ⟨6 + j.val, by have := j.isLt; omega⟩) (φ w) =
          φ (t6NextNbrRev ⟨6 + j.val, by have := j.isLt; omega⟩ w)) ∧
      (∀ v : Fin 132, g132AdjBool (φ ⟨6 + j.val, by have := j.isLt; omega⟩) v = true →
        ∃ w : Fin 12, t6AdjBool ⟨6 + j.val, by have := j.isLt; omega⟩ w = true ∧ φ w = v) := by
    intro j
    have h := hglue.2.2.2.2.2.2.2.1 j
    rw [hφ_eq, hp_leaf_tile] at h
    exact h
  have hφ_surj : ∀ v : Fin 132, 12 ≤ v.val → tileOfVert v = f_leaf →
      ∃ j : Fin 6, φ ⟨6 + j.val, by have := j.isLt; omega⟩ = v := by
    have h := hglue.2.2.2.2.2.2.2.2.1
    rw [hφ_eq, hp_leaf_tile] at h
    exact h
  have hφ_br1 : ∃ e1 : Fin 30, (icoEdgeBridgeVerts e1 = (φ 11, φ 5) ∨ icoEdgeBridgeVerts e1 = (φ 5, φ 11)) ∧
      tileOfVert (φ 5) ≠ f_par := by
    have h := hglue.2.2.2.2.2.2.2.2.2.1
    rw [hφ_eq, hp_par_tile] at h
    exact h
  have hφ_br2 : ∃ e2 : Fin 30, (icoEdgeBridgeVerts e2 = (φ 10, φ 3) ∨ icoEdgeBridgeVerts e2 = (φ 3, φ 10)) ∧
      tileOfVert (φ 3) ≠ f_par := by
    have h := hglue.2.2.2.2.2.2.2.2.2.2
    rw [hφ_eq, hp_par_tile] at h
    exact h
  have hφ0_eq : φ 0 = π (.inl ⟨2 * k.val, by omega⟩) := by
    have hrot_uA := IT'.int_rot (TileTree.bridgePartner T k) (.inl ⟨2 * k.val, by omega⟩) (R.bridge_adj_A k).symm
    change π ((R.rot.next ⟨(.inr (TileTree.bridgePartner T k), .inl ⟨2 * k.val, by omega⟩), (R.bridge_adj_A k).symm⟩).snd) =
      rotNext132 (π (.inr (TileTree.bridgePartner T k))) (π (.inl ⟨2 * k.val, by omega⟩)) at hrot_uA
    rw [R.bridge_next_bp_A k (R.bridge_adj_A k).symm, hk_spec.1, hk_spec.2] at hrot_uA
    have hadj_φ0 : g132AdjBool p_par (φ 0) = true := by
      rw [← hφ1]; exact hφ_adj 1 0 (by decide)
    have hadj_uA : g132AdjBool p_par (π (.inl ⟨2 * k.val, by omega⟩)) = true := by
      rw [← hk_spec.1]; exact IT'.map_adj _ _ (R.bridge_adj_A k).symm
    exact rotNext132_inj p_par (φ 0) (π (.inl ⟨2 * k.val, by omega⟩)) hadj_φ0 hadj_uA (hφ0_rot.trans hrot_uA)
  have hφ2_eq : φ 2 = π (.inl ⟨(2 * k.val + 2) % (2 * ((K + 1) + 2)), Nat.mod_lt _ (by omega)⟩) := by
    have hrot_w := IT'.int_rot (TileTree.bridgePartner T k) (.inl ⟨2 * k.val + 1, by omega⟩) (R.bridge_adj_w k).symm
    change π ((R.rot.next ⟨(.inr (TileTree.bridgePartner T k), .inl ⟨2 * k.val + 1, by omega⟩), (R.bridge_adj_w k).symm⟩).snd) =
      rotNext132 (π (.inr (TileTree.bridgePartner T k))) (π (.inl ⟨2 * k.val + 1, by omega⟩)) at hrot_w
    rw [R.bridge_next_bp_w k (R.bridge_adj_w k).symm, hk_spec.1, hk_spec.2] at hrot_w
    exact hφ2_rot.symm.trans hrot_w.symm
  -- Define π_new on TileTree.Vert (K + 2)!
  let π_new (u : TileTree.Vert (K + 2)) : Fin 132 :=
    match TileTree.pullVert k u with
    | some u' => π u'
    | none =>
      match TileTree.leafIndex T k u with
      | some a => φ a
      | none => 0
  have hπ_pull : ∀ (u : TileTree.Vert (K + 2)) (u' : TileTree.Vert (K + 1)),
      TileTree.pullVert k u = some u' → π_new u = π u' := fun u u' hp => by
    dsimp only [π_new]; rw [hp]
  have hπ_lift : ∀ u' : TileTree.Vert (K + 1),
      u' ≠ .inl ⟨2 * k.val + 1, by omega⟩ → π_new (liftVert k u') = π u' := fun u' hne =>
    hπ_pull _ u' (pullVert_liftVert k u' hne)
  have hπ_leaf : ∀ a : Fin 12, π_new (TileTree.leafVert T k a) = φ a := by
    intro a
    by_cases ha3 : 3 ≤ a.val
    · dsimp only [π_new]
      rw [pullVert_leafVert_ge3 T k a ha3, TileTree.leafIndex_leafVert]
    · have ha012 : a = 0 ∨ a = 1 ∨ a = 2 := by
        fin_cases a <;> simp at ha3 ⊢
      rcases ha012 with rfl | rfl | rfl
      · rw [leafVert_0, hπ_lift _ (by intro h; have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega)]
        exact hφ0_eq.symm
      · rw [leafVert_1, hπ_lift _ (by intro h; cases h), hk_spec.1, hφ1]
      · have hne2 : (.inl ⟨(2 * k.val + 2) % (2 * ((K + 1) + 2)), Nat.mod_lt _ (by omega)⟩ : TileTree.Vert (K + 1)) ≠
            .inl ⟨2 * k.val + 1, by omega⟩ := by
          intro h
          have hv := congrArg Fin.val (Sum.inl.inj h); dsimp only at hv
          have hk := k.isLt
          by_cases hlast : k.val + 1 = (K + 1) + 2
          · rw [show 2 * k.val + 2 = 2 * ((K + 1) + 2) by omega, Nat.mod_self] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        rw [leafVert_2, hπ_lift _ hne2]
        exact hφ2_eq.symm
  -- Define tileAt_new : Fin (K + 2) → Fin 20
  let tileAt_new : Fin (K + 2) → Fin 20 := fun t =>
    if h : t.val < K + 1 then IT'.tileAt ⟨t.val, h⟩ else f_leaf
  have htileAt_last : tileAt_new (Fin.last (K + 1)) = f_leaf := by
    dsimp only [tileAt_new]; simp [Fin.val_last]
  have htileAt_cast : ∀ t : Fin (K + 1), tileAt_new t.castSucc = IT'.tileAt t := fun t => by
    dsimp only [tileAt_new]; simp [t.isLt]
  have hleaf_int_eq : ∀ j : Fin 6,
      TileTree.leafVert T k ⟨6 + j.val, by have := j.isLt; omega⟩ = .inr (Fin.last (K + 1), j) := fun j => by
    fin_cases j <;> rfl
  -- Assemble ImmersedTileTree (K + 2) S G!
  exact
    { T := TileTree.step T k
      tileAt := tileAt_new
      tileAt_inj := by
        intro t1 t2 heq
        dsimp only [tileAt_new] at heq
        by_cases h1 : t1.val < K + 1 <;> by_cases h2 : t2.val < K + 1
        · simp only [h1, h2, ↓reduceDIte] at heq
          have h := IT'.tileAt_inj heq
          exact Fin.ext (congrArg (fun x : Fin (K + 1) => x.val) h)
        · simp only [h1, h2, ↓reduceDIte] at heq
          exfalso
          have hm := IT'.tileAt_mem ⟨t1.val, h1⟩
          rw [heq] at hm; exact (Finset.mem_erase.mp hm).1 rfl
        · simp only [h1, h2, ↓reduceDIte] at heq
          exfalso
          have hm := IT'.tileAt_mem ⟨t2.val, h2⟩
          rw [← heq] at hm; exact (Finset.mem_erase.mp hm).1 rfl
        · apply Fin.ext; omega
      tileAt_mem := by
        intro t
        dsimp only [tileAt_new]
        by_cases h : t.val < K + 1
        · simp only [h, ↓reduceDIte]; exact (Finset.mem_erase.mp (IT'.tileAt_mem ⟨t.val, h⟩)).2
        · simp only [h, ↓reduceDIte]; exact hf_leaf_mem
      tileAt_surj := by
        intro f hf
        by_cases hfl : f = f_leaf
        · exact ⟨Fin.last (K + 1), htileAt_last.trans hfl.symm⟩
        · obtain ⟨t, ht⟩ := IT'.tileAt_surj f (Finset.mem_erase.mpr ⟨hfl, hf⟩)
          exact ⟨t.castSucc, (htileAt_cast t).trans ht⟩
      π := π_new
      map_adj := by
        intro u v huv
        rcases (step_adj_iff T k u v).mp huv with ⟨u', v', hu, hv, hadj⟩ | ⟨a, b, hle, rfl, rfl⟩
        · rw [hπ_pull u u' hu, hπ_pull v v' hv]
          exact IT'.map_adj u' v' hadj
        · rw [hπ_leaf a, hπ_leaf b]
          exact hφ_adj a b (leafEdgeBool_imp_t6AdjBool a b hle)
      int_ge12 := by
        intro t j
        by_cases ht : t.val < K + 1
        · have hp : TileTree.pullVert k (.inr (t, j)) = some (.inr (⟨t.val, ht⟩, j)) := by
            dsimp only [TileTree.pullVert]; simp [ht]
          rw [hπ_pull _ _ hp]; exact IT'.int_ge12 ⟨t.val, ht⟩ j
        · have hlast : t = Fin.last (K + 1) := Fin.ext (by simp [Fin.val_last]; omega)
          subst hlast
          rw [← hleaf_int_eq j, hπ_leaf]; exact (hφ_int j).1
      int_tile := by
        intro t j
        by_cases ht : t.val < K + 1
        · have hp : TileTree.pullVert k (.inr (t, j)) = some (.inr (⟨t.val, ht⟩, j)) := by
            dsimp only [TileTree.pullVert]; simp [ht]
          rw [hπ_pull _ _ hp, IT'.int_tile]
          dsimp only [tileAt_new]; simp [ht]
        · have hlast : t = Fin.last (K + 1) := Fin.ext (by simp [Fin.val_last]; omega)
          subst hlast
          rw [← hleaf_int_eq j, hπ_leaf, (hφ_int j).2.1, htileAt_last]
      int_inj := by
        intro ⟨t1, j1⟩ ⟨t2, j2⟩ heq
        by_cases h1 : t1.val < K + 1 <;> by_cases h2 : t2.val < K + 1
        · have hp1 : TileTree.pullVert k (.inr (t1, j1)) = some (.inr (⟨t1.val, h1⟩, j1)) := by
            dsimp only [TileTree.pullVert]; simp [h1]
          have hp2 : TileTree.pullVert k (.inr (t2, j2)) = some (.inr (⟨t2.val, h2⟩, j2)) := by
            dsimp only [TileTree.pullVert]; simp [h2]
          rw [hπ_pull _ _ hp1, hπ_pull _ _ hp2] at heq
          have h := IT'.int_inj _ _ heq
          have ht12 : t1 = t2 := Fin.ext (congrArg (fun p : Fin (K + 1) × Fin 6 => p.1.val) h)
          exact Prod.ext ht12 (congrArg (fun p : Fin (K + 1) × Fin 6 => p.2) h)
        · exfalso
          have hp1 : TileTree.pullVert k (.inr (t1, j1)) = some (.inr (⟨t1.val, h1⟩, j1)) := by
            dsimp only [TileTree.pullVert]; simp [h1]
          have hlast2 : t2 = Fin.last (K + 1) := Fin.ext (by simp [Fin.val_last]; omega)
          subst hlast2
          rw [hπ_pull _ _ hp1, ← hleaf_int_eq j2, hπ_leaf] at heq
          have ht1 : tileOfVert (π (.inr (⟨t1.val, h1⟩, j1))) = IT'.tileAt ⟨t1.val, h1⟩ := IT'.int_tile ⟨t1.val, h1⟩ j1
          rw [heq, (hφ_int j2).2.1] at ht1
          have hm := IT'.tileAt_mem ⟨t1.val, h1⟩
          rw [← ht1] at hm; exact (Finset.mem_erase.mp hm).1 rfl
        · exfalso
          have hp2 : TileTree.pullVert k (.inr (t2, j2)) = some (.inr (⟨t2.val, h2⟩, j2)) := by
            dsimp only [TileTree.pullVert]; simp [h2]
          have hlast1 : t1 = Fin.last (K + 1) := Fin.ext (by simp [Fin.val_last]; omega)
          subst hlast1
          rw [hπ_pull _ _ hp2, ← hleaf_int_eq j1, hπ_leaf] at heq
          have ht2 : tileOfVert (π (.inr (⟨t2.val, h2⟩, j2))) = IT'.tileAt ⟨t2.val, h2⟩ := IT'.int_tile ⟨t2.val, h2⟩ j2
          rw [← heq, (hφ_int j1).2.1] at ht2
          have hm := IT'.tileAt_mem ⟨t2.val, h2⟩
          rw [← ht2] at hm; exact (Finset.mem_erase.mp hm).1 rfl
        · have hlast1 : t1 = Fin.last (K + 1) := Fin.ext (by simp [Fin.val_last]; omega)
          have hlast2 : t2 = Fin.last (K + 1) := Fin.ext (by simp [Fin.val_last]; omega)
          subst hlast1; subst hlast2
          rw [← hleaf_int_eq j1, ← hleaf_int_eq j2, hπ_leaf, hπ_leaf] at heq
          have h := hφ_inj _ _ heq
          have hj : j1 = j2 := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
          subst hj; rfl
      int_surj := by
        intro v hv12 htv
        by_cases hfl : tileOfVert v = f_leaf
        · obtain ⟨j, hj⟩ := hφ_surj v hv12 hfl
          refine ⟨(Fin.last (K + 1), j), ?_⟩
          rw [← hleaf_int_eq j, hπ_leaf]; exact hj
        · obtain ⟨⟨t, j⟩, hp⟩ := IT'.int_surj v hv12 (Finset.mem_erase.mpr ⟨hfl, htv⟩)
          refine ⟨(t.castSucc, j), ?_⟩
          have hpull : TileTree.pullVert k (.inr (t.castSucc, j)) = some (.inr (t, j)) := by
            dsimp only [TileTree.pullVert]; simp [t.isLt]
          rw [hπ_pull _ _ hpull]; exact hp
      int_nbr_inj := by
        intro ⟨t, j⟩ v1 v2 h1 h2 heq
        by_cases ht : t.val < K + 1
        · let p0 : Fin (K + 1) × Fin 6 := (⟨t.val, ht⟩, j)
          have hpu : TileTree.pullVert k (.inr (t, j)) = some (.inr p0) := by
            dsimp only [TileTree.pullVert, p0]; simp [ht]
          have hnbr_class : ∀ v : TileTree.Vert (K + 2), (TileTree.graph (.step T k)).Adj (.inr (t, j)) v →
              (∃ v' : TileTree.Vert (K + 1), TileTree.pullVert k v = some v' ∧
                (TileTree.graph T).Adj (.inr p0) v' ∧ v = liftVert k v' ∧ v' ≠ .inl ⟨2 * k.val + 1, by omega⟩) ∨
              (p0 = TileTree.bridgePartner T k ∧ v = TileTree.leafVert T k 9) := by
            intro v hv
            rcases (step_adj_iff T k (.inr (t, j)) v).mp hv with ⟨u', v', hu', hv', hadj⟩ | ⟨a, b, hle, hua, hvb⟩
            · have hu_eq : u' = .inr p0 := Option.some.inj (hu'.symm.trans hpu)
              subst hu_eq
              have hlp := liftVert_pullVert k hv'
              left; exact ⟨v', hv', hadj, hlp.1.symm, hlp.2⟩
            · have ha1 : a = 1 := by
                fin_cases a
                · cases hua
                · rfl
                · cases hua
                · cases hua
                · cases hua
                · cases hua
                · have := congrArg (fun p : Fin (K + 2) × Fin 6 => p.1.val) (Sum.inr.inj hua); simp [Fin.val_last] at this; omega
                · have := congrArg (fun p : Fin (K + 2) × Fin 6 => p.1.val) (Sum.inr.inj hua); simp [Fin.val_last] at this; omega
                · have := congrArg (fun p : Fin (K + 2) × Fin 6 => p.1.val) (Sum.inr.inj hua); simp [Fin.val_last] at this; omega
                · have := congrArg (fun p : Fin (K + 2) × Fin 6 => p.1.val) (Sum.inr.inj hua); simp [Fin.val_last] at this; omega
                · have := congrArg (fun p : Fin (K + 2) × Fin 6 => p.1.val) (Sum.inr.inj hua); simp [Fin.val_last] at this; omega
                · have := congrArg (fun p : Fin (K + 2) × Fin 6 => p.1.val) (Sum.inr.inj hua); simp [Fin.val_last] at this; omega
              subst ha1
              have hb9 : b = 9 := (t6_leafEdge_1_nbrs b).mp hle
              subst hb9
              have hbp : p0 = TileTree.bridgePartner T k := by
                have h1' := Sum.inr.inj hua
                exact Prod.ext
                  (Fin.ext (by have hv := congrArg (fun p : Fin (K + 2) × Fin 6 => p.1.val) h1'; simpa [p0] using hv))
                  (congrArg (fun p : Fin (K + 2) × Fin 6 => p.2) h1')
              right; exact ⟨hbp, hvb⟩
          rcases hnbr_class v1 h1 with ⟨v1', hv1', ha1, rfl, hne1⟩ | ⟨hbp1, rfl⟩ <;>
          rcases hnbr_class v2 h2 with ⟨v2', hv2', ha2, rfl, hne2⟩ | ⟨hbp2, rfl⟩
          · rw [hπ_lift v1' hne1, hπ_lift v2' hne2] at heq
            rw [IT'.int_nbr_inj p0 v1' v2' ha1 ha2 heq]
          · exfalso
            rw [hπ_lift v1' hne1, hπ_leaf 9, hφ9, ← hk_spec.2] at heq
            rw [hbp2] at ha1
            exact hne1 (IT'.int_nbr_inj (TileTree.bridgePartner T k) v1' _ ha1 (R.bridge_adj_w k).symm heq)
          · exfalso
            rw [hπ_lift v2' hne2, hπ_leaf 9, hφ9, ← hk_spec.2] at heq
            rw [hbp1] at ha2
            exact hne2 (IT'.int_nbr_inj (TileTree.bridgePartner T k) v2' _ ha2 (R.bridge_adj_w k).symm heq.symm)
          · rfl
        · have hlast : t = Fin.last (K + 1) := Fin.ext (by simp [Fin.val_last]; omega)
          subst hlast
          have hnbr_new : ∀ v : TileTree.Vert (K + 2),
              (TileTree.graph (.step T k)).Adj (.inr (Fin.last (K + 1), j)) v →
              ∃ b : Fin 12, v = TileTree.leafVert T k b := by
            intro v hv
            rcases (step_adj_iff T k _ v).mp hv with ⟨u', _, hu', _, _⟩ | ⟨a, b, _, _, hvb⟩
            · rw [← hleaf_int_eq j, pullVert_leafVert_ge3 T k ⟨6 + j.val, by have := j.isLt; omega⟩ (by dsimp only; omega)] at hu'
              cases hu'
            · exact ⟨b, hvb⟩
          obtain ⟨b1, rfl⟩ := hnbr_new v1 h1
          obtain ⟨b2, rfl⟩ := hnbr_new v2 h2
          rw [hπ_leaf b1, hπ_leaf b2] at heq
          rw [hφ_inj b1 b2 heq]
      int_nbr_surj := by
        intro ⟨t, j⟩ w hw
        by_cases ht : t.val < K + 1
        · let p0 : Fin (K + 1) × Fin 6 := (⟨t.val, ht⟩, j)
          have hpu : TileTree.pullVert k (.inr (t, j)) = some (.inr p0) := by
            dsimp only [TileTree.pullVert, p0]; simp [ht]
          rw [hπ_pull _ _ hpu] at hw
          obtain ⟨v', hadj', hv'⟩ := IT'.int_nbr_surj p0 w hw
          by_cases hvw : v' = .inl ⟨2 * k.val + 1, by omega⟩
          · rw [hvw] at hadj' hv'
            rcases R.bridge_w_nbrs k (.inr p0) hadj'.symm with h | h | h
            · cases h
            · cases h
            · have hp_eq := Sum.inr.inj h
              have hu_L1 : (.inr (t, j) : TileTree.Vert (K + 2)) = TileTree.leafVert T k 1 := by
                rw [leafVert_1, ← hp_eq]; rfl
              refine ⟨TileTree.leafVert T k 9, ?_, ?_⟩
              · rw [hu_L1]
                exact (step_adj_iff T k _ _).mpr (Or.inr ⟨1, 9, by decide, rfl, rfl⟩)
              · change π (.inl ⟨2 * k.val + 1, by omega⟩) = w at hv'
                rw [hπ_leaf 9, hφ9, ← hk_spec.2, hv']
          · refine ⟨liftVert k v', ?_, (hπ_lift v' hvw).trans hv'⟩
            exact (step_adj_iff T k _ _).mpr (Or.inl ⟨.inr p0, v', hpu, pullVert_liftVert k v' hvw, hadj'⟩)
        · have hlast : t = Fin.last (K + 1) := Fin.ext (by simp [Fin.val_last]; omega)
          subst hlast
          rw [← hleaf_int_eq j, hπ_leaf] at hw
          obtain ⟨b, htb, hbw⟩ := (hφ_int j).2.2.2 w hw
          refine ⟨TileTree.leafVert T k b, ?_, (hπ_leaf b).trans hbw⟩
          rw [← hleaf_int_eq j]
          have hle : TileTree.leafEdgeBool ⟨6 + j.val, by have := j.isLt; omega⟩ b = true :=
            (t6_rot_leaf_full ⟨6 + j.val, by have := j.isLt; omega⟩ (by dsimp only; omega) b).trans htb
          exact (step_adj_iff T k _ _).mpr (Or.inr ⟨⟨6 + j.val, by have := j.isLt; omega⟩, b, hle, rfl, rfl⟩)
      int_rot := by
        intro ⟨t, j⟩ v h
        by_cases ht : t.val < K + 1
        · let p0 : Fin (K + 1) × Fin 6 := (⟨t.val, ht⟩, j)
          have hpu : TileTree.pullVert k (.inr (t, j)) = some (.inr p0) := by
            dsimp only [TileTree.pullVert, p0]; simp [ht]
          have hrot_step : (tileTreeRot (.step T k)).rot = stepRot R k := rfl
          rw [hrot_step]
          by_cases hL1 : (.inr (t, j) : TileTree.Vert (K + 2)) = TileTree.leafVert T k 1
          · -- Case 2: u = L1 = leafVert T k 1!
            have hp0_bp : p0 = TileTree.bridgePartner T k := by
              have h1' := Sum.inr.inj hL1
              exact Prod.ext
                (Fin.ext (by have hv := congrArg (fun p : Fin (K + 2) × Fin 6 => p.1.val) h1'; simpa [p0] using hv))
                (congrArg (fun p : Fin (K + 2) × Fin 6 => p.2) h1')
            rw [hp0_bp] at hpu
            rcases (step_adj_iff T k _ v).mp h with ⟨u', v', hu', hv', hadj'⟩ | ⟨a, b, hle, hua, hvb⟩
            · have hu_eq : u' = .inr (TileTree.bridgePartner T k) := Option.some.inj (hu'.symm.trans hpu)
              subst hu_eq
              have hlp := liftVert_pullVert k hv'
              have hv_eq : v = liftVert k v' := hlp.1.symm
              have hv_ne : v' ≠ .inl ⟨2 * k.val + 1, by omega⟩ := hlp.2
              have hstep := stepRot_next_L1_old R k hv_ne hadj' (hL1 ▸ hv_eq ▸ h)
              have hd_eq : ((stepRot R k).next ⟨(.inr (t, j), v), h⟩).snd =
                  ((stepRot R k).next ⟨(TileTree.leafVert T k 1, liftVert k v'), hL1 ▸ hv_eq ▸ h⟩).snd :=
                congrArg (fun d => d.snd) (congrArg (stepRot R k).next (Dart.ext _ _ (Prod.ext hL1 hv_eq)))
              rw [hd_eq, hstep, hπ_pull _ _ hpu, hv_eq, hπ_lift v' hv_ne]
              have hIT_rot : π ((R.rot.next ⟨(.inr (TileTree.bridgePartner T k), v'), hadj'⟩).snd) =
                  rotNext132 (π (.inr (TileTree.bridgePartner T k))) (π v') :=
                IT'.int_rot (TileTree.bridgePartner T k) v' hadj'
              split_ifs with hnxt_w
              · change (R.rot.next ⟨(.inr (TileTree.bridgePartner T k), v'), hadj'⟩).snd = .inl ⟨2 * k.val + 1, by omega⟩ at hnxt_w
                rw [hπ_leaf 9, hφ9, ← hk_spec.2, ← hnxt_w, hIT_rot]
              · rw [hπ_lift _ hnxt_w, hIT_rot]
            · have ha1 : a = 1 := by
                rw [hL1] at hua; exact (TileTree.leafVert_inj T k hua).symm
              subst ha1
              have hb9 : b = 9 := (t6_leafEdge_1_nbrs b).mp hle
              subst hb9
              have hd_eq : ((stepRot R k).next ⟨(.inr (t, j), v), h⟩).snd =
                  ((stepRot R k).next ⟨(TileTree.leafVert T k 1, TileTree.leafVert T k 9), hL1 ▸ hvb ▸ h⟩).snd :=
                congrArg (fun d => d.snd) (congrArg (stepRot R k).next (Dart.ext _ _ (Prod.ext hL1 hvb)))
              rw [hd_eq, stepRot_next_L1_9 R k (hL1 ▸ hvb ▸ h), hπ_leaf 2, hπ_pull _ _ hpu, hvb, hπ_leaf 9,
                hk_spec.1, hφ9, hφ2_rot]
          · -- Case 1: old interior vertex u ≠ L1!
            have hne0 : (.inr (t, j) : TileTree.Vert (K + 2)) ≠ TileTree.leafVert T k 0 := by
              intro he; rw [leafVert_0] at he; unfold liftVert at he; dsimp only at he; split_ifs at he
            have hne2 : (.inr (t, j) : TileTree.Vert (K + 2)) ≠ TileTree.leafVert T k 2 := by
              intro he; rw [leafVert_2] at he; unfold liftVert at he; dsimp only at he; split_ifs at he
            have hp0_ne_bp : p0 ≠ TileTree.bridgePartner T k := by
              intro heq; apply hL1; rw [leafVert_1, ← heq]; rfl
            rcases (step_adj_iff T k _ v).mp h with ⟨u', v', hu', hv', hadj'⟩ | ⟨a, b, hle, hua, _⟩
            · have hu_eq : u' = .inr p0 := Option.some.inj (hu'.symm.trans hpu)
              subst hu_eq
              have hlp := liftVert_pullVert k hv'
              have hv_eq : v = liftVert k v' := hlp.1.symm
              have hv_ne : v' ≠ .inl ⟨2 * k.val + 1, by omega⟩ := hlp.2
              have hd_eq : ((stepRot R k).next ⟨(.inr (t, j), v), h⟩).snd =
                  ((stepRot R k).next ⟨(.inr (t, j), liftVert k v'), hv_eq ▸ h⟩).snd := by
                have hd : (⟨(.inr (t, j), v), h⟩ : (TileTree.graph (.step T k)).Dart) =
                    ⟨(.inr (t, j), liftVert k v'), hv_eq ▸ h⟩ :=
                  Dart.ext _ _ (Prod.ext rfl hv_eq)
                exact congrArg (fun d => ((stepRot R k).next d).snd) hd
              rw [hd_eq, stepRot_next_old R k hpu hne0 hL1 hne2 hadj' (hv_eq ▸ h)]
              have hnxt_ne : (R.rot.next ⟨(.inr p0, v'), hadj'⟩).snd ≠ .inl ⟨2 * k.val + 1, by omega⟩ := by
                intro he
                have hadj_nxt := (R.rot.next ⟨(.inr p0, v'), hadj'⟩).adj
                rw [R.rot.next_fst, he] at hadj_nxt
                rcases R.bridge_w_nbrs k (.inr p0) hadj_nxt.symm with h' | h' | h'
                · cases h'
                · cases h'
                · exact hp0_ne_bp (Sum.inr.inj h')
              rw [hπ_lift _ hnxt_ne, hπ_pull _ _ hpu, hv_eq, hπ_lift v' hv_ne]
              exact IT'.int_rot p0 v' hadj'
            · exfalso
              fin_cases a
              · cases hua
              · exact hL1 hua
              · cases hua
              · cases hua
              · cases hua
              · cases hua
              · have := congrArg (fun p : Fin (K + 2) × Fin 6 => p.1.val) (Sum.inr.inj hua); simp [Fin.val_last] at this; omega
              · have := congrArg (fun p : Fin (K + 2) × Fin 6 => p.1.val) (Sum.inr.inj hua); simp [Fin.val_last] at this; omega
              · have := congrArg (fun p : Fin (K + 2) × Fin 6 => p.1.val) (Sum.inr.inj hua); simp [Fin.val_last] at this; omega
              · have := congrArg (fun p : Fin (K + 2) × Fin 6 => p.1.val) (Sum.inr.inj hua); simp [Fin.val_last] at this; omega
              · have := congrArg (fun p : Fin (K + 2) × Fin 6 => p.1.val) (Sum.inr.inj hua); simp [Fin.val_last] at this; omega
              · have := congrArg (fun p : Fin (K + 2) × Fin 6 => p.1.val) (Sum.inr.inj hua); simp [Fin.val_last] at this; omega
        · -- Case 3: new interior vertex t = Fin.last (K + 1)!
          have hlast : t = Fin.last (K + 1) := Fin.ext (by simp [Fin.val_last]; omega)
          subst hlast
          have hrot_step : (tileTreeRot (.step T k)).rot = stepRot R k := rfl
          rw [hrot_step]
          rcases (step_adj_iff T k _ v).mp h with ⟨_, _, hu', _, _⟩ | ⟨a, b, hle, hua, hvb⟩
          · rw [← hleaf_int_eq j, pullVert_leafVert_ge3 T k ⟨6 + j.val, by have := j.isLt; omega⟩ (by dsimp only; omega)] at hu'
            cases hu'
          · have ha_eq : a = ⟨6 + j.val, by have := j.isLt; omega⟩ := by
              rw [← hleaf_int_eq j] at hua; exact (TileTree.leafVert_inj T k hua).symm
            subst ha_eq
            have hd_eq : ((stepRot R k).next ⟨(.inr (Fin.last (K + 1), j), v), h⟩).snd =
                ((stepRot R k).next ⟨(TileTree.leafVert T k ⟨6 + j.val, by have := j.isLt; omega⟩, TileTree.leafVert T k b),
                  (hleaf_int_eq j).symm ▸ hvb ▸ h⟩).snd :=
              congrArg (fun d => d.snd) (congrArg (stepRot R k).next (Dart.ext _ _ (Prod.ext (hleaf_int_eq j).symm hvb)))
            rw [hd_eq, stepRot_next_new R k ⟨6 + j.val, by have := j.isLt; omega⟩ b (by dsimp only; omega)
              (leafEdgeBool_imp_t6AdjBool _ b hle) _, hπ_leaf, ← hleaf_int_eq j, hπ_leaf, hvb, hπ_leaf]
            exact ((hφ_int j).2.2.1 b (leafEdgeBool_imp_t6AdjBool _ b hle)).symm
      outer_even := by
        intro j
        by_cases hj1 : j.val ≤ k.val
        · have hp : TileTree.pullVert k (.inl ⟨2 * j.val, by omega⟩) =
              some (.inl ⟨2 * j.val, by omega⟩) := by
            dsimp only [TileTree.pullVert]; simp [show 2 * j.val ≤ 2 * k.val by omega]
          rw [hπ_pull _ _ hp]
          exact IT'.outer_even ⟨j.val, by have := k.isLt; omega⟩
        · by_cases hj2 : j.val = k.val + 1
          · have heq : (.inl ⟨2 * j.val, by omega⟩ : TileTree.Vert (K + 2)) = TileTree.leafVert T k 4 :=
              congrArg Sum.inl (Fin.ext (by dsimp only [TileTree.leafVert]; omega))
            rw [heq, hπ_leaf 4]; exact hφ4_lt
          · have hp : TileTree.pullVert k (.inl ⟨2 * j.val, by omega⟩) =
                some (.inl ⟨2 * (j.val - 1), by omega⟩) := by
              dsimp only [TileTree.pullVert]
              have hgt1 : ¬ (2 * j.val ≤ 2 * k.val) := by omega
              have hgt2 : ¬ (2 * j.val ≤ 2 * k.val + 3) := by omega
              simp only [hgt1, hgt2, ↓reduceDIte]
              congr 2; apply Fin.ext; dsimp only; omega
            rw [hπ_pull _ _ hp]
            exact IT'.outer_even ⟨j.val - 1, by have := j.isLt; omega⟩
      outer_odd := by
        intro j
        have hold_not_G : ∀ j_old : Fin ((K + 1) + 2), j_old ≠ k →
            let p1 := π (.inr (TileTree.bridgePartner T j_old))
            let p2 := π (.inl ⟨2 * j_old.val + 1, by omega⟩)
            ∃ e : Fin 30,
              (icoEdgeBridgeVerts e = (p1, p2) ∨ icoEdgeBridgeVerts e = (p2, p1)) ∧
              ¬ G.Adj (tileOfVert p1) (tileOfVert p2) := by
          intro j_old hne_k
          obtain ⟨e, he, hnotG'⟩ := IT'.outer_odd j_old
          refine ⟨e, he, ?_⟩
          intro hG
          have hf1_S' : tileOfVert (π (.inr (TileTree.bridgePartner T j_old))) ∈ S' := by
            rw [IT'.int_tile]; exact IT'.tileAt_mem _
          have hf1_ne : tileOfVert (π (.inr (TileTree.bridgePartner T j_old))) ≠ f_leaf :=
            (Finset.mem_erase.mp hf1_S').1
          by_cases hf2_eq : tileOfVert (π (.inl ⟨2 * j_old.val + 1, by omega⟩)) = f_leaf
          · have hf1_eq : tileOfVert (π (.inr (TileTree.bridgePartner T j_old))) = f_par :=
              huniq_leaf _ (hf2_eq ▸ hG.symm)
            have hst_e := g132_icoEdge_props e
            have ht_e1 : tileOfVert (icoEdgeBridgeVerts e).1 = (icoEdgeTiles e).1 := hst_e.2.2.1
            have ht_e2 : tileOfVert (icoEdgeBridgeVerts e).2 = (icoEdgeTiles e).2 := hst_e.2.2.2
            have he_tiles : icoEdgeTiles e = (f_par, f_leaf) ∨ icoEdgeTiles e = (f_leaf, f_par) := by
              rcases he with he1 | he2
              · left
                have h1 := congrArg Prod.fst he1; dsimp only at h1
                have h2 := congrArg Prod.snd he1; dsimp only at h2
                exact Prod.ext (by rw [← ht_e1, h1, hf1_eq]) (by rw [← ht_e2, h2, hf2_eq])
              · right
                have h1 := congrArg Prod.fst he2; dsimp only at h1
                have h2 := congrArg Prod.snd he2; dsimp only at h2
                exact Prod.ext (by rw [← ht_e1, h1, hf2_eq]) (by rw [← ht_e2, h2, hf1_eq])
            have he_eq : e = e_glue := icoEdgeTiles_unique_edge e e_glue (by
              rcases he_tiles with h1 | h2 <;> rcases he_spec with h1' | h2'
              · left; exact h1.trans h1'.symm
              · right; rw [h1, h2']; rfl
              · right; rw [h2, h1']; rfl
              · left; exact h2.trans h2'.symm)
            subst he_eq
            have ht_g1 : tileOfVert (icoEdgeBridgeVerts e_glue).1 = (icoEdgeTiles e_glue).1 := hst_glue.2.2.1
            have ht_g2 : tileOfVert (icoEdgeBridgeVerts e_glue).2 = (icoEdgeTiles e_glue).2 := hst_glue.2.2.2
            have hp12 : π (.inr (TileTree.bridgePartner T j_old)) = p_par ∧
                π (.inl ⟨2 * j_old.val + 1, by omega⟩) = p_leaf := by
              rcases he with he1 | he2
              · have h1 := congrArg Prod.fst he1; dsimp only at h1
                have h2 := congrArg Prod.snd he1; dsimp only at h2
                have hdir : dir = true := by
                  dsimp only [dir]
                  rw [decide_eq_true_eq]
                  exact Prod.ext (by rw [← ht_g1, h1, hf1_eq]) (by rw [← ht_g2, h2, hf2_eq])
                exact ⟨by dsimp only [p_par]; rw [hdir]; exact h1.symm,
                       by dsimp only [p_leaf]; rw [hdir]; exact h2.symm⟩
              · have h1 := congrArg Prod.fst he2; dsimp only at h1
                have h2 := congrArg Prod.snd he2; dsimp only at h2
                have hdir : dir = false := by
                  dsimp only [dir]
                  rw [decide_eq_false_iff_not]
                  intro heq
                  have hf1 := congrArg Prod.fst heq; dsimp only at hf1
                  have ht1 := ht_g1; rw [h1, hf2_eq, hf1] at ht1
                  exact hne_lp ht1
                exact ⟨by dsimp only [p_par]; rw [hdir]; exact h2.symm,
                       by dsimp only [p_leaf]; rw [hdir]; exact h1.symm⟩
            have hbp_eq : TileTree.bridgePartner T j_old = TileTree.bridgePartner T k :=
              IT'.int_inj _ _ (hp12.1.trans hk_spec.1.symm)
            have hw_eq := IT'.int_nbr_inj (TileTree.bridgePartner T k)
              (.inl ⟨2 * j_old.val + 1, by omega⟩) (.inl ⟨2 * k.val + 1, by omega⟩)
              (hbp_eq ▸ (R.bridge_adj_w j_old).symm) (R.bridge_adj_w k).symm
              (hp12.2.trans hk_spec.2.symm)
            apply hne_k
            apply Fin.ext
            have := congrArg Fin.val (Sum.inl.inj hw_eq); dsimp only at this; omega
          · exact hnotG' ⟨hG, hf1_ne, hf2_eq⟩
        by_cases hj_lt : j.val < k.val
        · have hbp : TileTree.bridgePartner (TileTree.step T k) j =
              ((TileTree.bridgePartner T ⟨j.val, by have := k.isLt; omega⟩).1.castSucc,
               (TileTree.bridgePartner T ⟨j.val, by have := k.isLt; omega⟩).2) := by
            change (if hj_lt : j.val < k.val then _ else _) = _
            simp only [hj_lt, ↓reduceDIte]
          have hp1 : TileTree.pullVert k (.inr (TileTree.bridgePartner (TileTree.step T k) j)) =
              some (.inr (TileTree.bridgePartner T ⟨j.val, by have := k.isLt; omega⟩)) := by
            rw [hbp]; dsimp only [TileTree.pullVert]; simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
          have hp2 : TileTree.pullVert k (.inl ⟨2 * j.val + 1, by omega⟩) =
              some (.inl ⟨2 * j.val + 1, by omega⟩) := by
            dsimp only [TileTree.pullVert]; simp [show 2 * j.val + 1 ≤ 2 * k.val by omega]
          dsimp only
          rw [hπ_pull _ _ hp1, hπ_pull _ _ hp2]
          exact hold_not_G ⟨j.val, by have := k.isLt; omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        · by_cases hj_eq : j.val = k.val
          · have hbp : (.inr (TileTree.bridgePartner (TileTree.step T k) j) : TileTree.Vert (K + 2)) =
                TileTree.leafVert T k 11 := by
              have h1 : TileTree.bridgePartner (TileTree.step T k) j = (Fin.last (K + 1), 5) := by
                change (if h1 : j.val < k.val then _ else if h2 : j.val = k.val then _ else _) = _
                rw [dite_eq_right hj_lt, dite_eq_left hj_eq]
              rw [h1]; rfl
            have hw : (.inl ⟨2 * j.val + 1, by omega⟩ : TileTree.Vert (K + 2)) =
                TileTree.leafVert T k 5 :=
              congrArg Sum.inl (Fin.ext (by dsimp only [TileTree.leafVert]; omega))
            dsimp only
            rw [hbp, hw, hπ_leaf 11, hπ_leaf 5]
            obtain ⟨e1, he1, hne1⟩ := hφ_br1
            refine ⟨e1, he1, fun hG => hne1 ?_⟩
            have ht11 : tileOfVert (φ 11) = f_leaf := (hφ_int 5).2.1
            rw [ht11] at hG
            exact huniq_leaf _ hG
          · by_cases hj_eq1 : j.val = k.val + 1
            · have hbp : (.inr (TileTree.bridgePartner (TileTree.step T k) j) : TileTree.Vert (K + 2)) =
                  TileTree.leafVert T k 10 := by
                have h1 : TileTree.bridgePartner (TileTree.step T k) j = (Fin.last (K + 1), 4) := by
                  change (if h1 : j.val < k.val then _ else if h2 : j.val = k.val then _ else if h3 : j.val = k.val + 1 then _ else _) = _
                  rw [dite_eq_right hj_lt, dite_eq_right hj_eq, dite_eq_left hj_eq1]
                rw [h1]; rfl
              have hw : (.inl ⟨2 * j.val + 1, by omega⟩ : TileTree.Vert (K + 2)) =
                  TileTree.leafVert T k 3 :=
                congrArg Sum.inl (Fin.ext (by dsimp only [TileTree.leafVert]; omega))
              dsimp only
              rw [hbp, hw, hπ_leaf 10, hπ_leaf 3]
              obtain ⟨e2, he2, hne2⟩ := hφ_br2
              refine ⟨e2, he2, fun hG => hne2 ?_⟩
              have ht10 : tileOfVert (φ 10) = f_leaf := (hφ_int 4).2.1
              rw [ht10] at hG
              exact huniq_leaf _ hG
            · have hbp : TileTree.bridgePartner (TileTree.step T k) j =
                  ((TileTree.bridgePartner T ⟨j.val - 1, by have := j.isLt; omega⟩).1.castSucc,
                   (TileTree.bridgePartner T ⟨j.val - 1, by have := j.isLt; omega⟩).2) := by
                change (if h1 : j.val < k.val then _ else if h2 : j.val = k.val then _ else if h3 : j.val = k.val + 1 then _ else _) = _
                simp only [hj_lt, hj_eq, hj_eq1, ↓reduceDIte]
              have hp1 : TileTree.pullVert k (.inr (TileTree.bridgePartner (TileTree.step T k) j)) =
                  some (.inr (TileTree.bridgePartner T ⟨j.val - 1, by have := j.isLt; omega⟩)) := by
                rw [hbp]; dsimp only [TileTree.pullVert]; simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
              have hp2 : TileTree.pullVert k (.inl ⟨2 * j.val + 1, by omega⟩) =
                  some (.inl ⟨2 * (j.val - 1) + 1, by omega⟩) := by
                dsimp only [TileTree.pullVert]
                have hgt1 : ¬ (2 * j.val + 1 ≤ 2 * k.val) := by omega
                have hgt2 : ¬ (2 * j.val + 1 ≤ 2 * k.val + 3) := by omega
                simp only [hgt1, hgt2, ↓reduceDIte]
                congr 2; apply Fin.ext; dsimp only; omega
              dsimp only
              rw [hπ_pull _ _ hp1, hπ_pull _ _ hp2]
              exact hold_not_G ⟨j.val - 1, by have := j.isLt; omega⟩
                (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) }

/-- **Inductive Tree-Peeling Compiler (`immersedTileTreeOfTree`)**:
Every nonempty connected acyclic tile subgraph `(S, G)` supported on icosahedral edges of `G132`
compiles into an `ImmersedTileTree S.card S G`! -/
noncomputable def immersedTileTreeOfTree :
    ∀ (n : ℕ) (S : Finset (Fin 20)) (G : SimpleGraph (Fin 20)),
      S.card = n → 1 ≤ n →
      G.IsAcyclic →
      (∀ u v : Fin 20, G.Adj u v → u ∈ S ∧ v ∈ S) →
      (∀ u v : Fin 20, G.Adj u v → ∃ e : Fin 30, icoEdgeTiles e = (u, v) ∨ icoEdgeTiles e = (v, u)) →
      (∀ u ∈ S, ∀ v ∈ S, G.Reachable u v) →
      ImmersedTileTree n S G
  | 0, _, _, _, hn1, _, _, _, _ => by omega
  | 1, S, G, hcard, _, _, hedge, _, _ => by
    have hex : ∃ f0 : Fin 20, S = {f0} := Finset.card_eq_one.mp hcard
    let f0 : Fin 20 := Classical.choose hex
    have hS : S = {f0} := Classical.choose_spec hex
    exact hS.symm ▸ immersedTileTreeBase f0 G (hS ▸ hedge)
  | K + 2, S, G, hcard, _, hacyc, hedge, hico, hconn => by
    classical
    have hleaf := finset_tree_has_leaf S G (by omega) hacyc hedge hconn
    let f_leaf : Fin 20 := Classical.choose hleaf
    have hf_leaf_spec := Classical.choose_spec hleaf
    have hf_leaf_mem : f_leaf ∈ S := hf_leaf_spec.1
    let f_par : Fin 20 := Classical.choose hf_leaf_spec.2
    have hf_par_spec := Classical.choose_spec hf_leaf_spec.2
    have hf_par_mem : f_par ∈ S := hf_par_spec.1
    have hadj_lp : G.Adj f_leaf f_par := hf_par_spec.2.1
    have huniq_leaf : ∀ w : Fin 20, G.Adj f_leaf w → w = f_par := hf_par_spec.2.2
    let S' : Finset (Fin 20) := S.erase f_leaf
    have hcard' : S'.card = K + 1 := by
      rw [Finset.card_erase_of_mem hf_leaf_mem, hcard]; omega
    let G' : SimpleGraph (Fin 20) :=
      { Adj := fun u v => G.Adj u v ∧ u ≠ f_leaf ∧ v ≠ f_leaf
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
    have hle' : G' ≤ G := fun _ _ h => h.1
    have hacyc' : G'.IsAcyclic := fun u c hc => hacyc (c.mapLe hle') (hc.mapLe hle')
    have hedge' : ∀ u v : Fin 20, G'.Adj u v → u ∈ S' ∧ v ∈ S' := fun u v h =>
      ⟨Finset.mem_erase.mpr ⟨h.2.1, (hedge u v h.1).1⟩,
       Finset.mem_erase.mpr ⟨h.2.2, (hedge u v h.1).2⟩⟩
    have hico' : ∀ u v : Fin 20, G'.Adj u v → ∃ e : Fin 30, icoEdgeTiles e = (u, v) ∨ icoEdgeTiles e = (v, u) :=
      fun u v h => hico u v h.1
    have hconn' : ∀ u ∈ S', ∀ v ∈ S', G'.Reachable u v := by
      intro u hu v hv
      have hu_ne : u ≠ f_leaf := (Finset.mem_erase.mp hu).1
      have hv_ne : v ≠ f_leaf := (Finset.mem_erase.mp hv).1
      obtain ⟨w⟩ := hconn u (Finset.mem_erase.mp hu).2 v (Finset.mem_erase.mp hv).2
      let p := w.toPath
      have hnot_mem : f_leaf ∉ p.val.support := by
        suffices hno : ∀ {a b : Fin 20} (q : G.Walk a b), q.IsPath → a ≠ f_leaf → b ≠ f_leaf → f_leaf ∉ q.support from
          hno p.val p.property hu_ne hv_ne
        intro a b q
        induction q with
        | nil => intro _ ha _ hm; simp only [Walk.support_nil, List.mem_singleton] at hm; exact ha hm.symm
        | @cons a x b hax q' ih =>
          intro hqp ha hb hm
          simp only [Walk.support_cons, List.mem_cons] at hm
          rcases hm with rfl | hm'
          · exact ha rfl
          · by_cases hx : x = f_leaf
            · subst hx
              cases q' with
              | nil => exact hb rfl
              | @cons _ y _ hxy q'' =>
                have ha_eq : a = f_par := huniq_leaf a hax.symm
                have hy_eq : y = f_par := huniq_leaf y hxy
                have hnd := hqp.support_nodup
                rw [Walk.support_cons, List.nodup_cons] at hnd
                have ha_mem : a ∈ (Walk.cons hxy q'').support := by
                  rw [ha_eq, ← hy_eq, Walk.support_cons, List.mem_cons]
                  right; exact Walk.start_mem_support q''
                exact hnd.1 ha_mem
            · exact ih hqp.of_cons hx hb hm'
      suffices hlift : ∀ {a b : Fin 20} (q : G.Walk a b), f_leaf ∉ q.support → G'.Reachable a b from
        hlift p.val hnot_mem
      intro a b q
      induction q with
      | nil => intro _; rfl
      | @cons a x b hax q' ih =>
        intro hnm
        have ha : a ≠ f_leaf := fun h => hnm (by simp [h])
        have hx : x ≠ f_leaf := fun h => hnm (by
          rw [Walk.support_cons, List.mem_cons]; right; subst h; exact Walk.start_mem_support q')
        have hstep : G'.Adj a x := ⟨hax, ha, hx⟩
        exact hstep.reachable.trans (ih (fun hm => hnm (by simp [hm])))
    exact immersedTileTreeStep K S G f_leaf f_par hf_leaf_mem hf_par_mem hadj_lp huniq_leaf hico
      (immersedTileTreeOfTree (K + 1) S' G' hcard' (by omega) hacyc' hedge' hico' hconn')

/-! ## 4. Annulus Compilation (`G132Deg14Disk.toTileTreeSubpatchAnnulus`) -/

/-- Triangle-stepping helper in `tileTreeRot T`: on any non-outer-ring dart `a → b` (in particular
whenever `a` or `b` is an interior vertex `.inr _`), if `rot.next (b → a) = (b → c)`, then `c` is
adjacent to `a` and `rot.next (c → b) = (c → a)`. -/
private theorem tileTreeRot_tri_step {K : ℕ} (T : TileTree K)
    {a b c : TileTree.Vert K}
    (hab : (TileTree.graph T).Adj a b)
    (hbc_adj : (TileTree.graph T).Adj b c)
    (hnot_out : ¬ isOuterRingDart a b)
    (hbc : ((tileTreeRot T).rot.next ⟨(b, a), hab.symm⟩).snd = c) :
    (TileTree.graph T).Adj c a ∧
    ((tileTreeRot T).rot.next ⟨(c, b), hbc_adj.symm⟩).snd = a := by
  let R := (tileTreeRot T).rot
  let d0 : (TileTree.graph T).Dart := ⟨(a, b), hab⟩
  have h3 : R.faceNext^[3] d0 = d0 := ((tileTreeRot T).inner_tri d0 hnot_out).1
  let d1 : (TileTree.graph T).Dart := ⟨(b, c), hbc_adj⟩
  have hd1 : R.faceNext d0 = d1 := by
    apply Dart.ext; apply Prod.ext
    · change (R.next ⟨(b, a), hab.symm⟩).fst = b
      rw [R.next_fst]
    · exact hbc
  let d2 := R.faceNext d1
  have hd2_eq : d2 = R.next ⟨(c, b), hbc_adj.symm⟩ := rfl
  have hd2_fst : d2.fst = c := by rw [hd2_eq, R.next_fst]
  have hd3_fst : (R.faceNext d2).fst = d2.snd := by
    change (R.next d2.symm).fst = d2.snd
    rw [R.next_fst]; rfl
  have hd3_eq : R.faceNext d2 = d0 := by
    have : R.faceNext (R.faceNext (R.faceNext d0)) = d0 := h3
    rwa [hd1] at this
  have hd2_snd : d2.snd = a := by
    rw [← hd3_fst, hd3_eq]
  refine ⟨?_, hd2_snd⟩
  have hadj := d2.adj
  rwa [hd2_fst, hd2_snd] at hadj

/-- Iterated `next` transport between `tileTreeRot T` and `tileTreeSphericalMap T`. -/
private theorem tileTreeFinRot_next_iter_toProd {K : ℕ} (T : TileTree K) (m : ℕ)
    (d : (TileTree.graph T).Dart)
    (dFin : (tileTreeSphericalMap T).Dart)
    (hd : dFin.toProd = (vertEquivFin K d.fst, vertEquivFin K d.snd)) :
    ((tileTreeSphericalMap T).rotation.next^[m] dFin).toProd =
      (vertEquivFin K ((tileTreeRot T).rot.next^[m] d).fst,
       vertEquivFin K ((tileTreeRot T).rot.next^[m] d).snd) := by
  induction m generalizing d dFin with
  | zero => exact hd
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    apply ih ((tileTreeRot T).rot.next d) ((tileTreeSphericalMap T).rotation.next dFin)
    apply Prod.ext
    · change ((tileTreeSphericalMap T).rotation.next dFin).fst = vertEquivFin K ((tileTreeRot T).rot.next d).fst
      rw [(tileTreeSphericalMap T).rotation.next_fst, (tileTreeRot T).rot.next_fst]
      exact congrArg Prod.fst hd
    · change ((tileTreeFinRot T).next dFin).snd = vertEquivFin K ((tileTreeRot T).rot.next d).snd
      rw [tileTreeFinRot_next_eq T dFin]
      refine congrArg (vertEquivFin K) (congrArg (fun x => ((tileTreeRot T).rot.next x).snd) ?_)
      apply Dart.ext; apply Prod.ext
      · change (vertEquivFin K).symm dFin.fst = d.fst
        rw [congrArg Prod.fst hd, Equiv.symm_apply_apply]
      · change (vertEquivFin K).symm dFin.snd = d.snd
        rw [congrArg Prod.snd hd, Equiv.symm_apply_apply]

/-- Helper: `D.ρ (t % r + k) = D.ρ (t + k)`. -/
private theorem G132Deg14Disk.per_mod_add {r : ℕ} (D : G132Deg14Disk r) (t k : ℕ) :
    D.ρ (t % r + k) = D.ρ (t + k) := by
  rw [← D.per_mod (t % r + k), ← D.per_mod (t + k), Nat.mod_add_mod]

/-- Helper: `G132Deg14Disk` compiles into an immersed `TileTree` on `K := (diskTiles D).card` tiles! -/
noncomputable def G132Deg14Disk.immersedTree {r : ℕ} (D : G132Deg14Disk r) :
    ImmersedTileTree (diskTiles D).card (diskTiles D) (diskBridgeGraph D) :=
  immersedTileTreeOfTree (diskTiles D).card (diskTiles D) (diskBridgeGraph D) rfl
    (Finset.card_pos.mpr (diskTiles_nonempty D))
    (diskBridgeGraph_acyclic D)
    (fun _ _ h => diskBridgeAdj_mem_tiles D h)
    (fun _ _ ⟨e, he, _, _⟩ => ⟨e, he⟩)
    (fun _ h1 _ h2 => diskBridgeGraph_connected D h1 h2)

/-- Helper: lift the disk boundary ring `D.ρ` and its cyclic interior sectors into
`TileTree.Vert K` along `D.immersedTree`, and identify every exterior boundary neighbor of `I_T`
with a lifted ring vertex `u_T t`. -/
private theorem g132_disk_ring_lift {r : ℕ} (D : G132Deg14Disk r)
    (I_T : Finset (Fin (diskTiles D).card × Fin 6))
    (hI_T : I_T = Finset.univ.filter fun p => D.immersedTree.π (.inr p) ∈ D.I)
    (htile_of_mem : ∀ v : Fin 132, v ∈ D.I → tileOfVert v ∈ diskTiles D)
    (hsep_boundary : ∀ (u v : TileTree.Vert (diskTiles D).card),
      (TileTree.graph D.immersedTree.T).Adj u v →
      (∃ p ∈ I_T, u = .inr p) → (∀ q ∈ I_T, v ≠ .inr q) → D.immersedTree.π v ∉ D.I) :
    ∃ (u_T : ℕ → TileTree.Vert (diskTiles D).card)
      (hadj : ∀ t : ℕ, (TileTree.graph D.immersedTree.T).Adj (u_T t) (u_T (t + 1))),
      (∀ t : ℕ, D.immersedTree.π (u_T t) = D.ρ t) ∧
      (∀ t : ℕ, u_T (t + r) = u_T t) ∧
      (∀ t : ℕ, ∀ p ∈ I_T, u_T t ≠ .inr p) ∧
      (∀ t : ℕ, ∃ m : ℕ, 2 ≤ m ∧
        (∀ j, 0 < j → j < m → ∃ p ∈ I_T,
          ((tileTreeRot D.immersedTree.T).rot.next^[j] ⟨(u_T (t + 1), u_T t), (hadj t).symm⟩).snd = .inr p) ∧
        ((tileTreeRot D.immersedTree.T).rot.next^[m] ⟨(u_T (t + 1), u_T t), (hadj t).symm⟩).snd = u_T (t + 2)) ∧
      (∀ (p : Fin (diskTiles D).card × Fin 6) (v : TileTree.Vert (diskTiles D).card),
        p ∈ I_T → (∀ q ∈ I_T, v ≠ .inr q) → (TileTree.graph D.immersedTree.T).Adj (.inr p) v →
        ∃ t : Fin r, v = u_T t.val ∧ D.immersedTree.π v = D.ρ t.val) := by
  classical
  subst hI_T
  let K := (diskTiles D).card
  let IT := D.immersedTree
  let T := IT.T
  let π := IT.π
  let R := (tileTreeRot T).rot
  let I_T : Finset (Fin K × Fin 6) := Finset.univ.filter fun p => π (.inr p) ∈ D.I
  let liftInt (y : Fin 132) (hy : y ∈ D.I) : Fin K × Fin 6 :=
    Classical.choose (IT.int_surj y (D.hub_avoid hy) (htile_of_mem y hy))
  have hliftInt_eq : ∀ (y : Fin 132) (hy : y ∈ D.I), IT.π (.inr (liftInt y hy)) = y :=
    fun y hy => Classical.choose_spec (IT.int_surj y (D.hub_avoid hy) (htile_of_mem y hy))
  have hliftInt_mem : ∀ (y : Fin 132) (hy : y ∈ D.I), liftInt y hy ∈ I_T := fun y hy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change IT.π (.inr (liftInt y hy)) ∈ D.I; rw [hliftInt_eq y hy]; exact hy⟩
  have hliftInt_uniq : ∀ (y : Fin 132) (hy : y ∈ D.I) (p : Fin K × Fin 6), IT.π (.inr p) = y → p = liftInt y hy :=
    fun y hy p hp => IT.int_inj p (liftInt y hy) (hp.trans (hliftInt_eq y hy).symm)
  let vLeft (t : ℕ) : Fin 132 := (R132.next ⟨(D.ρ (t + 1), D.ρ t), (D.ring_adj t).symm⟩).snd
  have hvLeft_mem : ∀ t : ℕ, vLeft t ∈ D.I := by
    intro t
    obtain ⟨m, hm2, _, hmid, _⟩ := D.ring_sector t
    have h1 := hmid 1 (by omega) (by omega)
    simpa only [Function.iterate_one] using h1
  have hvLeft_mod : ∀ t : ℕ, vLeft (t % r) = vLeft t := by
    intro t
    change rotNext132 (D.ρ (t % r + 1)) (D.ρ (t % r)) = rotNext132 (D.ρ (t + 1)) (D.ρ t)
    rw [D.per_mod_add t 1, D.per_mod t]
  let pLeft (t : ℕ) : Fin K × Fin 6 := liftInt (vLeft t) (hvLeft_mem t)
  have hpLeft_π : ∀ t : ℕ, IT.π (.inr (pLeft t)) = vLeft t :=
    fun t => hliftInt_eq (vLeft t) (hvLeft_mem t)
  have hpLeft_mod : ∀ t : ℕ, pLeft (t % r) = pLeft t := by
    intro t
    exact hliftInt_uniq (vLeft t) (hvLeft_mem t) (pLeft (t % r)) ((hpLeft_π (t % r)).trans (hvLeft_mod t))
  have hvLeft_adj_rho0 : ∀ t : ℕ, G132.Adj (vLeft t) (D.ρ t) := fun t =>
    (R132_next_adj (D.ρ (t + 1)) (D.ρ t) (D.ring_adj t).symm).1.symm
  have hvLeft_adj_rho1 : ∀ t : ℕ, G132.Adj (vLeft t) (D.ρ (t + 1)) := fun t => by
    have h := (R132.next ⟨(D.ρ (t + 1), D.ρ t), (D.ring_adj t).symm⟩).adj
    rw [R132.next_fst] at h; exact h.symm
  -- Define u_T t := the unique neighbor of .inr (pLeft (t % r)) in T mapping to D.ρ (t % r)!
  let u_T (t : ℕ) : TileTree.Vert K :=
    Classical.choose (IT.int_nbr_surj (pLeft (t % r)) (D.ρ (t % r))
      ((hpLeft_π (t % r)).symm ▸ hvLeft_adj_rho0 (t % r)))
  have hu_T_adj_pL : ∀ t : ℕ, (TileTree.graph T).Adj (.inr (pLeft t)) (u_T t) := fun t => by
    have h : (TileTree.graph T).Adj (.inr (pLeft (t % r))) (u_T t) :=
      (Classical.choose_spec (IT.int_nbr_surj (pLeft (t % r)) (D.ρ (t % r))
        ((hpLeft_π (t % r)).symm ▸ hvLeft_adj_rho0 (t % r)))).1
    rwa [hpLeft_mod t] at h
  have hu_T_π : ∀ t : ℕ, IT.π (u_T t) = D.ρ t := fun t =>
    (Classical.choose_spec (IT.int_nbr_surj (pLeft (t % r)) (D.ρ (t % r))
      ((hpLeft_π (t % r)).symm ▸ hvLeft_adj_rho0 (t % r)))).2.trans (D.per_mod t)
  have hu_T_per : ∀ t : ℕ, u_T (t + r) = u_T t := fun t => by
    have hmod : (t + r) % r = t % r := Nat.add_mod_right t r
    dsimp only [u_T]
    congr 1
    simp only [hmod]
  have hu_T_not_I : ∀ t : ℕ, ∀ p ∈ I_T, u_T t ≠ .inr p := fun t p hp h => by
    have hmem : IT.π (.inr p) ∈ D.I := (Finset.mem_filter.mp hp).2
    rw [← h, hu_T_π t] at hmem
    exact D.ring_disjoint t hmem
  have hR_iter_fst : ∀ (n : ℕ) (d : (TileTree.graph T).Dart), (R.next^[n] d).fst = d.fst := fun n => by
    induction n with
    | zero => intro d; rfl
    | succ n ihn => intro d; rw [Function.iterate_succ_apply', R.next_fst]; exact ihn d
  -- Step-by-step sector lifting around D.ρ (t + 1) (Steps A, B, C, D)!
  have hsector_lift_AC : ∀ (t : ℕ) (m : ℕ), 2 ≤ m →
      (R132.next^[m] ⟨(D.ρ (t + 1), D.ρ t), (D.ring_adj t).symm⟩).snd = D.ρ (t + 2) →
      ∀ (hmid : ∀ j, 0 < j → j < m → (R132.next^[j] ⟨(D.ρ (t + 1), D.ρ t), (D.ring_adj t).symm⟩).snd ∈ D.I),
      ∃ (hadj : (TileTree.graph T).Adj (u_T (t + 1)) (u_T t)),
        (∀ j (hj0 : 0 < j) (hjm : j < m),
          let y := (R132.next^[j] ⟨(D.ρ (t + 1), D.ρ t), (D.ring_adj t).symm⟩).snd
          (TileTree.graph T).Adj (u_T (t + 1)) (.inr (liftInt y (hmid j hj0 hjm))) ∧
          (R.next^[j] ⟨(u_T (t + 1), u_T t), hadj⟩).snd = .inr (liftInt y (hmid j hj0 hjm))) ∧
        (TileTree.graph T).Adj (.inr (pLeft t)) (u_T (t + 1)) := by
    intro t m hm2 hm_eq hmid
    let d0 : G132.Dart := ⟨(D.ρ (t + 1), D.ρ t), (D.ring_adj t).symm⟩
    let y (j : ℕ) : Fin 132 := (R132.next^[j] d0).snd
    let x (j : ℕ) (hj0 : 0 < j) (hjm : j < m) : TileTree.Vert K := .inr (liftInt (y j) (hmid j hj0 hjm))
    have hx1 : x 1 (by omega) (by omega) = .inr (pLeft t) :=
      congrArg Sum.inr (hliftInt_uniq (vLeft t) (hvLeft_mem t) (liftInt (y 1) (hmid 1 (by omega) (by omega)))
        ((hliftInt_eq (y 1) (hmid 1 (by omega) (by omega))).trans (by simp [y, vLeft, d0])))
    -- Let w0 be the unique neighbor of .inr (pLeft t) in T mapping to D.ρ (t + 1)!
    obtain ⟨w0, hadj_pL_w0, hw0_π⟩ := IT.int_nbr_surj (pLeft t) (D.ρ (t + 1))
      ((hpLeft_π t).symm ▸ hvLeft_adj_rho1 t)
    -- Step A: Adj w0 (u_T t) AND (R.next ⟨(w0, u_T t), _⟩).snd = .inr (pLeft t) = x 1!
    have hrot_x1_w0 : (R.next ⟨(.inr (pLeft t), w0), hadj_pL_w0⟩).snd = u_T t := by
      have hr : IT.π ((R.next ⟨(.inr (pLeft t), w0), hadj_pL_w0⟩).snd) =
          rotNext132 (IT.π (.inr (pLeft t))) (IT.π w0) := IT.int_rot (pLeft t) w0 hadj_pL_w0
      have htri := (R132_tri_corner (D.ρ (t + 1)) (D.ρ t) (D.ring_adj t).symm).2
      have htr2 : rotNext132 (vLeft t) (D.ρ (t + 1)) = D.ρ t := htri
      rw [hpLeft_π t, hw0_π, htr2, ← hu_T_π t] at hr
      have hadj_nxt := (R.next ⟨(.inr (pLeft t), w0), hadj_pL_w0⟩).adj
      rw [R.next_fst] at hadj_nxt
      exact IT.int_nbr_inj (pLeft t) _ (u_T t) hadj_nxt (hu_T_adj_pL t) hr
    have htriA1 := tileTreeRot_tri_step T hadj_pL_w0.symm (hu_T_adj_pL t)
      (fun ⟨_, _, h⟩ => by cases h) hrot_x1_w0
    have hadj_w0_u0 : (TileTree.graph T).Adj w0 (u_T t) := htriA1.1.symm
    have htriA2 := tileTreeRot_tri_step T (hu_T_adj_pL t) hadj_w0_u0.symm
      (fun ⟨_, h, _⟩ => by cases h) htriA1.2
    have hnext_w0_u0 : (R.next ⟨(w0, u_T t), hadj_w0_u0⟩).snd = .inr (pLeft t) := htriA2.2
    -- Step B: Induct on j (1 ≤ j < m): Adj w0 (x j) AND (R.next^[j] ⟨(w0, u_T t), _⟩).snd = x j!
    have hwalk_B : ∀ j (hj0 : 0 < j) (hjm : j < m),
        (TileTree.graph T).Adj w0 (x j hj0 hjm) ∧
        (R.next^[j] ⟨(w0, u_T t), hadj_w0_u0⟩).snd = x j hj0 hjm := by
      intro j
      induction j with
      | zero => intro hj0; omega
      | succ j ih =>
        intro hj0 hjm
        by_cases hj : j = 0
        · subst hj
          rw [hx1, Function.iterate_one]
          exact ⟨hadj_pL_w0.symm, hnext_w0_u0⟩
        · obtain ⟨hadj_wj, hstep_j⟩ := ih (by omega) (by omega)
          let pj := liftInt (y j) (hmid j (by omega) (by omega))
          let pj1 := liftInt (y (j + 1)) (hmid (j + 1) hj0 hjm)
          let dj := R132.next^[j] d0
          have hdj_fst : dj.fst = D.ρ (t + 1) := R132_next_iter_fst j d0
          have hyj1 : y (j + 1) = rotNext132 (D.ρ (t + 1)) (y j) := by
            change (R132.next^[j + 1] d0).snd = _
            rw [Function.iterate_succ_apply']
            change rotNext132 dj.fst dj.snd = _
            rw [hdj_fst]
          have hna := R132_next_adj dj.fst dj.snd dj.adj
          have hadj_yy : G132.Adj (y j) (y (j + 1)) := by
            have h1 : G132.Adj dj.snd (R132.next dj).snd := hna.1
            have h2 : (R132.next dj).snd = y (j + 1) := by
              change (R132.next (R132.next^[j] d0)).snd = (R132.next^[j + 1] d0).snd
              rw [Function.iterate_succ_apply']
            rwa [h2] at h1
          have hrot_yy : rotNext132 (y j) (y (j + 1)) = D.ρ (t + 1) := by
            have h2 := hna.2; rw [hdj_fst] at h2; rwa [hyj1]
          -- Lift y (j + 1) as a neighbor z of .inr pj; since y (j + 1) ∈ D.I, z MUST be .inr pj1!
          have hpj_π : IT.π (.inr pj) = y j := hliftInt_eq (y j) (hmid j (by omega) (by omega))
          have hpj1_π : IT.π (.inr pj1) = y (j + 1) := hliftInt_eq (y (j + 1)) (hmid (j + 1) hj0 hjm)
          obtain ⟨z, hadj_pj_z, hz_π⟩ := IT.int_nbr_surj pj (y (j + 1))
            (hpj_π.symm ▸ hadj_yy)
          have hz_eq : z = .inr pj1 := by
            by_contra hne
            have hz_not_IT : ∀ q ∈ I_T, z ≠ .inr q := by
              intro q hq hzq
              subst hzq
              exact hne (congrArg Sum.inr (hliftInt_uniq (y (j + 1)) (hmid (j + 1) hj0 hjm) q hz_π))
            exact hsep_boundary (.inr pj) z hadj_pj_z ⟨pj, hliftInt_mem (y j) (hmid j (by omega) (by omega)), rfl⟩ hz_not_IT
              (by change IT.π z ∈ D.I; rw [hz_π]; exact hmid (j + 1) hj0 hjm)
          subst hz_eq
          have hrot_pj : (R.next ⟨(.inr pj, .inr pj1), hadj_pj_z⟩).snd = w0 := by
            have hr : IT.π ((R.next ⟨(.inr pj, .inr pj1), hadj_pj_z⟩).snd) =
                rotNext132 (IT.π (.inr pj)) (IT.π (.inr pj1)) := IT.int_rot pj (.inr pj1) hadj_pj_z
            rw [hpj_π, hpj1_π, hrot_yy, ← hw0_π] at hr
            have hadj_nxt := (R.next ⟨(.inr pj, .inr pj1), hadj_pj_z⟩).adj
            rw [R.next_fst] at hadj_nxt
            exact IT.int_nbr_inj pj _ w0 hadj_nxt hadj_wj.symm hr
          have htriB := tileTreeRot_tri_step T hadj_pj_z.symm hadj_wj.symm
            (fun ⟨_, h, _⟩ => by cases h) hrot_pj
          refine ⟨htriB.1, ?_⟩
          rw [Function.iterate_succ_apply']
          have hd_eq : R.next^[j] ⟨(w0, u_T t), hadj_w0_u0⟩ = ⟨(w0, .inr pj), hadj_wj⟩ := by
            apply Dart.ext; apply Prod.ext
            · exact hR_iter_fst j _
            · exact hstep_j
          rw [hd_eq]
          exact htriB.2
    -- Step C: Identify w0 = u_T (t + 1) using x (m - 1) = .inr (pLeft (t + 1))!
    have hlast_y : y (m - 1) = vLeft (t + 1) := by
      let dLast := R132.next^[m - 1] d0
      have hlast_fst : dLast.fst = D.ρ (t + 1) := R132_next_iter_fst (m - 1) d0
      have hnxt_m : (R132.next dLast).snd = D.ρ (t + 2) := by
        have h := hm_eq
        rw [show m = (m - 1) + 1 by omega, Function.iterate_succ_apply'] at h
        exact h
      have hcorner := (R132_tri_corner dLast.fst dLast.snd dLast.adj).2
      change rotNext132 dLast.fst dLast.snd = D.ρ (t + 2) at hnxt_m
      rw [hnxt_m, hlast_fst] at hcorner
      exact hcorner.symm
    have hx_last : x (m - 1) (by omega) (by omega) = .inr (pLeft (t + 1)) := by
      dsimp only [x, pLeft]
      congr 1
      exact hliftInt_uniq (vLeft (t + 1)) (hvLeft_mem (t + 1)) _
        ((hliftInt_eq (y (m - 1)) (hmid (m - 1) (by omega) (by omega))).trans hlast_y)
    have hadj_last : (TileTree.graph T).Adj (.inr (pLeft (t + 1))) w0 := by
      have h := (hwalk_B (m - 1) (by omega) (by omega)).1.symm
      rwa [hx_last] at h
    have hw0_eq : w0 = u_T (t + 1) :=
      IT.int_nbr_inj (pLeft (t + 1)) w0 (u_T (t + 1)) hadj_last (hu_T_adj_pL (t + 1))
        (hw0_π.trans (hu_T_π (t + 1)).symm)
    subst hw0_eq
    exact ⟨hadj_w0_u0, fun j hj0 hjm => hwalk_B j hj0 hjm, hadj_pL_w0⟩
  -- Extract canonical sector properties + Step D for every t : ℕ!
  have hring_adj_T : ∀ t : ℕ, (TileTree.graph T).Adj (u_T t) (u_T (t + 1)) := by
    intro t
    obtain ⟨m, hm2, hm_eq, hmid, _⟩ := D.ring_sector t
    obtain ⟨hadj, _, _⟩ := hsector_lift_AC t m hm2 hm_eq hmid
    exact hadj.symm
  have hring_step_T : ∀ t : ℕ, ∃ m : ℕ, 2 ≤ m ∧
      (∀ j, 0 < j → j < m → ∃ p ∈ I_T, (R.next^[j] ⟨(u_T (t + 1), u_T t), (hring_adj_T t).symm⟩).snd = .inr p) ∧
      (R.next^[m] ⟨(u_T (t + 1), u_T t), (hring_adj_T t).symm⟩).snd = u_T (t + 2) := by
    intro t
    obtain ⟨m, hm2, hm_eq, hmid, _⟩ := D.ring_sector t
    obtain ⟨hadj, hB, _⟩ := hsector_lift_AC t m hm2 hm_eq hmid
    -- Step D: advance one final step from x (m - 1) = .inr (pLeft (t + 1)) to u_T (t + 2)!
    obtain ⟨m', hm2', hm_eq', hmid', _⟩ := D.ring_sector (t + 1)
    obtain ⟨_, _, hadj_pL1_u2⟩ := hsector_lift_AC (t + 1) m' hm2' hm_eq' hmid'
    let d0 : G132.Dart := ⟨(D.ρ (t + 1), D.ρ t), (D.ring_adj t).symm⟩
    let dLast := R132.next^[m - 1] d0
    have hlast_fst : dLast.fst = D.ρ (t + 1) := R132_next_iter_fst (m - 1) d0
    have hnxt_m : rotNext132 (D.ρ (t + 1)) dLast.snd = D.ρ (t + 2) := by
      have h := hm_eq
      rw [show m = (m - 1) + 1 by omega, Function.iterate_succ_apply'] at h
      change rotNext132 dLast.fst dLast.snd = D.ρ (t + 2) at h
      rwa [hlast_fst] at h
    have hlast_y : dLast.snd = vLeft (t + 1) := by
      have hcorner := (R132_tri_corner dLast.fst dLast.snd dLast.adj).2
      rw [hlast_fst, hnxt_m] at hcorner
      exact hcorner.symm
    have hrot_last : rotNext132 (vLeft (t + 1)) (D.ρ (t + 2)) = D.ρ (t + 1) := by
      have hna := (R132_next_adj dLast.fst dLast.snd dLast.adj).2
      rw [hlast_fst, hnxt_m, hlast_y] at hna
      exact hna
    have hB_last := hB (m - 1) (by omega) (by omega)
    have hp_last_eq : liftInt dLast.snd (hmid (m - 1) (by omega) (by omega)) = pLeft (t + 1) :=
      hliftInt_uniq (vLeft (t + 1)) (hvLeft_mem (t + 1)) _
        ((hliftInt_eq dLast.snd (hmid (m - 1) (by omega) (by omega))).trans hlast_y)
    have hadj_u1_pL1 : (TileTree.graph T).Adj (u_T (t + 1)) (.inr (pLeft (t + 1))) :=
      hp_last_eq ▸ hB_last.1
    have hrot_pL1_u2 : (R.next ⟨(.inr (pLeft (t + 1)), u_T (t + 2)), hadj_pL1_u2⟩).snd = u_T (t + 1) := by
      have hr : IT.π ((R.next ⟨(.inr (pLeft (t + 1)), u_T (t + 2)), hadj_pL1_u2⟩).snd) =
          rotNext132 (IT.π (.inr (pLeft (t + 1)))) (IT.π (u_T (t + 2))) :=
        IT.int_rot (pLeft (t + 1)) (u_T (t + 2)) hadj_pL1_u2
      rw [hpLeft_π (t + 1), hu_T_π (t + 2), hrot_last, ← hu_T_π (t + 1)] at hr
      have hadj_nxt := (R.next ⟨(.inr (pLeft (t + 1)), u_T (t + 2)), hadj_pL1_u2⟩).adj
      rw [R.next_fst] at hadj_nxt
      exact IT.int_nbr_inj (pLeft (t + 1)) _ (u_T (t + 1)) hadj_nxt hadj_u1_pL1.symm hr
    have htriD := tileTreeRot_tri_step T hadj_pL1_u2.symm hadj_u1_pL1.symm
      (fun ⟨_, _, h⟩ => by cases h) hrot_pL1_u2
    refine ⟨m, hm2, fun j hj0 hjm => ?_, ?_⟩
    · exact ⟨liftInt _ (hmid j hj0 hjm), hliftInt_mem _ (hmid j hj0 hjm), (hB j hj0 hjm).2⟩
    · rw [show m = (m - 1) + 1 by omega, Function.iterate_succ_apply']
      have hd_eq : R.next^[m - 1] ⟨(u_T (t + 1), u_T t), (hring_adj_T t).symm⟩ =
          ⟨(u_T (t + 1), .inr (pLeft (t + 1))), hadj_u1_pL1⟩ := by
        apply Dart.ext; apply Prod.ext
        · exact hR_iter_fst (m - 1) _
        · exact hB_last.2.trans (congrArg Sum.inr hp_last_eq)
      rw [hd_eq]
      exact htriD.2
  -- Key helper: any non-I_T neighbor v of an I_T vertex u = .inr p MUST be u_T t for some t < r!
  have hboundary_on_uT : ∀ (p : Fin K × Fin 6) (v : TileTree.Vert K),
      p ∈ I_T → (∀ q ∈ I_T, v ≠ .inr q) → (TileTree.graph T).Adj (.inr p) v →
      ∃ t : Fin r, v = u_T t.val ∧ π v = D.ρ t.val := by
    intro p v hpI hv_out hadj
    have hpu_in : π (.inr p) ∈ D.I := (Finset.mem_filter.mp hpI).2
    have hpv_out : π v ∉ D.I := hsep_boundary (.inr p) v hadj ⟨p, hpI, rfl⟩ hv_out
    have hadj132 : G132.Adj (π (.inr p)) (π v) := IT.map_adj (.inr p) v hadj
    rcases D.nbr_on_ring (π (.inr p)) hpu_in (π v) hadj132 with hIn | ⟨t, ht, hrt⟩
    · exact absurd hIn hpv_out
    · -- Rewrite D.ρ t = D.ρ (t' + 1) where t' = t + r - 1!
      let t' := t + r - 1
      have ht'_eq : D.ρ (t' + 1) = D.ρ t := by
        have h1 : t' + 1 = t + r := by have := D.r_pos; omega
        rw [h1, D.per]
      have huT_eq : u_T (t' + 1) = u_T t := by
        have h1 : t' + 1 = t + r := by have := D.r_pos; omega
        rw [h1, hu_T_per]
      obtain ⟨m, hm2, hm_eq, hmid, hall⟩ := D.ring_sector t'
      have hadj_t' : G132.Adj (D.ρ (t' + 1)) (π (.inr p)) := by
        rw [ht'_eq, hrt]; exact hadj132.symm
      obtain ⟨j, hj0, hjm, hj_eq⟩ := hall (π (.inr p)) hadj_t' hpu_in
      obtain ⟨_, hB, _⟩ := hsector_lift_AC t' m hm2 hm_eq hmid
      have hp_eq : p = liftInt _ (hmid j hj0 hjm) :=
        hliftInt_uniq _ (hmid j hj0 hjm) p hj_eq.symm
      have hadj_uT : (TileTree.graph T).Adj (.inr p) (u_T t) := by
        rw [hp_eq, ← huT_eq]; exact (hB j hj0 hjm).1.symm
      have hv_eq : v = u_T t :=
        IT.int_nbr_inj p v (u_T t) hadj hadj_uT (hrt.symm.trans (hu_T_π t).symm)
      exact ⟨⟨t, ht⟩, hv_eq, hrt.symm⟩
  exact ⟨u_T, hring_adj_T, hu_T_π, hu_T_per, hu_T_not_I, hring_step_T, hboundary_on_uT⟩

/-- **Discrete Jordan-Disk Annulus Compiler (`G132Deg14Disk.exists_tileTreeSubpatchAnnulus`)**:
Compiles ANY degree-`≤ 14` simple-ring disk patch `D : G132Deg14Disk r` (of arbitrary ring size
`r ≥ 3`, with zero prior hypotheses about `TileTree` or annuli!) into a complete
`TileTreeSubpatchAnnulus (diskTiles D).card (8 * (diskTiles D).card + 4) r D.immersedTree.T`
whose inner ring extendability predicate is `S0_disk D.I r D.ρ`! -/
theorem G132Deg14Disk.exists_tileTreeSubpatchAnnulus {r : ℕ} (D : G132Deg14Disk r) :
    ∃ A : TileTreeSubpatchAnnulus (diskTiles D).card (8 * (diskTiles D).card + 4) r D.immersedTree.T,
      A.S0_patch = S0_disk D.I r D.ρ := by
  classical
  let K := (diskTiles D).card
  let IT := D.immersedTree
  let T := IT.T
  let π := IT.π
  let R := (tileTreeRot T).rot
  let eFin := vertEquivFin K
  let M_T := tileTreeSphericalMap T
  -- 1. Interior vertex set I_T ⊆ Fin K × Fin 6 and hits_every_tile!
  let I_T : Finset (Fin K × Fin 6) := Finset.univ.filter fun p => π (.inr p) ∈ D.I
  have htile_of_mem : ∀ v : Fin 132, v ∈ D.I → tileOfVert v ∈ diskTiles D := by
    intro v hv
    have hv12 := D.hub_avoid hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, localOfVert v, ?_⟩
    have heq : embedTile132Fun (tileOfVert v) ⟨6 + (localOfVert v).val, by have := (localOfVert v).isLt; omega⟩ = v := by
      apply Fin.ext
      rw [(g132_tile_structure.1 (tileOfVert v) (localOfVert v)).1]
      dsimp only [tileOfVert, localOfVert]
      have hvlt := v.isLt; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rwa [heq]
  have hhits : ∀ t : Fin K, ∃ j : Fin 6, (t, j) ∈ I_T := by
    intro t
    have hf : IT.tileAt t ∈ diskTiles D := IT.tileAt_mem t
    obtain ⟨j0, hj0⟩ := (Finset.mem_filter.mp hf).2
    let v := embedTile132Fun (IT.tileAt t) ⟨6 + j0.val, by have := j0.isLt; omega⟩
    have hv12 : 12 ≤ v.val := D.hub_avoid hj0
    have htv : tileOfVert v = IT.tileAt t := by
      apply Fin.ext; dsimp only [tileOfVert, v]
      rw [(g132_tile_structure.1 (IT.tileAt t) j0).1]
      have hf' := (IT.tileAt t).isLt; have hj' := j0.isLt
      rw [show (12 + 6 * (IT.tileAt t).val + j0.val - 12) / 6 = (IT.tileAt t).val by omega, Nat.mod_eq_of_lt hf']
    obtain ⟨⟨t', j'⟩, hp⟩ := IT.int_surj v hv12 (htv ▸ hf)
    have ht_eq : t' = t := IT.tileAt_inj (by rw [← IT.int_tile t' j', hp, htv])
    subst ht_eq
    exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hp' : π (.inr (t', j')) = v := hp
      rw [hp']; exact hj0⟩⟩
  -- 2. Key separation lemma: no edge of TileTree.graph T leaves I_T into a vertex mapping into D.I!
  have hsep_boundary : ∀ (u v : TileTree.Vert K), (TileTree.graph T).Adj u v →
      (∃ p ∈ I_T, u = .inr p) → (∀ q ∈ I_T, v ≠ .inr q) → π v ∉ D.I := by
    rintro u v hadj ⟨p, hpI, rfl⟩ hv_out hvIn
    have hpu : π (.inr p) ∈ D.I := (Finset.mem_filter.mp hpI).2
    rcases v with i | q
    · by_cases heven : i.val % 2 = 0
      · let m : Fin (K + 2) := ⟨i.val / 2, by have := i.isLt; omega⟩
        have hi : i = ⟨2 * m.val, by omega⟩ := Fin.ext (by dsimp only [m]; omega)
        have hlt : (π (.inl ⟨2 * m.val, by omega⟩)).val < 12 := IT.outer_even m
        have h12 := D.hub_avoid hvIn
        rw [hi] at h12; omega
      · let m : Fin (K + 2) := ⟨i.val / 2, by have := i.isLt; omega⟩
        have hi : i = ⟨2 * m.val + 1, by omega⟩ := Fin.ext (by dsimp only [m]; omega)
        rw [hi] at hadj hvIn
        rcases (tileTreeRot T).bridge_w_nbrs m (.inr p) hadj.symm with h | h | h
        · cases h
        · cases h
        · have hp_eq : p = TileTree.bridgePartner T m := Sum.inr.inj h
          subst hp_eq
          obtain ⟨e, he, hnotB⟩ := IT.outer_odd m
          have hst := g132_icoEdge_props e
          have ht1 : tileOfVert (icoEdgeBridgeVerts e).1 = (icoEdgeTiles e).1 := hst.2.2.1
          have ht2 : tileOfVert (icoEdgeBridgeVerts e).2 = (icoEdgeTiles e).2 := hst.2.2.2
          apply hnotB
          refine ⟨e, ?_, ?_, ?_⟩
          · rcases he with he1 | he2
            · left
              have h1 := congrArg Prod.fst he1; dsimp only at h1
              have h2 := congrArg Prod.snd he1; dsimp only at h2
              exact Prod.ext (by rw [← ht1, h1]) (by rw [← ht2, h2])
            · right
              have h1 := congrArg Prod.fst he2; dsimp only at h1
              have h2 := congrArg Prod.snd he2; dsimp only at h2
              exact Prod.ext (by rw [← ht1, h1]) (by rw [← ht2, h2])
          · rcases he with he1 | he2
            · have h1 := congrArg Prod.fst he1; dsimp only at h1; rw [h1]; exact hpu
            · have h1 := congrArg Prod.fst he2; dsimp only at h1; rw [h1]; exact hvIn
          · rcases he with he1 | he2
            · have h2 := congrArg Prod.snd he1; dsimp only at h2; rw [h2]; exact hvIn
            · have h2 := congrArg Prod.snd he2; dsimp only at h2; rw [h2]; exact hpu
    · exact hv_out q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvIn⟩) rfl
  -- 3. Annulus graph H ≤ M_T.graph and tracked SphericalMap M_ann!
  let isDel (x : Fin (8 * K + 4)) : Prop := ∃ p ∈ I_T, eFin.symm x = .inr p
  let H : SimpleGraph (Fin (8 * K + 4)) :=
    { Adj := fun x y => M_T.graph.Adj x y ∧ ¬ isDel x ∧ ¬ isDel y
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h => M_T.graph.loopless.irrefl x h.1⟩ }
  have hH_le : H ≤ M_T.graph := fun _ _ h => h.1
  obtain ⟨M_ann, hM_ann_graph, htrack⟩ := subgraph_closed_tracked M_T H hH_le
  -- 4. Outer ring face R_out of M_ann (directly from tileTree_R_out via tracked_next_eq with k = 1)!
  let R_out_T := tileTree_R_out T
  have hnot_del_out : ∀ t : ℕ, ¬ isDel (tileTreeOuterRing (K := K) t) := by
    intro t ⟨p, _, hp⟩
    unfold tileTreeOuterRing at hp
    rw [Equiv.symm_apply_apply] at hp
    cases hp
  have hR_out_adj_H : ∀ t : ℕ, H.Adj (tileTreeOuterRing (K := K) t) (tileTreeOuterRing (K := K) (t + 1)) :=
    fun t => ⟨R_out_T.adj t, hnot_del_out t, hnot_del_out (t + 1)⟩
  let R_out : RingFace M_ann (2 * (K + 2)) (tileTreeOuterRing (K := K)) :=
    { pos := R_out_T.pos
      per := R_out_T.per
      adj := fun t => by show M_ann.graph.Adj _ _; rw [hM_ann_graph]; exact hR_out_adj_H t
      step := fun t => by
        let d_ann : M_ann.Dart := ⟨(tileTreeOuterRing t, tileTreeOuterRing (t + 1)),
          by show M_ann.graph.Adj _ _; rw [hM_ann_graph]; exact hR_out_adj_H t⟩
        have hstepT := R_out_T.step t
        have hnext_T : (M_T.rotation.next ⟨(tileTreeOuterRing (t + 1), tileTreeOuterRing t), (R_out_T.adj t).symm⟩).toProd =
            (tileTreeOuterRing (t + 1), tileTreeOuterRing (t + 2)) :=
          congrArg Dart.toProd hstepT
        have htr := tracked_next_eq hH_le hM_ann_graph htrack d_ann.symm (k := 1) (by omega)
          (by simp only [Function.iterate_one]; exact (by
                have hp : (M_T.rotation.next ⟨d_ann.symm.toProd, hH_le (hM_ann_graph ▸ d_ann.symm.adj)⟩).toProd =
                    (tileTreeOuterRing (t + 1), tileTreeOuterRing (t + 2)) := hnext_T
                rw [congrArg Prod.fst hp, congrArg Prod.snd hp]; exact hR_out_adj_H (t + 1)))
          (fun j hj1 hj2 => by omega)
        simp only [Function.iterate_one] at htr
        apply Dart.ext
        exact htr.trans hnext_T
      inj := R_out_T.inj }
  -- 5. Obtain lifted ring u_T and its cyclic interior sectors from g132_disk_ring_lift!
  obtain ⟨u_T, hring_adj_T, hu_T_π, hu_T_per, hu_T_not_I, hring_step_T0, hboundary_on_uT0⟩ :=
    g132_disk_ring_lift D I_T rfl htile_of_mem hsep_boundary
  have hring_step_T : ∀ t : ℕ, ∃ m : ℕ, 2 ≤ m ∧
      (∀ j, 0 < j → j < m → ∃ p ∈ I_T, (R.next^[j] ⟨(u_T (t + 1), u_T t), (hring_adj_T t).symm⟩).snd = .inr p) ∧
      (R.next^[m] ⟨(u_T (t + 1), u_T t), (hring_adj_T t).symm⟩).snd = u_T (t + 2) := hring_step_T0
  have hboundary_on_uT : ∀ (p : Fin K × Fin 6) (v : TileTree.Vert K),
      p ∈ I_T → (∀ q ∈ I_T, v ≠ .inr q) → (TileTree.graph T).Adj (.inr p) v →
      ∃ t : Fin r, v = u_T t.val ∧ π v = D.ρ t.val := hboundary_on_uT0
  -- 6. Build inner ring face R_in on ρ_in t := eFin (u_T t)!
  let ρ_in (t : ℕ) : Fin (8 * K + 4) := eFin (u_T t)
  have hnot_del_in : ∀ t : ℕ, ¬ isDel (ρ_in t) := fun t ⟨p, hpI, hp⟩ => by
    dsimp only [ρ_in] at hp; rw [Equiv.symm_apply_apply] at hp
    exact hu_T_not_I t p hpI hp
  have hR_in_adj_H : ∀ t : ℕ, H.Adj (ρ_in t) (ρ_in (t + 1)) := fun t =>
    ⟨(tileTreeFinIso T).map_rel_iff.mpr (hring_adj_T t), hnot_del_in t, hnot_del_in (t + 1)⟩
  let R_in : RingFace M_ann r ρ_in :=
    { pos := by have := D.r_pos; omega
      per := fun t => congrArg eFin (hu_T_per t)
      adj := fun t => by show M_ann.graph.Adj _ _; rw [hM_ann_graph]; exact hR_in_adj_H t
      step := fun t => by
        obtain ⟨m, hm2, hmid_T, hm_end⟩ := hring_step_T t
        let d_ann : M_ann.Dart := ⟨(ρ_in t, ρ_in (t + 1)),
          by show M_ann.graph.Adj _ _; rw [hM_ann_graph]; exact hR_in_adj_H t⟩
        let d_T : (TileTree.graph T).Dart := ⟨(u_T (t + 1), u_T t), (hring_adj_T t).symm⟩
        let d_MT : M_T.Dart := ⟨d_ann.symm.toProd, hH_le (hM_ann_graph ▸ d_ann.symm.adj)⟩
        have hiter_T : ∀ n, (M_T.rotation.next^[n] d_MT).toProd =
            (eFin (R.next^[n] d_T).fst, eFin (R.next^[n] d_T).snd) :=
          fun n => tileTreeFinRot_next_iter_toProd T n d_T d_MT rfl
        have hiter_fst : ∀ n, (R.next^[n] d_T).fst = u_T (t + 1) := fun n => by
          induction n with
          | zero => rfl
          | succ n ihn => rw [Function.iterate_succ_apply', R.next_fst]; exact ihn
        have hm_prod : (M_T.rotation.next^[m] d_MT).toProd = (ρ_in (t + 1), ρ_in (t + 2)) := by
          rw [hiter_T m, hiter_fst m, hm_end]
        have htr := tracked_next_eq hH_le hM_ann_graph htrack d_ann.symm (k := m) (by omega)
          (by rw [congrArg Prod.fst hm_prod, congrArg Prod.snd hm_prod]; exact hR_in_adj_H (t + 1))
          (fun j hj0 hjm hadjH => by
            obtain ⟨p, hpI, hp_eq⟩ := hmid_T j hj0 hjm
            have hj_snd : (M_T.rotation.next^[j] d_MT).snd = eFin (.inr p) := by
              have h := congrArg Prod.snd (hiter_T j); dsimp only at h; rw [h, hp_eq]
            exact hadjH.2.2 ⟨p, hpI, by rw [hj_snd, Equiv.symm_apply_apply]⟩)
        apply Dart.ext
        exact htr.trans hm_prod
      inj := fun s t hs ht heq => D.inj s t hs ht (by
        have h := eFin.injective heq
        rw [← hu_T_π s, ← hu_T_π t, h]) }
  -- 7. Prove rings_distinct: R_out's face in M_ann cannot contain ringDart R_in 0!
  have hrings_distinct : M_ann.faceOf (ringDart R_out 0) ≠ M_ann.faceOf (ringDart R_in 0) := by
    intro hface
    have hrel : M_ann.rotation.FaceRelation (ringDart R_out 0) (ringDart R_in 0) :=
      (M_ann.rotation.face_of_eq_iff _ _).mp hface
    have hstep_iff : ∀ d : M_ann.Dart,
        (∃ k : ℕ, d = ringDart R_out k) ↔ (∃ k : ℕ, M_ann.rotation.faceNext d = ringDart R_out k) := by
      intro d
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k + 1, R_out.step k⟩
      · rintro ⟨k, hk⟩
        let r_out := 2 * (K + 2)
        have hpos : 0 < r_out := by omega
        let k' := k + r_out - 1
        have hper_dart : ringDart R_out (k' + 1) = ringDart R_out k := by
          apply Dart.ext; apply Prod.ext
          · change tileTreeOuterRing (k' + 1) = tileTreeOuterRing k
            rw [show k' + 1 = k + r_out by omega]; exact R_out.per k
          · change tileTreeOuterRing (k' + 1 + 1) = tileTreeOuterRing (k + 1)
            rw [show k' + 1 + 1 = (k + 1) + r_out by omega]; exact R_out.per (k + 1)
        refine ⟨k', M_ann.rotation.faceNext.injective ?_⟩
        exact (hk.trans hper_dart.symm).trans (R_out.step k').symm
    have hpres : ∀ {d e : M_ann.Dart}, M_ann.rotation.FaceRelation d e →
        ((∃ k : ℕ, d = ringDart R_out k) ↔ (∃ k : ℕ, e = ringDart R_out k)) := by
      intro d e hr
      induction hr with
      | refl _ => exact Iff.rfl
      | step d => exact hstep_iff d
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    obtain ⟨n, hn'⟩ := (hpres hrel).mp ⟨0, rfl⟩
    have hn : ringDart R_out n = ringDart R_in 0 := hn'.symm
    -- Compare M_T.rotation.next at d_in.symm vs d_out.symm:
    -- At d_in.symm, M_T.next lands on .inr p ∈ I_T, whereas at d_out.symm it lands on .inl _!
    obtain ⟨m, hm2, hmid_T, _⟩ := hring_step_T 0
    obtain ⟨p1, _, hp1⟩ := hmid_T 1 (by omega) (by omega)
    simp only [Function.iterate_one] at hp1
    have hd_prod : (ringDart R_out n).toProd = (ringDart R_in 0).toProd := congrArg Dart.toProd hn
    have hfst : tileTreeOuterRing (K := K) n = ρ_in 0 := congrArg Prod.fst hd_prod
    have hsnd : tileTreeOuterRing (K := K) (n + 1) = ρ_in 1 := congrArg Prod.snd hd_prod
    have hstep_out := congrArg (fun d : M_T.Dart => d.snd) (R_out_T.step n)
    have hnext_out : (M_T.rotation.next ⟨(tileTreeOuterRing (n + 1), tileTreeOuterRing n), (R_out_T.adj n).symm⟩).snd =
        tileTreeOuterRing (n + 2) := hstep_out
    have hnext_in : (M_T.rotation.next ⟨(ρ_in 1, ρ_in 0), (hR_in_adj_H 0).1.symm⟩).snd = eFin (.inr p1) := by
      have h := congrArg Prod.snd (tileTreeFinRot_next_iter_toProd T 1 ⟨(u_T 1, u_T 0), (hring_adj_T 0).symm⟩
        ⟨(ρ_in 1, ρ_in 0), (hR_in_adj_H 0).1.symm⟩ rfl)
      simp only [Function.iterate_one] at h
      exact h.trans (congrArg eFin hp1)
    have hdart_eq : (⟨(tileTreeOuterRing (n + 1), tileTreeOuterRing n), (R_out_T.adj n).symm⟩ : M_T.Dart) =
        ⟨(ρ_in 1, ρ_in 0), (hR_in_adj_H 0).1.symm⟩ :=
      Dart.ext _ _ (Prod.ext hsnd hfst)
    rw [hdart_eq, hnext_in] at hnext_out
    have hinj := eFin.injective hnext_out
    cases hinj
  -- 8. Prove paste_sound (even when π is non-injective outside I_T!)!
  have hpaste_sound : ∀ (κ_in : Fin r → Fin 4), S0_disk D.I r D.ρ κ_in →
      ∀ (cH : Fin (8 * K + 4) → Fin 4),
        (∀ u v, H.Adj u v → cH u ≠ cH v) →
        (∀ i : Fin r, cH (ρ_in i.val) = κ_in i) →
        TileTree.S0 T (fun j : Fin (2 * (K + 2)) => cH (tileTreeOuterRing j.val)) := by
    intro κ_in ⟨c_disk, hc_ring, hc_proper⟩ cH hcH_prop hcH_in
    -- Define the pasted 4-colouring cT on TileTree.Vert K!
    let cT (u : TileTree.Vert K) : Fin 4 :=
      match u with
      | .inl i => cH (eFin (.inl i))
      | .inr p => if p ∈ I_T then c_disk (π (.inr p)) else cH (eFin (.inr p))
    refine ⟨cT, ?_, ?_⟩
    · intro u v huv
      -- Split on whether u and/or v lie in I_T!
      by_cases hu : ∃ p ∈ I_T, u = .inr p
      · obtain ⟨p, hpI, rfl⟩ := hu
        by_cases hv : ∃ q ∈ I_T, v = .inr q
        · obtain ⟨q, hqI, rfl⟩ := hv
          dsimp only [cT]; simp only [hpI, hqI, ↓reduceIte]
          exact hc_proper (π (.inr p)) (π (.inr q)) (IT.map_adj _ _ huv) (Or.inl (Finset.mem_filter.mp hpI).2)
        · push Not at hv
          obtain ⟨t, rfl, hπv⟩ := hboundary_on_uT p v hpI hv huv
          have hcTu : cT (.inr p) = c_disk (π (.inr p)) := by dsimp only [cT]; simp [hpI]
          have hcTv : cT (u_T t.val) = c_disk (π (u_T t.val)) := by
            have h1 : cT (u_T t.val) = cH (ρ_in t.val) := by
              cases hu_eq : u_T t.val with
              | inl i => dsimp only [cT, ρ_in]; rw [hu_eq]
              | inr q =>
                have hq_not : q ∉ I_T := fun hq => hu_T_not_I t.val q hq hu_eq
                dsimp only [cT, ρ_in]; rw [hu_eq]; simp [hq_not]
            rw [h1, hcH_in t, ← hc_ring t, ← hπv]
          rw [hcTu, hcTv]
          exact hc_proper (π (.inr p)) (π (u_T t.val)) (IT.map_adj _ _ huv) (Or.inl (Finset.mem_filter.mp hpI).2)
      · push Not at hu
        by_cases hv : ∃ q ∈ I_T, v = .inr q
        · obtain ⟨q, hqI, rfl⟩ := hv
          obtain ⟨t, rfl, hπu⟩ := hboundary_on_uT q u hqI hu huv.symm
          have hcTv : cT (.inr q) = c_disk (π (.inr q)) := by dsimp only [cT]; simp [hqI]
          have hcTu : cT (u_T t.val) = c_disk (π (u_T t.val)) := by
            have h1 : cT (u_T t.val) = cH (ρ_in t.val) := by
              cases hu_eq : u_T t.val with
              | inl i => dsimp only [cT, ρ_in]; rw [hu_eq]
              | inr p =>
                have hp_not : p ∉ I_T := fun hp => hu_T_not_I t.val p hp hu_eq
                dsimp only [cT, ρ_in]; rw [hu_eq]; simp [hp_not]
            rw [h1, hcH_in t, ← hc_ring t, ← hπu]
          rw [hcTu, hcTv]
          exact hc_proper (π (u_T t.val)) (π (.inr q)) (IT.map_adj _ _ huv) (Or.inr (Finset.mem_filter.mp hqI).2)
        · push Not at hv
          have hcTu : cT u = cH (eFin u) := by
            cases u with
            | inl i => rfl
            | inr p => exact ite_eq_right (fun h => hu p h rfl)
          have hcTv : cT v = cH (eFin v) := by
            cases v with
            | inl i => rfl
            | inr q => exact ite_eq_right (fun h => hv q h rfl)
          rw [hcTu, hcTv]
          refine hcH_prop (eFin u) (eFin v) ⟨(tileTreeFinIso T).map_rel_iff.mpr huv, ?_, ?_⟩
          · rintro ⟨p, hpI, hp⟩; rw [Equiv.symm_apply_apply] at hp; exact hu p hpI hp
          · rintro ⟨q, hqI, hq⟩; rw [Equiv.symm_apply_apply] at hq; exact hv q hqI hq
    · intro j
      dsimp only [cT, tileTreeOuterRing]
      congr 3; apply Fin.ext; dsimp only; exact (Nat.mod_eq_of_lt j.isLt).symm
  -- 9. Assemble the complete TileTreeSubpatchAnnulus!
  exact ⟨
    { I := I_T
      hits_every_tile := hhits
      M_ann := M_ann
      H := H
      H_le := le_of_eq hM_ann_graph.symm
      ρ_out := tileTreeOuterRing (K := K)
      ρ_in := ρ_in
      R_out := R_out
      R_in := R_in
      rings_distinct := hrings_distinct
      toAnn := eFin
      toAnn_out := fun j => by
        unfold tileTreeOuterRing
        congr 2; apply Fin.ext; dsimp only; exact (Nat.mod_eq_of_lt j.isLt).symm
      pullback_ann_edges := fun u v huv hu hv =>
        ⟨(tileTreeFinIso T).map_rel_iff.mpr huv,
         fun ⟨p, hpI, hp⟩ => hu p hpI (by rwa [Equiv.symm_apply_apply] at hp),
         fun ⟨q, hqI, hq⟩ => hv q hqI (by rwa [Equiv.symm_apply_apply] at hq)⟩
      pushforward_witness := fun cT hcT =>
        ⟨fun x => cT (eFin.symm x),
         fun u v huv => by
           have huvT : (TileTree.graph T).Adj (eFin.symm u) (eFin.symm v) := by
             have h0 : (tileTreeFinGraph T).Adj u v := huv.1
             have h1 : (tileTreeFinGraph T).Adj (eFin (eFin.symm u)) (eFin (eFin.symm v)) := by
               simpa only [Equiv.apply_symm_apply] using h0
             exact (tileTreeFinIso T).map_rel_iff.mp h1
           exact hcT (eFin.symm u) (eFin.symm v) huvT
             (fun p hpI hp => huv.2.1 ⟨p, hpI, hp⟩)
             (fun q hqI hq => huv.2.2 ⟨q, hqI, hq⟩),
         fun j => by
           dsimp only [eFin, tileTreeOuterRing]
           rw [Equiv.symm_apply_apply]
           congr 2; apply Fin.ext; dsimp only; exact Nat.mod_eq_of_lt j.isLt⟩
      S0_patch := S0_disk D.I r D.ρ
      paste_sound := hpaste_sound
      ring_in_edges := hR_in_adj_H }, rfl⟩

/-! ## 5. Unconditional Sharp Degree-14 Zero-Kempe Unavoidability Wall & Non-Vacuity Witnesses -/

/-- **Unconditional Zero-Kempe Disk Obstruction on `G132` (Any Strictly Ordered Ring `R`)**:
For **every** ring size `r ≥ 3` and **every** degree-`≤ 14` simple-ring disk `D : G132Deg14Disk r`
in `G132Map`, there exists an explicit non-negative integer planar-span ghost `g_D ∈ Col_ℤ(P_r)`
vanishing on `S0_disk D.I r D.ρ` and strictly positive at a proper non-extendable ring colouring
`κ₀`; consequently, **no** Zero-Kempe (`PlanarSpanFarkas`) D-reducibility Farkas certificate
exists for `D` over `R` (`ℤ`, `ℚ`, `ℝ`, ...)! -/
theorem G132_deg14_disk_no_zero_kempe_farkas
    {r : ℕ} (D : G132Deg14Disk r)
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    (∃ g_D : (Fin r → Fin 4) → ℤ,
      g_D ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := r) (q := 4))) ∧
      (∀ κ : Fin r → Fin 4, 0 ≤ g_D κ) ∧
      (∀ κ : Fin r → Fin 4, S0_disk D.I r D.ρ κ → g_D κ = 0) ∧
      (∃ κ₀ : Fin r → Fin 4, ProperRingColoring r 4 κ₀ ∧ ¬ S0_disk D.I r D.ρ κ₀ ∧ 0 < g_D κ₀)) ∧
    ¬ ∃ w : (Fin r → Fin 4) → R,
      (∀ κ, ¬ ProperRingColoring r 4 κ → w κ = 0) ∧
      (∀ π : NCPartition r, π.Proper →
        ∑ κ : Fin r → Fin 4, w κ * (ncBasisVec π κ : R) = 0) ∧
      (∀ κ : Fin r → Fin 4, ProperRingColoring r 4 κ → ¬ S0_disk D.I r D.ρ κ → 0 < w κ) := by
  obtain ⟨A, hS0⟩ := D.exists_tileTreeSubpatchAnnulus
  have h := tileTree_subpatch_no_zero_kempe_farkas A (R := R)
  rw [hS0] at h
  exact ⟨⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩

/-- Explicit rational (`ℚ`) Zero-Kempe obstruction for every `G132Deg14Disk r`. -/
theorem G132_deg14_disk_no_zero_kempe_farkas_rat {r : ℕ} (D : G132Deg14Disk r) :
    ¬ ∃ w : (Fin r → Fin 4) → ℚ,
      (∀ κ, ¬ ProperRingColoring r 4 κ → w κ = 0) ∧
      (∀ π : NCPartition r, π.Proper →
        ∑ κ : Fin r → Fin 4, w κ * (ncBasisVec π κ : ℚ) = 0) ∧
      (∀ κ : Fin r → Fin 4, ProperRingColoring r 4 κ → ¬ S0_disk D.I r D.ρ κ → 0 < w κ) :=
  (G132_deg14_disk_no_zero_kempe_farkas (R := ℚ) D).2

/-- Explicit real (`ℝ`) Zero-Kempe obstruction for every `G132Deg14Disk r`. -/
theorem G132_deg14_disk_no_zero_kempe_farkas_real {r : ℕ} (D : G132Deg14Disk r) :
    ¬ ∃ w : (Fin r → Fin 4) → ℝ,
      (∀ κ, ¬ ProperRingColoring r 4 κ → w κ = 0) ∧
      (∀ π : NCPartition r, π.Proper →
        ∑ κ : Fin r → Fin 4, w κ * (ncBasisVec π κ : ℝ) = 0) ∧
      (∀ κ : Fin r → Fin 4, ProperRingColoring r 4 κ → ¬ S0_disk D.I r D.ρ κ → 0 < w κ) :=
  (G132_deg14_disk_no_zero_kempe_farkas (R := ℝ) D).2

/-- **Standalone Sharp Degree-14 Zero-Kempe Unavoidability Wall (`zero_kempe_deg14_unavoidability_wall`)**:
There exists a concrete `132`-vertex internally 6-connected spherical triangulation (`G132Map`,
degree sequence `15^12 5^120`) in which **no** degree-`≤ 14` simple-ring disk patch `D` of *any*
ring size `r` admits a Zero-Kempe (`PlanarSpanFarkas`) D-reducibility Farkas certificate over `ℚ`
or `ℝ`.

*Scope remark:* This theorem rules out **static Zero-Kempe D-reducibility** (`PlanarSpanFarkas`,
i.e. positive cones strictly orthogonal to the planar span `Col_ℤ(P_r)` without Kempe-chain
swapping). It does **not** rule out Kempe-chain D-reducibility or C-reducibility (indeed `G132`
itself is 4-colourable and contains standard Birkhoff-diamond / RSST Kempe-reducible patches). -/
theorem zero_kempe_deg14_unavoidability_wall :
    SimpleGraph.SphericalMap.ClaimGlue.Internally6 G132Map ∧
    G132Map.Triangulated ∧
    (∀ v : Fin 132, G132.degree v = 5 ∨ G132.degree v = 15) ∧
    (∀ (r : ℕ) (D : G132Deg14Disk r),
      ¬ ∃ w : (Fin r → Fin 4) → ℚ,
        (∀ κ, ¬ ProperRingColoring r 4 κ → w κ = 0) ∧
        (∀ π : NCPartition r, π.Proper →
          ∑ κ : Fin r → Fin 4, w κ * (ncBasisVec π κ : ℚ) = 0) ∧
        (∀ κ : Fin r → Fin 4, ProperRingColoring r 4 κ → ¬ S0_disk D.I r D.ρ κ → 0 < w κ)) ∧
    (∀ (r : ℕ) (D : G132Deg14Disk r),
      ¬ ∃ w : (Fin r → Fin 4) → ℝ,
        (∀ κ, ¬ ProperRingColoring r 4 κ → w κ = 0) ∧
        (∀ π : NCPartition r, π.Proper →
          ∑ κ : Fin r → Fin 4, w κ * (ncBasisVec π κ : ℝ) = 0) ∧
        (∀ κ : Fin r → Fin 4, ProperRingColoring r 4 κ → ¬ S0_disk D.I r D.ρ κ → 0 < w κ)) :=
  ⟨G132Map_internally6, G132Map_triangulated, G132_degree_dichotomy,
   fun _ D => G132_deg14_disk_no_zero_kempe_farkas_rat D,
   fun _ D => G132_deg14_disk_no_zero_kempe_farkas_real D⟩

/-! ### 5.1 Non-Vacuity Witnesses (`r = 5` Single-Vertex Disk & `r = 13` 5-Tile Wrap-Around Disk) -/

/-- Helper constructor verifying a concrete finite disk `(I, ρList, mList)` in `G132Map` via kernel
evaluation! -/
private def mkConcreteDiskBool (I : List (Fin 132)) (ρList : List (Fin 132)) (mList : List ℕ) : Bool :=
  let r := ρList.length
  (3 ≤ r) &&
  (mList.length == r) &&
  (!I.isEmpty) &&
  (I.all fun v => 12 ≤ v.val) &&
  (List.range r).all (fun s => (List.range r).all (fun t => decide (s = t) || (ρList.getD s 0 != ρList.getD t 0))) &&
  (List.range r).all (fun t => !I.contains (ρList.getD t 0)) &&
  (List.range r).all (fun t => g132AdjBool (ρList.getD t 0) (ρList.getD ((t + 1) % r) 0)) &&
  (I.all fun v => (List.finRange 132).all fun w => !g132AdjBool v w || I.contains w || ρList.contains w) &&
  (List.range r).all (fun t =>
    let a := ρList.getD t 0
    let b := ρList.getD ((t + 1) % r) 0
    let c := ρList.getD ((t + 2) % r) 0
    let m := mList.getD t 0
    (2 ≤ m) &&
    (rotNext132N m b a == c) &&
    ((List.range m).all fun j => decide (j = 0) || I.contains (rotNext132N j b a)) &&
    ((List.finRange 132).all fun w =>
      !(g132AdjBool b w && I.contains w) ||
      (List.range m).any fun j => decide (0 < j) && (rotNext132N j b a == w)))

private def mkG132Deg14Disk (I : List (Fin 132)) (ρList : List (Fin 132)) (mList : List ℕ)
    (hok : mkConcreteDiskBool I ρList mList = true) :
    G132Deg14Disk ρList.length := by
  have hok' :
      3 ≤ ρList.length ∧ mList.length = ρList.length ∧ (∃ v0, v0 ∈ I) ∧
      (∀ v ∈ I, 12 ≤ v.val) ∧
      (∀ s < ρList.length, ∀ t < ρList.length, s = t ∨ ρList.getD s 0 ≠ ρList.getD t 0) ∧
      (∀ t < ρList.length, ρList.getD t 0 ∉ I) ∧
      (∀ t < ρList.length, g132AdjBool (ρList.getD t 0) (ρList.getD ((t + 1) % ρList.length) 0) = true) ∧
      (∀ v ∈ I, ∀ w : Fin 132, g132AdjBool v w = false ∨ w ∈ I ∨ w ∈ ρList) ∧
      (∀ t < ρList.length,
        2 ≤ mList.getD t 0 ∧
        rotNext132N (mList.getD t 0) (ρList.getD ((t + 1) % ρList.length) 0) (ρList.getD t 0) =
          ρList.getD ((t + 2) % ρList.length) 0 ∧
        (∀ j < mList.getD t 0, j = 0 ∨ rotNext132N j (ρList.getD ((t + 1) % ρList.length) 0) (ρList.getD t 0) ∈ I) ∧
        (∀ w : Fin 132, (g132AdjBool (ρList.getD ((t + 1) % ρList.length) 0) w && I.contains w) = false ∨
          ∃ j < mList.getD t 0, 0 < j ∧ rotNext132N j (ρList.getD ((t + 1) % ρList.length) 0) (ρList.getD t 0) = w)) := by
    unfold mkConcreteDiskBool at hok
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.all_eq_true, List.any_eq_true, List.mem_range, List.mem_finRange,
      decide_eq_true_eq, beq_iff_eq, bne_iff_ne, List.contains_eq_mem,
      List.isEmpty_eq_false_iff_exists_mem] at hok
    refine ⟨hok.1.1.1.1.1.1.1.1, hok.1.1.1.1.1.1.1.2, hok.1.1.1.1.1.1.2, hok.1.1.1.1.1.2,
      hok.1.1.1.1.2, fun t ht hmem => by
        have h := hok.1.1.1.2 t ht
        rw [decide_eq_false_iff_not] at h
        exact h hmem,
      hok.1.1.2, fun v hv w => by
        rcases hok.1.2 v hv w trivial with (h1 | h2) | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3),
      fun t ht => by
        obtain ⟨⟨⟨hm2, hmend⟩, hmid⟩, hall⟩ := hok.2 t ht
        refine ⟨hm2, hmend, hmid, fun w => ?_⟩
        rcases hall w trivial with hno | ⟨j, hjm, hj0, hjeq⟩
        · left; simpa [List.contains_eq_mem] using hno
        · right; exact ⟨j, hjm, hj0, hjeq⟩⟩
  exact
    { I := I.toFinset
      nonempty := by
        obtain ⟨v0, hv0⟩ := hok'.2.2.1
        exact ⟨v0, List.mem_toFinset.mpr hv0⟩
      deg_le_14 := fun v hv => by
        have h12 := hok'.2.2.2.1 v (List.mem_toFinset.mp hv)
        have h5 := G132_tile_degree v h12
        omega
      ρ := fun t => ρList.getD (t % ρList.length) 0
      r_pos := hok'.1
      per := fun t => by simp [Nat.add_mod_right]
      inj := fun s t hs ht heq => by
        rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at heq
        rcases hok'.2.2.2.2.1 s hs t ht with h | h
        · exact h
        · exact absurd heq h
      ring_disjoint := fun t hmem => by
        have hrpos : 0 < ρList.length := by have := hok'.1; omega
        exact hok'.2.2.2.2.2.1 (t % ρList.length) (Nat.mod_lt _ hrpos) (List.mem_toFinset.mp hmem)
      ring_adj := fun t => by
        have hrpos : 0 < ρList.length := by have := hok'.1; omega
        have h := hok'.2.2.2.2.2.2.1 (t % ρList.length) (Nat.mod_lt _ hrpos)
        rwa [Nat.mod_add_mod] at h
      nbr_on_ring := fun v hv w hadjw => by
        rcases hok'.2.2.2.2.2.2.2.1 v (List.mem_toFinset.mp hv) w with hno | hwI | hwR
        · exact absurd (show g132AdjBool v w = true from hadjw) (by rw [hno]; decide)
        · exact Or.inl (List.mem_toFinset.mpr hwI)
        · right
          obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hwR
          exact ⟨t, ht, by rw [Nat.mod_eq_of_lt ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some, hget]⟩
      ring_sector := fun t => by
        have hrpos : 0 < ρList.length := by have := hok'.1; omega
        let t' := t % ρList.length
        have ht' : t' < ρList.length := Nat.mod_lt _ hrpos
        obtain ⟨hm2, hmend, hmid, hall⟩ := hok'.2.2.2.2.2.2.2.2 t' ht'
        refine ⟨mList.getD t' 0, hm2, ?_, ?_, ?_⟩
        · rw [R132_next_iter_snd]; dsimp only
          have hm1 : (t' + 1) % ρList.length = (t + 1) % ρList.length := Nat.mod_add_mod t ρList.length 1
          have hm2' : (t' + 2) % ρList.length = (t + 2) % ρList.length := Nat.mod_add_mod t ρList.length 2
          rwa [← hm1, ← hm2']
        · intro j hj0 hjm
          rw [R132_next_iter_snd]; dsimp only
          have hm1 : (t' + 1) % ρList.length = (t + 1) % ρList.length := Nat.mod_add_mod t ρList.length 1
          rw [← hm1]
          rcases hmid j hjm with rfl | hmem
          · omega
          · exact List.mem_toFinset.mpr hmem
        · intro w hadjw hwI
          have hm1 : (t' + 1) % ρList.length = (t + 1) % ρList.length := Nat.mod_add_mod t ρList.length 1
          have h := hall w
          rw [hm1] at h
          rcases h with hno | ⟨j, hjm, hj0, hjeq⟩
          · exfalso
            have hw1 : g132AdjBool (ρList.getD ((t + 1) % ρList.length) 0) w = true := hadjw
            have hw2 : I.contains w = true := by
              rw [List.contains_eq_mem, decide_eq_true_eq]
              exact List.mem_toFinset.mp hwI
            rw [hw1, hw2] at hno; cases hno
          · refine ⟨j, hj0, hjm, ?_⟩
            rw [R132_next_iter_snd]; dsimp only
            exact hjeq }

/-- **Witness 1 (`r = 5`)**: Single degree-5 interior vertex `I = {12}` with 5-ring
`ρ = [0, 17, 14, 13, 15]` inside `G132Map`. -/
def g132SingleVertDisk : G132Deg14Disk 5 :=
  mkG132Deg14Disk [12] [0, 17, 14, 13, 15] [2, 2, 2, 2, 2] (by decide +kernel)

/-- Non-vacuity corollary 1: `g132SingleVertDisk` has no rational Zero-Kempe Farkas certificate. -/
theorem g132SingleVertDisk_no_farkas_rat :
    ¬ ∃ w : (Fin 5 → Fin 4) → ℚ,
      (∀ κ, ¬ ProperRingColoring 5 4 κ → w κ = 0) ∧
      (∀ π : NCPartition 5, π.Proper →
        ∑ κ : Fin 5 → Fin 4, w κ * (ncBasisVec π κ : ℚ) = 0) ∧
      (∀ κ : Fin 5 → Fin 4, ProperRingColoring 5 4 κ →
        ¬ S0_disk g132SingleVertDisk.I 5 g132SingleVertDisk.ρ κ → 0 < w κ) :=
  G132_deg14_disk_no_zero_kempe_farkas_rat g132SingleVertDisk

/-- **Witness 2 (`r = 13`)**: 5-tile wrap-around disk `I = {12..35} ∪ {39}` (`25` interior vertices
hitting all 5 tiles around hub `0`, with non-injective outer `TileTree` immersion!) and 13-ring
`ρ = [0, 40, 8, 47, 1, 57, 5, 100, 11, 131, 7, 36, 37]`. -/
def g132Wrap5TileDisk : G132Deg14Disk 13 :=
  mkG132Deg14Disk
    [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 39]
    [0, 40, 8, 47, 1, 57, 5, 100, 11, 131, 7, 36, 37]
    [2, 4, 2, 7, 2, 7, 2, 7, 2, 5, 2, 2, 14]
    (by decide +kernel)

/-- Non-vacuity corollary 2: `g132Wrap5TileDisk` has no rational Zero-Kempe Farkas certificate. -/
theorem g132Wrap5TileDisk_no_farkas_rat :
    ¬ ∃ w : (Fin 13 → Fin 4) → ℚ,
      (∀ κ, ¬ ProperRingColoring 13 4 κ → w κ = 0) ∧
      (∀ π : NCPartition 13, π.Proper →
        ∑ κ : Fin 13 → Fin 4, w κ * (ncBasisVec π κ : ℚ) = 0) ∧
      (∀ κ : Fin 13 → Fin 4, ProperRingColoring 13 4 κ →
        ¬ S0_disk g132Wrap5TileDisk.I 13 g132Wrap5TileDisk.ρ κ → 0 < w κ) :=
  G132_deg14_disk_no_zero_kempe_farkas_rat g132Wrap5TileDisk

end FourColor.ZeroKempe.G132DiskImpossibility
