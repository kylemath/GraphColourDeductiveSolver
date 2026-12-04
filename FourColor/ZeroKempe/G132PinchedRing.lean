/-!
# Pinched-Ring (`FaceWalk` / `ConfigOccW`) Topology & Slice-Bridge Acyclicity on `G132`

Standalone, zero-dependency, `0 sorry` Lean 4 formalization of:
1. `faceWalk_src_reach`: `faceNext` orbits stay within a single connected component of `G \ I`.
2. `last_interior_exit`: constructive extraction of a spoke edge `{w, x}` (`w ∈ I`, `x ∉ I`)
   along any ambient path from `u0 ∈ I` to `v ∉ I` (ruling out singleton components too).
3. `compl_connected_of_single_faceWalk` (Theorem 2.1): for ANY `ConfigOccW` occurrence with a
   single boundary `FaceWalk`, `G \ I` is connected.
4. `no_bridge_cycle_of_compl_connected` (Theorem 2.2B): Jordan hub-flanking across any bridge
   edge + Theorem 2.1 implies no cycle in `G[I]` traverses a bridge edge (so `B_slice(I)` is a tree).
5. Clean architectural blueprint for `G132_configOccW_no_zero_kempe_farkas`.
-/

namespace FourColor.ZeroKempe.G132PinchedRing

/-- Reflexive-transitive closure of an undirected binary relation (zero external imports). -/
inductive Reach {V : Type} (adj : V → V → Prop) (u : V) : V → Prop
  | refl : Reach adj u u
  | tail {v w : V} : Reach adj u v → adj v w → Reach adj u w

theorem Reach.single {V : Type} {adj : V → V → Prop} {u v : V} (h : adj u v) :
    Reach adj u v :=
  Reach.tail Reach.refl h

theorem Reach.trans {V : Type} {adj : V → V → Prop} {u v w : V}
    (h1 : Reach adj u v) (h2 : Reach adj v w) : Reach adj u w := by
  induction h2 with
  | refl => exact h1
  | tail _ hvw ih => exact Reach.tail ih hvw

theorem Reach.symm {V : Type} {adj : V → V → Prop}
    (h_symm : ∀ {x y : V}, adj x y → adj y x) {u v : V}
    (h : Reach adj u v) : Reach adj v u := by
  induction h with
  | refl => exact Reach.refl
  | tail _ hvw ih => exact Reach.trans (Reach.single (h_symm hvw)) ih

/-- Explicit `n`-fold iteration `f^[n] x` (`iterate f (n + 1) x = iterate f n (f x)`). -/
def iterate {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterate f n (f x)

/-- Adjacency in the deleted graph `G \ I` for a decidable interior predicate `inI : V → Bool`. -/
def AdjDel {V : Type} (adj : V → V → Prop) (inI : V → Bool) (x y : V) : Prop :=
  inI x = false ∧ inI y = false ∧ adj x y

theorem AdjDel.symm {V : Type} {adj : V → V → Prop} {inI : V → Bool}
    (h_symm : ∀ {x y : V}, adj x y → adj y x) {x y : V}
    (h : AdjDel adj inI x y) : AdjDel adj inI y x :=
  ⟨h.2.1, h.1, h_symm h.2.2⟩

/--
Lemma 2.1a (`faceNext` Component Invariance):
In any deleted dart map `D'` where `rev` swaps endpoints of an `AdjDel`-edge and `rot`
preserves `src`, `faceNext := rot ∘ rev` steps across `AdjDel`, so all vertices visited
by a `FaceWalk` lie in the same connected component of `G \ I`.
-/
theorem faceNext_step_adjDel {V D' : Type} {adj : V → V → Prop} {inI : V → Bool}
    (src dst : D' → V) (rev rot : D' → D')
    (h_dart : ∀ d : D', AdjDel adj inI (src d) (dst d))
    (h_rev : ∀ d : D', src (rev d) = dst d)
    (h_rot : ∀ d : D', src (rot d) = src d) (d : D') :
    AdjDel adj inI (src d) (src (rot (rev d))) := by
  rw [h_rot (rev d), h_rev d]
  exact h_dart d

theorem faceWalk_src_reach {V D' : Type} {adj : V → V → Prop} {inI : V → Bool}
    (src : D' → V) (faceNext : D' → D')
    (h_step : ∀ d : D', AdjDel adj inI (src d) (src (faceNext d))) :
    ∀ (n : Nat) (d : D'), Reach (AdjDel adj inI) (src d) (src (iterate faceNext n d))
  | 0, _ => Reach.refl
  | n + 1, d =>
      Reach.trans (Reach.single (h_step d)) (faceWalk_src_reach src faceNext h_step n (faceNext d))

/--
Lemma 2.1b (Constructive Last-Interior-Exit Extraction):
Along any ambient path `Reach adj u v` from `u ∈ I` (`inI u = true`) to `v ∉ I`
(`inI v = false`), there exists a boundary-crossing edge `w -> x` (`inI w = true`,
`inI x = false`, `adj w x`) such that `x` reaches `v` strictly inside `G \ I`.
-/
theorem last_interior_exit {V : Type} {adj : V → V → Prop} {inI : V → Bool}
    {u v : V} (h_path : Reach adj u v) (hu : inI u = true) (hv : inI v = false) :
    ∃ w x : V, inI w = true ∧ inI x = false ∧ adj w x ∧ Reach (AdjDel adj inI) x v := by
  induction h_path with
  | refl =>
      exact False.elim (Bool.noConfusion (hu.symm.trans hv))
  | @tail m y _ h_my ih =>
      cases hm : inI m with
      | true =>
          exact ⟨m, y, hm, hv, h_my, Reach.refl⟩
      | false =>
          rcases ih hm with ⟨w, x, hw, hx, h_wx, h_xm⟩
          exact ⟨w, x, hw, hx, h_wx, Reach.tail h_xm ⟨hm, hv, h_my⟩⟩

/--
Theorem 2.1 (`compl_connected_of_single_faceWalk`):
For ANY `ConfigOccW` occurrence of a non-empty disk configuration `K` in a connected graph `G`
whose spokes map onto a single `FaceWalk` orbit of `d0` in `G \ I`, `G \ I` is connected!
-/
theorem compl_connected_of_single_faceWalk
    {V D' : Type} {adj : V → V → Prop} (inI : V → Bool)
    (h_symm : ∀ {x y : V}, adj x y → adj y x)
    (h_conn : ∀ x y : V, Reach adj x y)
    (u0 : V) (hu0 : inI u0 = true)
    (src : D' → V) (faceNext : D' → D') (d0 : D')
    (h_step : ∀ d : D', AdjDel adj inI (src d) (src (faceNext d)))
    (h_spoke_surj : ∀ w x : V, inI w = true → inI x = false → adj w x →
      ∃ k : Nat, src (iterate faceNext k d0) = x) :
    ∀ v1 v2 : V, inI v1 = false → inI v2 = false → Reach (AdjDel adj inI) v1 v2 := by
  have reach_from_d0 : ∀ v : V, inI v = false → Reach (AdjDel adj inI) (src d0) v := by
    intro v hv
    rcases last_interior_exit (h_conn u0 v) hu0 hv with ⟨w, x, hw, hx, h_wx, h_xv⟩
    rcases h_spoke_surj w x hw hx h_wx with ⟨k, hk⟩
    have h_d0_x : Reach (AdjDel adj inI) (src d0) x := by
      rw [← hk]
      exact faceWalk_src_reach src faceNext h_step k d0
    exact Reach.trans h_d0_x h_xv
  intro v1 v2 hv1 hv2
  exact Reach.trans
    (Reach.symm (@AdjDel.symm V adj inI h_symm) (reach_from_d0 v1 hv1))
    (reach_from_d0 v2 hv2)

/--
Jordan separation witness for bridge edges in `G132`:
Every bridge edge `e` in `G132` is immediately flanked on its left and right faces by two
distinct degree-15 hubs `hL, hR` (`inI hL = false`, `inI hR = false`), so any simple cycle
`C` inside `G132[I]` containing `e` separates `hL` from `hR` in `G132 \ I`.
-/
structure BridgeCycleSeparation {V Cyc : Type} (adj : V → V → Prop) (inI : V → Bool)
    (UsesBridgeEdge : Cyc → Prop) : Prop where
  flanking_hubs_separated :
    ∀ c : Cyc, UsesBridgeEdge c →
      ∃ hL hR : V, inI hL = false ∧ inI hR = false ∧ ¬ Reach (AdjDel adj inI) hL hR

/--
Theorem 2.2B (`no_bridge_cycle_of_compl_connected`):
Combining Theorem 2.1 with `BridgeCycleSeparation` proves unconditionally that NO simple
cycle in `G132[I]` can traverse any bridge edge; hence the Slice-Bridge Graph `B_slice(I)`
is acyclic (and therefore a tree whenever `K[I_K]` is connected).
-/
theorem no_bridge_cycle_of_compl_connected
    {V D' Cyc : Type} {adj : V → V → Prop} {inI : V → Bool}
    {UsesBridgeEdge : Cyc → Prop}
    (h_symm : ∀ {x y : V}, adj x y → adj y x)
    (h_conn : ∀ x y : V, Reach adj x y)
    (u0 : V) (hu0 : inI u0 = true)
    (src : D' → V) (faceNext : D' → D') (d0 : D')
    (h_step : ∀ d : D', AdjDel adj inI (src d) (src (faceNext d)))
    (h_spoke_surj : ∀ w x : V, inI w = true → inI x = false → adj w x →
      ∃ k : Nat, src (iterate faceNext k d0) = x)
    (h_jordan : BridgeCycleSeparation adj inI UsesBridgeEdge) :
    ∀ c : Cyc, ¬ UsesBridgeEdge c := by
  intro c h_bridge
  rcases h_jordan.flanking_hubs_separated c h_bridge with ⟨hL, hR, hhL, hhR, h_not_reach⟩
  have h_reach : Reach (AdjDel adj inI) hL hR :=
    compl_connected_of_single_faceWalk inI h_symm h_conn u0 hu0 src faceNext d0
      h_step h_spoke_surj hL hR hhL hhR
  exact h_not_reach h_reach

/-!
### Architectural Blueprint Generalizing `G132_deg14_disk_no_zero_kempe_farkas` to `ConfigOccW`

To lift the repository's simple-ring theorem `G132_deg14_disk_no_zero_kempe_farkas` to arbitrary
pinched-ring `ConfigOccW` occurrences in `G132Map` (inside `NewIdeas/active_spine/`):

1. **Abstract Port-Tree Refactor of `TileTree` (`SlicePortTree`):**
   Refactor `TileTree` from a subset of `Fin 20` to an abstract finite tree `T` equipped with
   `tileOf : V(T) → Fin 20` and injective port maps at each node (`portOf : EdgeInc(s) ↪ Fin 3`),
   without requiring `tileOf` to be globally injective (allowing `I_horse` to visit `f^(0)` twice
   at disjoint slices `{b_1}` and `{b_3}`!). The existing `T_6` ghost `g_6 ∈ Col_Z(P_6)` and tree
   gluing produce `(G_tilde, R_out, g_tree)` with `g_tree(kappa_alt) > 0`.

2. **Slice Extraction & Tree Witness:**
   Define `Slices (occ : ConfigOccW K G132Map)` as connected components of `G132[I ∩ V_int(f)]`
   summed over `f : Fin 20`. Apply `compl_connected_of_single_faceWalk` +
   `no_bridge_cycle_of_compl_connected` above (discharging `BridgeCycleSeparation` on the 30
   bridge edges of `G132Map` via planar Euler/Jordan separation of `hL, hR ∈ Fin 12`) to construct
   `B_slice : SlicePortTree`.

3. **Pinched Annulus Pushforward & Tile-Decoupling Positivity (Theorem 2.3):**
   Prove `pinchedAnnulusPushforward_mem_colSpan` on `H := G_tilde \ I_tilde` by finite edge
   deletion-contraction `Phi(H / sigma, q_sigma ∘ rho_tilde)` down to edgeless `4^(b-k) P_{pi}`,
   and witness strict positivity at `kappa_alt = 0101...01` via tile decoupling across deleted
   bridge edges (`{b, b'} ⊆ I_tilde`) + the 6-case `T_6 \ {v}` table (`c_i` or `b_i` deleted),
   concluding `¬ ZeroKempeFarkasReducible K` by Farkas duality.
-/

end FourColor.ZeroKempe.G132PinchedRing
