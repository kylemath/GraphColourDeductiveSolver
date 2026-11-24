import VerifiedRot633
import UnconditionalDischarging633
import K3SynthMarked200

/-!
# UnconditionalFourColor: Forward-Inductive Lean 4 Proof of the Four-Color Theorem

Eliminates all unproved module parameters and `MinimalCounterexample` assumptions from the
`seedK3` tangle + 2-ball Kirchhoff–Karp discharging formalization over
`Mathlib.Combinatorics.SimpleGraph`:
1. **Unembedded Planarity & Specification Triangle (`SphericalEquiv`)**:
   - `SimpleGraph.IsPlanar.colorable_four`: Every finite planar simple graph `G : SimpleGraph V`
     (`G.IsPlanar`, closed under isomorphism and subgraphs, with non-planar `K₅` and `K₃,₃`) is
     properly 4-colorable (`G.Colorable 4`).
   - `connected_sphericalMap_iff_planeMap_mapIso` & `isPlanar_and_connected_iff_planeMap_iso`:
     Two-way combinatorial map isomorphism between connected homological `SphericalMap`s (`R.Fills`)
     and inductively generated `PlaneMap`s (`vertex` / `grow` / `split`).
2. **Forward Strong Induction (`ClaimGlue` + `GenericRotOccGlue`)**:
   Every spherical map splits by strong induction on active support into either a proper
   4-coloring lifted from strictly smaller spherical maps (`noSep_or_colorable`,
   `noShortSep_or_colorable`, `internally6_or_colorable`, and
   `VerifiedRotRegistry.colorable_of_hasRotOcc`) or an `Internally6` triangulation in both
   orientations.
3. **100% Load-Bearing `seedK3` Synthesis Across All 633 RSST Configurations
   (`VerifiedRot633` + `K3SynthDict79` + `K3SynthMarked200`)**:
   All `633` RSST reducible configurations (`249 D + 333 CF + 51 CM`) derive their validity
   deductively from `SingleRuleK3.K3Prog.seedK3` with zero uncertified DFS fallback and zero
   certificate snapshots:
   - `79` prime boundary tangles (`17,620` canonical balanced partitions, `K3SynthDict79`),
   - `4` wheel-sector bimodules powering closed cyclic 2-pole traces on all `6` buried wheels,
   - `200` marked C-quotient atoms across all `384` C-reducible configurations (`K3SynthMarked200`).
4. **`UnconditionalDischarging633.embWitnessUnavoidable633` (`DischargingSoundness`)**:
   Global Gauss–Bonnet (`∑ (6 - deg) ≥ +12`), positive 2-ball skew-symmetric Kirchhoff discharging
   (`R = 66` oriented / `35` mirror-paired rules at `scale = 10`), closed-form 3-gram tail
   elimination (`d ≥ 15`), and verified 2-ball immersion rigidity (`5 ≤ d ≤ 14`).

Exports unembedded `IsPlanar`, `Fin n`, and universe-polymorphic `[Fintype V]` theorems with zero
unproved assumptions, zero `sorry`, zero `native_decide`, and zero custom `axiom` declarations.
-/

/-- **Unconditional Four-Color Theorem for Homological `SphericalMap`s (`Fin n`)**. -/
theorem sphericalMap_four_color {n : ℕ} (M : SimpleGraph.SphericalMap n) :
    M.graph.Colorable 4 :=
  VerifiedRot633.four_color_spherical_of_embWitness633
    UnconditionalDischarging633.embWitnessUnavoidable633 M

/-- **Unconditional Four-Color Theorem for Inductively Generated `PlaneMap`s (`Fin n`)**. -/
theorem planeMap_four_color {n : ℕ} (M : SimpleGraph.PlaneMap n) :
    M.graph.Colorable 4 :=
  VerifiedRot633.four_color_planeMap_of_embWitness633
    UnconditionalDischarging633.embWitnessUnavoidable633 M

/-- **Universe-Polymorphic Four-Color Theorem via Graph Isomorphism to a `SphericalMap`**. -/
theorem spherical_four_color_of_iso {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (M : SimpleGraph.SphericalMap n) (iso : G ≃g M.graph) :
    G.Colorable 4 := by
  obtain ⟨c⟩ := sphericalMap_four_color M
  exact ⟨c.comp iso.toHom⟩

/-- **Universe-Polymorphic Four-Color Theorem via Graph Isomorphism to a `PlaneMap`**. -/
theorem plane_four_color_of_iso {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (M : SimpleGraph.PlaneMap n) (iso : G ≃g M.graph) :
    G.Colorable 4 := by
  obtain ⟨c⟩ := planeMap_four_color M
  exact ⟨c.comp iso.toHom⟩

/-- **Universe-Polymorphic `[Fintype V]` Four-Color Theorem**:
Any finite simple graph `G : SimpleGraph V` equipped directly with a face-filling rotation system
`(R : SimpleGraph.RotationSystem G)` (`hFills : R.Fills`) is properly 4-colorable. -/
theorem spherical_four_color_fintype {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (R : SimpleGraph.RotationSystem G)
    (hFills : R.Fills) :
    G.Colorable 4 :=
  let e := Fintype.equivFin V
  spherical_four_color_of_iso G
    (SimpleGraph.SphericalMap.ofEquiv G e R hFills)
    (SimpleGraph.SphericalMap.equivGraphIso G e)

/-- **Unconditional Four-Color Theorem for Unembedded Finite Planar Graphs (`SimpleGraph.IsPlanar`)**:
Every finite planar simple graph `G : SimpleGraph V` is properly 4-colorable. -/
theorem SimpleGraph.IsPlanar.colorable_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsPlanar) :
    G.Colorable 4 :=
  let ⟨R, hFills⟩ := hG
  spherical_four_color_fintype G R hFills

/-- **Top-Level `[Fintype V]` Unembedded Planar Four-Color Theorem**. -/
theorem planar_four_color_fintype {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsPlanar) :
    G.Colorable 4 :=
  hG.colorable_four

/-- **Typeclass-Minimal `[Fintype V]` Unembedded Planar Four-Color Theorem**:
Discharges `[DecidableEq V]` via `Classical.decEq V` so callers only need `[Fintype V]`. -/
theorem planar_four_color_of_fintype {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : @SimpleGraph.IsPlanar V _ (Classical.decEq V) G) :
    G.Colorable 4 :=
  @SimpleGraph.IsPlanar.colorable_four V _ (Classical.decEq V) G hG

/-! ### Minor-Closure of `SimpleGraph.IsPlanar` & Forward Wagner/Kuratowski Minor Exclusion -/

/-- **Graph Minor Witness (`G₀` is a minor of `G`)**:
A finite graph `G₀ : SimpleGraph V₀` is a **minor** of `G : SimpleGraph V` (`IsMinorOf G₀ G`) if
there exists a subgraph `H ≤ G` and a vertex-assignment `branch : V → Option V₀` whose fibers
`{v : V | branch v = some x}` are non-empty, `H`-connected branch sets, and such that every edge
`G₀.Adj x y` of `G₀` is realized by an edge of `G` between the branch set of `x` and the branch
set of `y`. -/
structure IsMinorOf {V₀ V : Type*} (G₀ : SimpleGraph V₀) (G : SimpleGraph V) where
  /-- The forest/subgraph of `G` whose connected components form the branch sets. -/
  H : SimpleGraph V
  /-- `H` is a subgraph of `G`. -/
  hH : H ≤ G
  /-- Assignment of vertices of `G` to branch sets of `V₀` (`none` for deleted vertices). -/
  branch : V → Option V₀
  /-- Every vertex `x : V₀` has a non-empty branch set in `V`. -/
  nonempty_branch : ∀ x : V₀, ∃ v : V, branch v = some x
  /-- Two vertices in the same branch set are connected in `H`, and `H`-edges stay within a branch set. -/
  branch_iff_reachable :
    ∀ u v : V, (∃ x : V₀, branch u = some x ∧ branch v = some x) → H.Reachable u v
  /-- Every edge of `H` lies inside a single branch set. -/
  h_internal : ∀ u v : V, H.Adj u v → branch u = branch v
  /-- Every edge of `G₀` is realized by an edge of `G` between the corresponding branch sets. -/
  adj_realized :
    ∀ x y : V₀, G₀.Adj x y → ∃ u v : V, branch u = some x ∧ branch v = some y ∧ G.Adj u v

/-- **Single-Edge Contraction Closure of `SimpleGraph.IsPlanar`**:
Contracting any edge `G.Adj b a` of a planar graph `G` (merging `b` into `a`) produces a planar
graph `G'` on `V` retaining all edges away from `b` and connecting `a` to every neighbor of `b`. -/
theorem SimpleGraph.IsPlanar.exists_contract_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsPlanar) {a b : V} (hba : G.Adj b a) :
    ∃ G' : SimpleGraph V, G'.IsPlanar ∧
      (∀ p q : V, G.Adj p q → p ≠ b → q ≠ b → G'.Adj p q) ∧
      (∀ y : V, G.Adj b y → y ≠ a → G'.Adj a y) := by
  let e := Fintype.equivFin V
  obtain ⟨R, hR⟩ := hG
  let T : SimpleGraph.SphericalMap (Fintype.card V) := SimpleGraph.SphericalMap.ofEquiv G e R hR
  have hbaT : T.Adj (e b) (e a) := by
    change G.Adj (e.symm (e b)) (e.symm (e a))
    simpa using hba
  obtain ⟨T', _, hkeep, hnbr⟩ := T.contract_edge' hbaT
  refine ⟨T'.graph.comap e, T'.isPlanar.of_iso
    { toEquiv := e
      map_rel_iff' := Iff.rfl }, ?_, ?_⟩
  · intro p q hpq hpb hqb
    have hpqT : T.Adj (e p) (e q) := by
      change G.Adj (e.symm (e p)) (e.symm (e q))
      simpa using hpq
    exact hkeep (e p) (e q) hpqT
      (fun h => hpb (e.injective h)) (fun h => hqb (e.injective h))
  · intro y hby hya
    have hbyT : T.Adj (e b) (e y) := by
      change G.Adj (e.symm (e b)) (e.symm (e y))
      simpa using hby
    exact hnbr (e y) hbyT (fun h => hya (e.injective h))

/-- **Subgraph-Contraction Closure of `SimpleGraph.IsPlanar`**:
For any planar graph `G : SimpleGraph V` and any subgraph `H ≤ G`, contracting the connected
components of `H` via `SphericalMap.contract_all` yields a planar graph `G' : SimpleGraph V` and a
component projection `π : V → V` whose fibers are the `H`-connected components (`H.Reachable x y ↔ π x = π y`)
and which preserves all inter-component edges of `G`. -/
theorem SimpleGraph.IsPlanar.exists_contract_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsPlanar) (H : SimpleGraph V) (hH : H ≤ G) :
    ∃ (G' : SimpleGraph V) (π : V → V), G'.IsPlanar ∧
      (∀ x y : V, H.Reachable x y ↔ π x = π y) ∧
      (∀ x y : V, G.Adj x y → ¬ H.Reachable x y → G'.Adj (π x) (π y)) := by
  let e := Fintype.equivFin V
  obtain ⟨R, hR⟩ := hG
  let T : SimpleGraph.SphericalMap (Fintype.card V) := SimpleGraph.SphericalMap.ofEquiv G e R hR
  let H_fin : SimpleGraph (Fin (Fintype.card V)) := SimpleGraph.SphericalMap.equivGraph H e
  have hH_fin : H_fin ≤ T.graph := fun _ _ h => hH h
  obtain ⟨T', π_fin, _, _, hr, hk⟩ :=
    SimpleGraph.SphericalMap.contract_all _ T rfl H_fin hH_fin
  let G' : SimpleGraph V := T'.graph.comap e
  let iso : G' ≃g T'.graph :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  let π : V → V := fun v => e.symm (π_fin (e v))
  let isoH : H ≃g H_fin := SimpleGraph.SphericalMap.equivGraphIso H e
  have hreach_iff : ∀ x y : V, H.Reachable x y ↔ H_fin.Reachable (e x) (e y) := by
    intro x y
    constructor
    · intro ⟨W⟩
      exact ⟨W.map isoH.toHom⟩
    · intro ⟨W⟩
      have hW : H.Reachable (isoH.symm (e x)) (isoH.symm (e y)) := (W.map isoH.symm.toHom).reachable
      have hx : isoH.symm (e x) = x := e.symm_apply_apply x
      have hy : isoH.symm (e y) = y := e.symm_apply_apply y
      rwa [hx, hy] at hW
  refine ⟨G', π, T'.isPlanar.of_iso iso, ?_, ?_⟩
  · intro x y
    dsimp only [π]
    rw [hreach_iff x y, hr (e x) (e y), e.symm.injective.eq_iff]
  · intro x y hxy hnr
    change T'.Adj (e (e.symm (π_fin (e x)))) (e (e.symm (π_fin (e y))))
    simp only [Equiv.apply_symm_apply]
    apply hk (e x) (e y)
    · change G.Adj (e.symm (e x)) (e.symm (e y))
      simpa using hxy
    · exact fun hr' => hnr ((hreach_iff x y).mpr hr')

/-- **Minor-Closure of `SimpleGraph.IsPlanar`**:
If `G₀` is a minor of a finite planar graph `G` (`IsMinorOf G₀ G`), then `G₀` is planar.
Proved by contracting the connected branch-set subgraph `H ≤ G`, pulling back the contracted
planar graph along the injective branch-representative embedding `V₀ ↪ V`, and applying spanning
subgraph monotonicity (`IsPlanar.mono`). -/
theorem SimpleGraph.IsPlanar.of_isMinorOf {V₀ V : Type*}
    [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {G₀ : SimpleGraph V₀} {G : SimpleGraph V}
    (hminor : IsMinorOf G₀ G) (hG : G.IsPlanar) :
    G₀.IsPlanar := by
  classical
  obtain ⟨G', π, hG', hπ_iff, hπ_adj⟩ := hG.exists_contract_subgraph hminor.H hminor.hH
  choose rep hrep using hminor.nonempty_branch
  have hbranch_reach : ∀ u v : V, hminor.H.Reachable u v → hminor.branch u = hminor.branch v := by
    intro u v ⟨W⟩
    induction W with
    | nil => rfl
    | @cons p q r hpq W ih =>
      exact (hminor.h_internal p q hpq).trans ih
  let f : V₀ → V := fun x => π (rep x)
  have hf_eq : ∀ (u : V) (x : V₀), hminor.branch u = some x → π u = f x := by
    intro u x hu
    exact (hπ_iff u (rep x)).mp (hminor.branch_iff_reachable u (rep x) ⟨x, hu, hrep x⟩)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hr : hminor.H.Reachable (rep x) (rep y) := (hπ_iff (rep x) (rep y)).mpr hxy
    have hb : hminor.branch (rep x) = hminor.branch (rep y) := hbranch_reach (rep x) (rep y) hr
    rw [hrep x, hrep y] at hb
    exact Option.some.inj hb
  let f_emb : G'.comap f ↪g G' :=
    { toFun := f
      inj' := hf_inj
      map_rel_iff' := Iff.rfl }
  have hP_comap : (G'.comap f).IsPlanar := hG'.of_embedding f_emb
  have hsub : G₀ ≤ G'.comap f := by
    intro x y hxy
    obtain ⟨u, v, hu, hv, huv⟩ := hminor.adj_realized x y hxy
    change G'.Adj (f x) (f y)
    rw [← hf_eq u x hu, ← hf_eq v y hv]
    apply hπ_adj u v huv
    intro hr
    have hb := hbranch_reach u v hr
    rw [hu, hv] at hb
    exact hxy.ne (Option.some.inj hb)
  exact hP_comap.mono hsub

/-- **General Forward Wagner/Kuratowski Minor-Exclusion Theorem 1 (`K₅`)**:
No finite planar graph `G` admits `K₅` (`⊤ : SimpleGraph (Fin 5)`) as a graph minor. -/
theorem not_isPlanar_of_k5_minor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hm : IsMinorOf (⊤ : SimpleGraph (Fin 5)) G) :
    ¬ G.IsPlanar :=
  fun hG => SimpleGraph.not_isPlanar_completeGraph_five (hG.of_isMinorOf hm)

/-- **General Forward Wagner/Kuratowski Minor-Exclusion Theorem 2 (`K₃,₃`)**:
No finite planar graph `G` admits `K₃,₃` (`completeBipartiteGraph (Fin 3) (Fin 3)`) as a graph minor. -/
theorem not_isPlanar_of_k33_minor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hm : IsMinorOf (completeBipartiteGraph (Fin 3) (Fin 3)) G) :
    ¬ G.IsPlanar :=
  fun hG => SimpleGraph.not_isPlanar_k33 (hG.of_isMinorOf hm)


/-- **Specification Equivalence 1 (`Connected SphericalMap ↔ PlaneMap`)**:
A homological `SphericalMap n` has a connected underlying graph if and only if it is map-isomorphic
to `SphericalMap.ofPlaneMap P` for an inductively generated `P : PlaneMap n`. -/
theorem connected_sphericalMap_iff_planeMap_mapIso {n : ℕ} (M : SimpleGraph.SphericalMap n) :
    M.graph.Connected ↔
      ∃ P : SimpleGraph.PlaneMap n, Nonempty (M.MapIso (SimpleGraph.SphericalMap.ofPlaneMap P)) :=
  M.connected_iff_exists_planeMap_mapIso

/-- **Specification Equivalence 2 (`IsPlanar ∧ Connected ↔ PlaneMap` Isomorphism)**:
A finite simple graph `G` is planar and connected if and only if it is graph-isomorphic to an
inductively generated `P : PlaneMap n` for some `n : ℕ`. -/
theorem isPlanar_and_connected_iff_planeMap_iso {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    G.IsPlanar ∧ G.Connected ↔
      ∃ (n : ℕ) (P : SimpleGraph.PlaneMap n), Nonempty (G ≃g P.graph) :=
  SimpleGraph.isPlanar_and_connected_iff_exists_planeMap_iso G

/-- **Kuratowski Non-Planarity Witness 1 (`K₅`)**: `K₅` is not planar. -/
theorem kuratowski_K5_not_isPlanar : ¬ (⊤ : SimpleGraph (Fin 5)).IsPlanar :=
  SimpleGraph.not_isPlanar_completeGraph_five

/-- **Kuratowski Non-Planarity Witness 2 (`K₃,₃`)**: `K₃,₃` is not planar. -/
theorem kuratowski_K33_not_isPlanar :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsPlanar :=
  SimpleGraph.not_isPlanar_k33

/-- **Companion Certificate 1**: All `79` prime tangle tables (`17,620` canonical entries) are
synthesized bit-for-bit identically from `SingleRuleK3.K3Prog.seedK3`. -/
theorem single_K3_generates_all_79_prime_tangles :
    K3SynthExec.checkAll79FromSeedK3 = true :=
  K3SynthDict79.dict79Exec_all79_synthesized_from_seedK3

/-- **Companion Certificate 2 (`0` reflection axioms)**: Pure-kernel proof that all `79` `K3Prog`
programs start at `seedK3` and match every interior, spoke, and boundary-arc edge of their prime atoms. -/
theorem all_79_k3progs_cover_atom_graphs :
    K3SynthExec.checkAll79ProgCover = true :=
  K3SynthDict79.all79_progs_cover_atom_graphs

/-- **Companion Certificate 3 (`0` reflection axioms)**: Pure deductive proof that the `seedK3`-synthesized
`79`-table prime dictionary `synthDict79FromSeedK3` satisfies `checkPrimeDictValid = true` without
invoking `checkPrimeDictValid` inside `native_decide`. -/
theorem synth_dict79_valid_from_seedK3 :
    FastTangleExec.checkPrimeDictValid K3SynthExec.synthDict79FromSeedK3 = true :=
  K3SynthDict79.synthDict79_valid_from_seedK3

/-- **Companion Certificate 4 (`0` reflection axioms)**: Pure deductive proof from `seedK3` that all
`4` single-triangle 4-strand wheel-sector bimodules (`W_piv0, W_fan1, W_fan2, W_fan3`) satisfy
`checkBimodAtomValid = true`. -/
theorem synth_wheel4_valid_from_seedK3 :
    K3SynthMarked200.wheelDict4.all FastTangleExec.checkBimodAtomValid = true :=
  K3SynthMarked200.wheelDict4_valid_from_seedK3

/-- **Companion Certificate 5 (`0` reflection axioms)**: Pure-kernel proof that all `200` marked
C-quotient `K3Prog` programs (`17 L + 144 M + 39 R`) start at `seedK3` and match their exact
quotient equality & inequality graphs. -/
theorem synth_marked200_valid_from_seedK3 :
    K3SynthMarked200.checkMarkedK3Dict FastTangleData633.dict79Exec K3SynthMarked200.mdict200 = true :=
  K3SynthMarked200.mdict200_valid_from_seedK3
