import ThreeConeFarkas

/-!
# TangleCore: Unified Two-Cone Farkas Reducibility Registry (`D` & `C`, `w₃ ≡ 0`)

Connects verified reducible RSST configuration entries directly to `SphericalMap` 4-colourability
exclusively through static **Two-Cone Farkas Duality** (`FourColor.ThreeConeFarkas`, `w₃ ≡ 0`):

1. **`TangleDEntry` (`249` D-reducible patches, zero contractions)**:
   Every `V_4`-normalized proper ring colouring `κ` lies in `InTwoConeBasin cf.r (ExtendsConf cf) t κ`,
   which compiles via `twoConeBasinFarkasWeight` into a static zero-round Two-Cone Farkas certificate
   (`w₁ + w₂ = -1 < 0` on the basin outside `S₀`, `≥ 0` on every surviving Catalan `1`- and `2`-cube,
   `w₃ ≡ 0`), yielding `T.graph.Colorable 4` via `colorable_of_two_cone_basin` (zero `GoodT`).

2. **`TangleCEntry` (`384` C-reducible patches, unified contraction stratum)**:
   Contracting the loop-free subgraph `X` (`contract_reducer_ofM`) produces a smaller spherical map
   whose 4-colouring pulls back into `ExtendsConfX cf eqR eqI`; Relative Two-Cone Farkas
   (`ExtendsConfX ⊆ InTwoConeBasin cf.r (ExtendsConf cf) t`, `w₃ ≡ 0`) then yields
   `T.graph.Colorable 4` via the exact same `colorable_of_two_cone_basin` theorem.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero procedural `GoodT`.
-/

namespace TangleEngine

open DCheck DCheck.R2 SimpleGraph SimpleGraph.SphericalMap
open KempeSlide ShortCycleFill SphericalTriangulation CliqueLift
open SimpleGraph.SphericalMap.ClaimGlue (SmallerColorable Internally6 OccursW)
open FourColor.ThreeConeFarkas
  (V4ProperRingCol InTwoConeBasin ExtendsConf ExtendsConfX colorable_of_two_cone_basin
   v4Shift xorFin4_injective)

/-- Verified D-reducible patch entry: closes directly via Two-Cone Farkas (`S_init = True`, `w₃ ≡ 0`). -/
structure TangleDEntry where
  poolId : Nat
  cf : DCheck18.Conf
  hr2 : 2 ≤ cf.r
  hsym : ∀ a b, intAdjOf (Conf.of18 cf) a b = true → intAdjOf (Conf.of18 cf) b a = true
  hloop : ∀ a, intAdjOf (Conf.of18 cf) a a = false
  hBasin : ∃ t : Nat, ∀ κ : Fin cf.r → Fin 4,
    V4ProperRingCol cf.r κ →
    InTwoConeBasin cf.r (ExtendsConf (Conf.of18 cf)) t κ

theorem TangleDEntry.colorable {n : Nat} (e : TangleDEntry) {T : SphericalMap n}
    (h : OccursW e.cf T) (IH : SmallerColorable T) : T.graph.Colorable 4 := by
  obtain ⟨G, ρ, ι, O, hlt⟩ := h
  obtain ⟨cG⟩ := IH n G (by rw [natCard_support_eq, natCard_support_eq]; exact hlt)
  obtain ⟨t, hB⟩ := e.hBasin
  exact colorable_of_two_cone_basin (Conf.of18 e.cf) e.hr2 e.hsym O
    (fun _ => True) (fun κ hκ _ => hB κ hκ)
    (c₀ := fun x => cG x) (fun _ _ huv _ _ => cG.valid huv) trivial

/-- Verified C-reducible patch entry: unified across all 384 C-reducible RSST configurations,
closing via `contract_reducer_ofM` + Relative Two-Cone Farkas (`S_init = ExtendsConfX`, `w₃ ≡ 0`). -/
structure TangleCEntry where
  poolId : Nat
  cf : DCheck18.Conf
  eqR : List (Nat × Nat)
  eqI : List (Nat × Nat)
  lbl : List Nat
  hadmM : admissibleXM (Conf.of18 cf) eqR eqI lbl = true
  hr2 : 2 ≤ cf.r
  hsym : ∀ a b, intAdjOf (Conf.of18 cf) a b = true → intAdjOf (Conf.of18 cf) b a = true
  hloop : ∀ a, intAdjOf (Conf.of18 cf) a a = false
  hrr : ∀ a, a < cf.m → ∀ t ∈ cf.ringAdj[a]!, t < cf.r
  hBasin : ∃ t : Nat, ∀ κ : Fin cf.r → Fin 4,
    V4ProperRingCol cf.r κ →
    ExtendsConfX (Conf.of18 cf) eqR eqI κ →
    InTwoConeBasin cf.r (ExtendsConf (Conf.of18 cf)) t κ

def OccursTangleC {n : Nat} (e : TangleCEntry) (T : SphericalMap n) : Prop :=
  ∃ (G : SphericalMap n) (ρ : Nat → Fin n) (ι : Fin e.cf.m → Fin n),
    ConfigOccW T G e.cf.r e.cf.m ρ ι (intAdjOf (Conf.of18 e.cf)) (ringAdjOf (Conf.of18 e.cf)) ∧
    OccExact T e.cf.r ρ ι (intAdjOf (Conf.of18 e.cf)) (ringAdjOf (Conf.of18 e.cf)) ∧
    RingCoh (Conf.of18 e.cf) e.eqR e.lbl ρ ∧
    RingD1 (Conf.of18 e.cf) e.eqR e.lbl ρ ∧
    NoClassChord T (Conf.of18 e.cf) e.eqR e.lbl ρ

theorem TangleCEntry.colorable_of_loopFree {n : Nat} (e : TangleCEntry) {T G : SphericalMap n}
    {ρ : Nat → Fin n} {ι : Fin e.cf.m → Fin n}
    (O : ConfigOccW T G e.cf.r e.cf.m ρ ι (intAdjOf (Conf.of18 e.cf)) (ringAdjOf (Conf.of18 e.cf)))
    (hex : OccExact T e.cf.r ρ ι (intAdjOf (Conf.of18 e.cf)) (ringAdjOf (Conf.of18 e.cf)))
    (hlab : XLoopFree (Conf.of18 e.cf) e.eqR e.eqI ρ ι G) (IH : SmallerColorable T) :
    T.graph.Colorable 4 := by
  obtain ⟨T', π, hcard, hGe, hR, hI⟩ :=
    ConfigOccW.contract_reducer_ofM (Conf.of18 e.cf) e.eqR e.eqI e.hloop e.hrr O hex hlab
      (fun H _ hle hne => contract_subgraph T H hle hne)
  obtain ⟨col⟩ := IH n T' hcard
  let c₀ : Fin n → Fin 4 := fun x => col (π x)
  have hc₀ : ProperOff G.graph O.hole c₀ := fun _ _ huv _ _ => col.valid (hGe _ _ huv)
  let b₀ : Fin 4 := c₀ (ρ 0)
  have hb_inj : Function.Injective (v4Shift b₀) := xorFin4_injective b₀.isLt
  have hX : ExtendsConfX (Conf.of18 e.cf) e.eqR e.eqI
      (fun i : Fin e.cf.r => v4Shift b₀ (c₀ (ρ i.val))) :=
    ⟨fun a => v4Shift b₀ (col (π (ι a))),
     fun a t _ hat =>
       ⟨fun h => congrArg (v4Shift b₀) (congrArg col ((hR a t hat).1 h).symm),
        fun h heq => (col.valid ((hR a t hat).2 h)).symm (hb_inj heq)⟩,
     fun a b hab =>
       ⟨fun h => congrArg (v4Shift b₀) (congrArg col ((hI a b hab).1 h)),
        fun h heq => col.valid ((hI a b hab).2 h) (hb_inj heq)⟩⟩
  obtain ⟨t, hB⟩ := e.hBasin
  exact colorable_of_two_cone_basin (Conf.of18 e.cf) e.hr2 e.hsym O
    (ExtendsConfX (Conf.of18 e.cf) e.eqR e.eqI) hB hc₀ hX

theorem TangleCEntry.colorable {n : Nat} (e : TangleCEntry) {T : SphericalMap n}
    (h : OccursTangleC e T) (IH : SmallerColorable T) : T.graph.Colorable 4 := by
  obtain ⟨G, ρ, ι, O, hex, hcoh, hD1, hch⟩ := h
  exact e.colorable_of_loopFree O hex
    (ConfigOccW.xGraph_labels_merge _ e.eqR e.eqI e.lbl e.hadmM e.hloop O hcoh hD1 hch) IH

/-- Complete unavoidable-set registry covering the two reducibility strata: `D` (249) and `C` (384). -/
structure TangleRegistry where
  D : List TangleDEntry
  C : List TangleCEntry

def TangleRegistry.Contains {n : Nat} (R : TangleRegistry) (T : SphericalMap n) : Prop :=
  (∃ e ∈ R.D, OccursW e.cf T) ∨
  (∃ e ∈ R.C, OccursTangleC e T)

end TangleEngine
