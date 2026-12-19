import SteinbergerContractionFreeR14Spine
import SteinbergerAllDegSpine

open SteinbergerContractionFreeR14Spine

private def toZone : Zone → SteinbergerAllDeg.Zone
  | .H => .H
  | .B => .B
  | .I => .I

private def toEdge {V : Type} (e : EdgeContrib V) : SteinbergerAllDeg.EdgeContrib V :=
  ⟨e.u, e.v, e.cu, e.cv, e.hcons⟩

private def toFace {V : Type} (f : FaceContrib V) : SteinbergerAllDeg.FaceContrib V :=
  ⟨f.a, f.b, f.c, f.ca, f.cb, f.cc, f.hcons⟩

private def toWing {V : Type} (w : WingTauContrib V) : SteinbergerAllDeg.WingTauContrib V :=
  ⟨w.v, w.u, w.w, w.tauI, w.tauHB, w.hnonneg, w.hle⟩

private theorem sumEdge_eq {V : Type} [DecidableEq V] :
    ∀ (es : List (EdgeContrib V)) (x : V),
      SteinbergerAllDeg.sumEdgeAt (es.map toEdge) x = sumEdgeAt es x
  | [], _ => rfl
  | _ :: rest, x => congrArg (_ + ·) (sumEdge_eq rest x)

private theorem sumFace_eq {V : Type} [DecidableEq V] :
    ∀ (fs : List (FaceContrib V)) (x : V),
      SteinbergerAllDeg.sumFaceAt (fs.map toFace) x = sumFaceAt fs x
  | [], _ => rfl
  | _ :: rest, x => congrArg (_ + ·) (sumFace_eq rest x)

private theorem sumWing_eq {V : Type} [DecidableEq V] :
    ∀ (ws : List (WingTauContrib V)) (x : V),
      SteinbergerAllDeg.sumWingAt (ws.map toWing) x = sumWingAt ws x
  | [], _ => rfl
  | _ :: rest, x => congrArg (_ + ·) (sumWing_eq rest x)

private theorem finalCharge_eq {V : Type} [DecidableEq V] (S : ℤ) (deg : V → ℤ)
    (es : List (EdgeContrib V)) (fs : List (FaceContrib V)) (ws : List (WingTauContrib V)) (x : V) :
    SteinbergerAllDeg.finalChargeUb S deg (es.map toEdge) (fs.map toFace) (ws.map toWing) x =
      finalChargeUb S deg es fs ws x := by
  dsimp [SteinbergerAllDeg.finalChargeUb, finalChargeUb]
  rw [sumEdge_eq, sumFace_eq, sumWing_eq]

theorem SteinbergerContractionFreeR14SpineProved.theoremProved :
    SteinbergerContractionFreeR14Spine.Statement := by
  refine ⟨?_, SteinbergerAllDeg.high_degree_tail_strict_neg,
    SteinbergerAllDeg.karp_debruijn_cycle_telescope,
    fun a q B ha hq => SteinbergerAllDeg.dantzig_wolfe_convex_hull_tile_sound a q B ha hq,
    fun a phiI theta R td ha hs hd => SteinbergerAllDeg.dantzig_wolfe_convex_hull_seam_sound a phiI theta R td ha hs hd⟩
  intro V _ _ S hS deg zone heuler es fs ws hHB hI
  refine SteinbergerAllDeg.steinberger_hbi_spherical_contradiction S hS deg (fun x => toZone (zone x))
    heuler (es.map toEdge) (fs.map toFace) (ws.map toWing) ?_ ?_
  · intro x hx
    rw [finalCharge_eq]
    apply hHB x
    cases hzx : zone x <;> simp [toZone, hzx] at hx ⊢
  · intro x hx
    rw [finalCharge_eq]
    apply hI x
    cases hzx : zone x <;> simp [toZone, hzx] at hx ⊢
