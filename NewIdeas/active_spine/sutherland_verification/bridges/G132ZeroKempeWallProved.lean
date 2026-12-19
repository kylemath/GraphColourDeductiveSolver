import G132ZeroKempeWall
import G132DiskImpossibility

open FourColor.PlanarSpanFarkas
open FourColor.ZeroKempeObstruction
open FourColor.ZeroKempe.G132SphericalMap
open FourColor.ZeroKempe.G132ZeroKempeBridge
open FourColor.ZeroKempe.G132DiskImpossibility

private def toSourceDisk {r : ℕ} (D : G132ZeroKempeWall.Deg14Disk G132 R132.next r) :
    G132Deg14Disk r :=
  ⟨D.I, D.nonempty, D.deg_le_14, D.ρ, D.r_pos, D.per, D.inj, D.ring_disjoint,
   D.ring_adj, D.nbr_on_ring, D.ring_sector⟩

private def ofSourceDisk {r : ℕ} (D : G132Deg14Disk r) :
    G132ZeroKempeWall.Deg14Disk G132 R132.next r :=
  ⟨D.I, D.nonempty, D.deg_le_14, D.ρ, D.r_pos, D.per, D.inj, D.ring_disjoint,
   D.ring_adj, D.nbr_on_ring, D.ring_sector⟩

private def ofSourceNCP {r : ℕ} (π : FourColor.PlanarSpanFarkas.NCPartition r) :
    G132ZeroKempeWall.NCPartition r :=
  ⟨π.rep, π.rep_le, π.rep_idem, π.nonCrossing⟩

private theorem faceRel132_iff (d e : G132.Dart) :
    R132.FaceRelation d e ↔ Relation.EqvGen (fun a b : G132.Dart => b = R132.next a.symm) d e := by
  constructor
  · intro h; induction h with
    | refl a => exact .refl a
    | step a => exact .rel a (R132.faceNext a) rfl
    | symm _ ih => exact .symm _ _ ih
    | trans _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · intro h; induction h with
    | rel a b hab => rw [hab]; exact .step a
    | refl a => exact .refl a
    | symm _ _ _ ih => exact .symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem G132ZeroKempeWallProved.theoremProved : G132ZeroKempeWall.Statement := by
  refine ⟨G132, inferInstance, R132.next, ?_, G132_colorable_four, G132_degree_dichotomy,
    ⟨ofSourceDisk g132SingleVertDisk⟩, ⟨ofSourceDisk g132Wrap5TileDisk⟩, ?_, ?_⟩
  · let eqv : R132.Face ≃ (Quotient (Relation.EqvGen.setoid fun a b : G132.Dart => b = R132.next a.symm) ⊕
        { _u : Unit // IsEmpty G132.Dart }) :=
      Equiv.sumCongr (Quotient.congr (Equiv.refl G132.Dart) faceRel132_iff) (Equiv.refl _)
    refine ⟨G132_connected, R132.next_fst, R132.cyclic, ?_⟩
    rw [← Nat.card_congr eqv, R132_card_face, G132_natCard_edgeSet]
  · intro r D ⟨w, hsupp, hnull, hpos⟩
    exact G132_deg14_disk_no_zero_kempe_farkas_rat (toSourceDisk D)
      ⟨w, hsupp, fun π hπ => hnull (ofSourceNCP π) hπ, hpos⟩
  · intro r D ⟨w, hsupp, hnull, hpos⟩
    exact G132_deg14_disk_no_zero_kempe_farkas_real (toSourceDisk D)
      ⟨w, hsupp, fun π hπ => hnull (ofSourceNCP π) hπ, hpos⟩
