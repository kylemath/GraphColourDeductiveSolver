namespace HusekSamalPlanarGF2AndRibbonKempe

def ribbonBoundaryCrossCount (b0 b1 b2 : Bool) : Nat :=
  (if b2 != b0 then 1 else 0) + (if b0 != b1 then 1 else 0) + (if b1 != b2 then 1 else 0)

def ribbonSwapColor (ca cb s : Fin 4) (inK : Bool) : Fin 4 :=
  if inK then (if s == ca then cb else if s == cb then ca else s) else s

def Statement : Prop :=
  (∀ (ca cb cx cy : Nat),
    ((ca ^^^ cb ^^^ cx) ^^^ (cb ^^^ ca ^^^ cy)) ^^^ (ca ^^^ cb) = (cb ^^^ cx) ^^^ (ca ^^^ cy)) ∧
  (∀ (a0 a1 : Fin 4), (a0.val ^^^ a1.val) < 4) ∧
  (∀ (s0 s1 s2 : Fin 4), s0 ≠ s1 ∧ s1 ≠ s2 ∧ s2 ≠ s0 →
    (s2.val ^^^ s0.val) ≠ 0 ∧ (s0.val ^^^ s1.val) ≠ 0 ∧ (s1.val ^^^ s2.val) ≠ 0 ∧
    (((s2.val ^^^ s0.val) ^^^ (s0.val ^^^ s1.val) ^^^ (s1.val ^^^ s2.val)) = 0)) ∧
  (∀ (b0 b1 b2 : Bool), ribbonBoundaryCrossCount b0 b1 b2 = 0 ∨ ribbonBoundaryCrossCount b0 b1 b2 = 2) ∧
  (∀ (ca cb sL sR : Fin 4), ca ≠ cb ∧ (sL = ca ∨ sL = cb) ∧ sR ≠ ca ∧ sR ≠ cb →
    ((ribbonSwapColor ca cb sL true).val ^^^ (ribbonSwapColor ca cb sR false).val) =
      ((sL.val ^^^ sR.val) ^^^ (ca.val ^^^ cb.val)))

end HusekSamalPlanarGF2AndRibbonKempe
