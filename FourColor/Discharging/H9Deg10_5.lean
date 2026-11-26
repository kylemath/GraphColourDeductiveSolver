import H9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D10
open DampedB2Core H9CircularDP

private theorem p_556655 :
    enumTryVal 10 40 4 [5, 5, 6, 6, 5] 15 5 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_5566565 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 5, 6] 19 5 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566566 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 5, 6] 19 6 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566567 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 5, 6] 19 7 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566568 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 5, 6] 19 8 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566569 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 5, 6] 19 9 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem aux_556656 :
    enumDegDPAux 10 outR inB embReqs 40 4 [5, 5, 6, 6, 5, 6] 19 = true :=
  enumDegDPAux_of_vals p_5566565 p_5566566 p_5566567 p_5566568 p_5566569

private theorem p_556657 :
    enumTryVal 10 40 4 [5, 5, 6, 6, 5] 15 7 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_556658 :
    enumTryVal 10 40 4 [5, 5, 6, 6, 5] 15 8 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_556659 :
    enumTryVal 10 40 4 [5, 5, 6, 6, 5] 15 9 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem aux_55665 :
    enumDegDPAux 10 outR inB embReqs 40 5 [5, 5, 6, 6, 5] 15 = true :=
  enumDegDPAux_of_vals p_556655 (enumTryVal_of_cont aux_556656) p_556657 p_556658 p_556659

private theorem p_5566655 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 6, 5] 19 5 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566656 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 6, 5] 19 6 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566657 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 6, 5] 19 7 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566658 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 6, 5] 19 8 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566659 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 6, 5] 19 9 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem aux_556665 :
    enumDegDPAux 10 outR inB embReqs 40 4 [5, 5, 6, 6, 6, 5] 19 = true :=
  enumDegDPAux_of_vals p_5566655 p_5566656 p_5566657 p_5566658 p_5566659

private theorem p_556666 :
    enumTryVal 10 40 4 [5, 5, 6, 6, 6] 14 6 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_556667 :
    enumTryVal 10 40 4 [5, 5, 6, 6, 6] 14 7 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_556668 :
    enumTryVal 10 40 4 [5, 5, 6, 6, 6] 14 8 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_556669 :
    enumTryVal 10 40 4 [5, 5, 6, 6, 6] 14 9 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem aux_55666 :
    enumDegDPAux 10 outR inB embReqs 40 5 [5, 5, 6, 6, 6] 14 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_556665) p_556666 p_556667 p_556668 p_556669

private theorem p_55667 :
    enumTryVal 10 40 5 [5, 5, 6, 6] 10 7 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem p_55668 :
    enumTryVal 10 40 5 [5, 5, 6, 6] 10 8 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem p_55669 :
    enumTryVal 10 40 5 [5, 5, 6, 6] 10 9 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem aux_5566 :
    enumDegDPAux 10 outR inB embReqs 40 6 [5, 5, 6, 6] 10 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55665) (enumTryVal_of_cont aux_55666) p_55667 p_55668 p_55669

theorem ok_556_6 :
    enumTryVal 10 40 6 [5, 5, 6] 5 6 (enumDegDPAux 10 outR inB embReqs 40 6) = true :=
  (enumTryVal_of_cont aux_5566)

private theorem p_55675 :
    enumTryVal 10 40 5 [5, 5, 6, 7] 8 5 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem p_55676 :
    enumTryVal 10 40 5 [5, 5, 6, 7] 8 6 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem p_55677 :
    enumTryVal 10 40 5 [5, 5, 6, 7] 8 7 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem p_55678 :
    enumTryVal 10 40 5 [5, 5, 6, 7] 8 8 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem p_55679 :
    enumTryVal 10 40 5 [5, 5, 6, 7] 8 9 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem aux_5567 :
    enumDegDPAux 10 outR inB embReqs 40 6 [5, 5, 6, 7] 8 = true :=
  enumDegDPAux_of_vals p_55675 p_55676 p_55677 p_55678 p_55679

private theorem p_5568 :
    enumTryVal 10 40 6 [5, 5, 6] 5 8 (enumDegDPAux 10 outR inB embReqs 40 6) = true := by
  decide +kernel

private theorem p_5569 :
    enumTryVal 10 40 6 [5, 5, 6] 5 9 (enumDegDPAux 10 outR inB embReqs 40 6) = true := by
  decide +kernel

theorem ok_556_789 :
    enumTryVal 10 40 6 [5, 5, 6] 5 7 (enumDegDPAux 10 outR inB embReqs 40 6) = true ∧
    enumTryVal 10 40 6 [5, 5, 6] 5 8 (enumDegDPAux 10 outR inB embReqs 40 6) = true ∧
    enumTryVal 10 40 6 [5, 5, 6] 5 9 (enumDegDPAux 10 outR inB embReqs 40 6) = true :=
  ⟨(enumTryVal_of_cont aux_5567), ⟨p_5568, p_5569⟩⟩

private theorem p_55755 :
    enumTryVal 10 40 5 [5, 5, 7, 5] 10 5 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem p_557565 :
    enumTryVal 10 40 4 [5, 5, 7, 5, 6] 13 5 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_557566 :
    enumTryVal 10 40 4 [5, 5, 7, 5, 6] 13 6 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_557567 :
    enumTryVal 10 40 4 [5, 5, 7, 5, 6] 13 7 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_557568 :
    enumTryVal 10 40 4 [5, 5, 7, 5, 6] 13 8 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_557569 :
    enumTryVal 10 40 4 [5, 5, 7, 5, 6] 13 9 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem aux_55756 :
    enumDegDPAux 10 outR inB embReqs 40 5 [5, 5, 7, 5, 6] 13 = true :=
  enumDegDPAux_of_vals p_557565 p_557566 p_557567 p_557568 p_557569

private theorem p_55757 :
    enumTryVal 10 40 5 [5, 5, 7, 5] 10 7 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem p_55758 :
    enumTryVal 10 40 5 [5, 5, 7, 5] 10 8 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem p_55759 :
    enumTryVal 10 40 5 [5, 5, 7, 5] 10 9 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem aux_5575 :
    enumDegDPAux 10 outR inB embReqs 40 6 [5, 5, 7, 5] 10 = true :=
  enumDegDPAux_of_vals p_55755 (enumTryVal_of_cont aux_55756) p_55757 p_55758 p_55759

private theorem p_5576 :
    enumTryVal 10 40 6 [5, 5, 7] 4 6 (enumDegDPAux 10 outR inB embReqs 40 6) = true := by
  decide +kernel

private theorem p_5577 :
    enumTryVal 10 40 6 [5, 5, 7] 4 7 (enumDegDPAux 10 outR inB embReqs 40 6) = true := by
  decide +kernel

private theorem p_5578 :
    enumTryVal 10 40 6 [5, 5, 7] 4 8 (enumDegDPAux 10 outR inB embReqs 40 6) = true := by
  decide +kernel

private theorem p_5579 :
    enumTryVal 10 40 6 [5, 5, 7] 4 9 (enumDegDPAux 10 outR inB embReqs 40 6) = true := by
  decide +kernel

private theorem aux_557 :
    enumDegDPAux 10 outR inB embReqs 40 7 [5, 5, 7] 4 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5575) p_5576 p_5577 p_5578 p_5579

private theorem p_558 :
    enumTryVal 10 40 7 [5, 5] 0 8 (enumDegDPAux 10 outR inB embReqs 40 7) = true := by
  decide +kernel

private theorem p_559 :
    enumTryVal 10 40 7 [5, 5] 0 9 (enumDegDPAux 10 outR inB embReqs 40 7) = true := by
  decide +kernel

theorem ok_55_789 :
    enumTryVal 10 40 7 [5, 5] 0 7 (enumDegDPAux 10 outR inB embReqs 40 7) = true ∧
    enumTryVal 10 40 7 [5, 5] 0 8 (enumDegDPAux 10 outR inB embReqs 40 7) = true ∧
    enumTryVal 10 40 7 [5, 5] 0 9 (enumDegDPAux 10 outR inB embReqs 40 7) = true :=
  ⟨(enumTryVal_of_cont aux_557), ⟨p_558, p_559⟩⟩

private theorem p_5655 :
    enumTryVal 10 40 6 [5, 6, 5] 6 5 (enumDegDPAux 10 outR inB embReqs 40 6) = true := by
  decide +kernel

private theorem p_565655 :
    enumTryVal 10 40 4 [5, 6, 5, 6, 5] 16 5 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_5656565 :
    enumTryVal 10 40 3 [5, 6, 5, 6, 5, 6] 20 5 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5656566 :
    enumTryVal 10 40 3 [5, 6, 5, 6, 5, 6] 20 6 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5656567 :
    enumTryVal 10 40 3 [5, 6, 5, 6, 5, 6] 20 7 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5656568 :
    enumTryVal 10 40 3 [5, 6, 5, 6, 5, 6] 20 8 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5656569 :
    enumTryVal 10 40 3 [5, 6, 5, 6, 5, 6] 20 9 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem aux_565656 :
    enumDegDPAux 10 outR inB embReqs 40 4 [5, 6, 5, 6, 5, 6] 20 = true :=
  enumDegDPAux_of_vals p_5656565 p_5656566 p_5656567 p_5656568 p_5656569

private theorem p_565657 :
    enumTryVal 10 40 4 [5, 6, 5, 6, 5] 16 7 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_565658 :
    enumTryVal 10 40 4 [5, 6, 5, 6, 5] 16 8 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_565659 :
    enumTryVal 10 40 4 [5, 6, 5, 6, 5] 16 9 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem aux_56565 :
    enumDegDPAux 10 outR inB embReqs 40 5 [5, 6, 5, 6, 5] 16 = true :=
  enumDegDPAux_of_vals p_565655 (enumTryVal_of_cont aux_565656) p_565657 p_565658 p_565659

private theorem p_565665 :
    enumTryVal 10 40 4 [5, 6, 5, 6, 6] 15 5 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_565666 :
    enumTryVal 10 40 4 [5, 6, 5, 6, 6] 15 6 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_565667 :
    enumTryVal 10 40 4 [5, 6, 5, 6, 6] 15 7 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_565668 :
    enumTryVal 10 40 4 [5, 6, 5, 6, 6] 15 8 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_565669 :
    enumTryVal 10 40 4 [5, 6, 5, 6, 6] 15 9 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem aux_56566 :
    enumDegDPAux 10 outR inB embReqs 40 5 [5, 6, 5, 6, 6] 15 = true :=
  enumDegDPAux_of_vals p_565665 p_565666 p_565667 p_565668 p_565669

private theorem p_56567 :
    enumTryVal 10 40 5 [5, 6, 5, 6] 10 7 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem p_56568 :
    enumTryVal 10 40 5 [5, 6, 5, 6] 10 8 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem p_56569 :
    enumTryVal 10 40 5 [5, 6, 5, 6] 10 9 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem aux_5656 :
    enumDegDPAux 10 outR inB embReqs 40 6 [5, 6, 5, 6] 10 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_56565) (enumTryVal_of_cont aux_56566) p_56567 p_56568 p_56569

private theorem p_5657 :
    enumTryVal 10 40 6 [5, 6, 5] 6 7 (enumDegDPAux 10 outR inB embReqs 40 6) = true := by
  decide +kernel

private theorem p_5658 :
    enumTryVal 10 40 6 [5, 6, 5] 6 8 (enumDegDPAux 10 outR inB embReqs 40 6) = true := by
  decide +kernel

private theorem p_5659 :
    enumTryVal 10 40 6 [5, 6, 5] 6 9 (enumDegDPAux 10 outR inB embReqs 40 6) = true := by
  decide +kernel

private theorem aux_565 :
    enumDegDPAux 10 outR inB embReqs 40 7 [5, 6, 5] 6 = true :=
  enumDegDPAux_of_vals p_5655 (enumTryVal_of_cont aux_5656) p_5657 p_5658 p_5659

private theorem p_5665 :
    enumTryVal 10 40 6 [5, 6, 6] 5 5 (enumDegDPAux 10 outR inB embReqs 40 6) = true := by
  decide +kernel

private theorem p_5666 :
    enumTryVal 10 40 6 [5, 6, 6] 5 6 (enumDegDPAux 10 outR inB embReqs 40 6) = true := by
  decide +kernel

private theorem p_5667 :
    enumTryVal 10 40 6 [5, 6, 6] 5 7 (enumDegDPAux 10 outR inB embReqs 40 6) = true := by
  decide +kernel

private theorem p_5668 :
    enumTryVal 10 40 6 [5, 6, 6] 5 8 (enumDegDPAux 10 outR inB embReqs 40 6) = true := by
  decide +kernel

private theorem p_5669 :
    enumTryVal 10 40 6 [5, 6, 6] 5 9 (enumDegDPAux 10 outR inB embReqs 40 6) = true := by
  decide +kernel

private theorem aux_566 :
    enumDegDPAux 10 outR inB embReqs 40 7 [5, 6, 6] 5 = true :=
  enumDegDPAux_of_vals p_5665 p_5666 p_5667 p_5668 p_5669

private theorem p_567 :
    enumTryVal 10 40 7 [5, 6] 0 7 (enumDegDPAux 10 outR inB embReqs 40 7) = true := by
  decide +kernel

private theorem p_568 :
    enumTryVal 10 40 7 [5, 6] 0 8 (enumDegDPAux 10 outR inB embReqs 40 7) = true := by
  decide +kernel

private theorem p_569 :
    enumTryVal 10 40 7 [5, 6] 0 9 (enumDegDPAux 10 outR inB embReqs 40 7) = true := by
  decide +kernel

private theorem aux_56 :
    enumDegDPAux 10 outR inB embReqs 40 8 [5, 6] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_565) (enumTryVal_of_cont aux_566) p_567 p_568 p_569

private theorem p_57 :
    enumTryVal 10 40 8 [5] 0 7 (enumDegDPAux 10 outR inB embReqs 40 8) = true := by
  decide +kernel

private theorem p_58 :
    enumTryVal 10 40 8 [5] 0 8 (enumDegDPAux 10 outR inB embReqs 40 8) = true := by
  decide +kernel

private theorem p_59 :
    enumTryVal 10 40 8 [5] 0 9 (enumDegDPAux 10 outR inB embReqs 40 8) = true := by
  decide +kernel

theorem ok_5_6789 :
    enumTryVal 10 40 8 [5] 0 6 (enumDegDPAux 10 outR inB embReqs 40 8) = true ∧
    enumTryVal 10 40 8 [5] 0 7 (enumDegDPAux 10 outR inB embReqs 40 8) = true ∧
    enumTryVal 10 40 8 [5] 0 8 (enumDegDPAux 10 outR inB embReqs 40 8) = true ∧
    enumTryVal 10 40 8 [5] 0 9 (enumDegDPAux 10 outR inB embReqs 40 8) = true :=
  ⟨(enumTryVal_of_cont aux_56), ⟨p_57, ⟨p_58, p_59⟩⟩⟩

private theorem p_6 :
    enumTryVal 10 40 9 [] 0 6 (enumDegDPAux 10 outR inB embReqs 40 9) = true := by
  decide +kernel

private theorem p_7 :
    enumTryVal 10 40 9 [] 0 7 (enumDegDPAux 10 outR inB embReqs 40 9) = true := by
  decide +kernel

private theorem p_8 :
    enumTryVal 10 40 9 [] 0 8 (enumDegDPAux 10 outR inB embReqs 40 9) = true := by
  decide +kernel

private theorem p_9 :
    enumTryVal 10 40 9 [] 0 9 (enumDegDPAux 10 outR inB embReqs 40 9) = true := by
  decide +kernel

theorem ok_top_6789 :
    enumTryVal 10 40 9 [] 0 6 (enumDegDPAux 10 outR inB embReqs 40 9) = true ∧
    enumTryVal 10 40 9 [] 0 7 (enumDegDPAux 10 outR inB embReqs 40 9) = true ∧
    enumTryVal 10 40 9 [] 0 8 (enumDegDPAux 10 outR inB embReqs 40 9) = true ∧
    enumTryVal 10 40 9 [] 0 9 (enumDegDPAux 10 outR inB embReqs 40 9) = true :=
  ⟨p_6, ⟨p_7, ⟨p_8, p_9⟩⟩⟩

end H9D10
