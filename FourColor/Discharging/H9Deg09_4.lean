import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 9 30 2 [5, 5, 6, 6, 5, 5] 20 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true ∧
    enumTryVal 9 30 5 [5, 5, 7] 4 9 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true ∧
    enumTryVal 9 30 3 [5, 6, 5, 6, 5] 16 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 3 [5, 6, 5, 7, 5] 15 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 4 [5, 6, 6, 5] 10 5 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true ∧
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 6, 5] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true ∧
    enumTryVal 9 30 2 [5, 6, 6, 6, 5, 6] 18 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true ∧
    enumTryVal 9 30 3 [5, 6, 6, 6, 5] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 2 [5, 6, 6, 6, 6, 6] 17 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true ∧
    enumTryVal 9 30 4 [5, 6, 6, 6] 9 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true ∧
    enumTryVal 9 30 6 [5, 6] 0 9 (enumDegDPAux 9 outR inBClq embReqs 30 6) = true ∧
    enumTryVal 9 30 8 [] 0 8 (enumDegDPAux 9 outR inBClq embReqs 30 8) = true := by
  decide +kernel

theorem ok_5566559 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 5, 5] 20 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  pruned_ok.1

theorem ok_5579 :
    enumTryVal 9 30 5 [5, 5, 7] 4 9 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true :=
  pruned_ok.2.1

theorem ok_565659 :
    enumTryVal 9 30 3 [5, 6, 5, 6, 5] 16 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  pruned_ok.2.2.1

theorem ok_565755 :
    enumTryVal 9 30 3 [5, 6, 5, 7, 5] 15 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  pruned_ok.2.2.2.1

theorem ok_56655 :
    enumTryVal 9 30 4 [5, 6, 6, 5] 10 5 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true :=
  pruned_ok.2.2.2.2.1

theorem ok_56656658 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 6, 5] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  pruned_ok.2.2.2.2.2.1

theorem ok_5666565 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 5, 6] 18 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  pruned_ok.2.2.2.2.2.2.1

theorem ok_566659 :
    enumTryVal 9 30 3 [5, 6, 6, 6, 5] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  pruned_ok.2.2.2.2.2.2.2.1

theorem ok_5666669 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 6, 6] 17 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.1

theorem ok_56669 :
    enumTryVal 9 30 4 [5, 6, 6, 6] 9 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.1

theorem ok_569 :
    enumTryVal 9 30 6 [5, 6] 0 9 (enumDegDPAux 9 outR inBClq embReqs 30 6) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.2.1

theorem ok_8 :
    enumTryVal 9 30 8 [] 0 8 (enumDegDPAux 9 outR inBClq embReqs 30 8) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.2.2

theorem ok_5555557 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 5, 5] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5555558 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 5, 5] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_555666666 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 6, 6, 6, 6] 28 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_55566675 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 6, 6, 7] 22 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55566676 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 6, 6, 7] 22 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55566677 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 6, 6, 7] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55566678 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 6, 6, 7] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55566679 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 6, 6, 7] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5556667 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 6, 6, 6, 7] 22 = true :=
  enumDegDPAux_of_vals p_55566675 p_55566676 p_55566677 p_55566678 p_55566679

theorem ok_5556667 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 6, 6] 20 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5556667)

theorem ok_555758 :
    enumTryVal 9 30 3 [5, 5, 5, 7, 5] 16 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_55655755 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 5, 7, 5] 26 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55655756 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 5, 7, 5] 26 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55655757 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 5, 7, 5] 26 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55655758 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 5, 7, 5] 26 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55655759 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 5, 7, 5] 26 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5565575 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 5, 5, 7, 5] 26 = true :=
  enumDegDPAux_of_vals p_55655755 p_55655756 p_55655757 p_55655758 p_55655759

private theorem p_55655765 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 5, 7, 6] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55655766 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 5, 7, 6] 25 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55655767 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 5, 7, 6] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55655768 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 5, 7, 6] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55655769 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 5, 7, 6] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5565576 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 5, 5, 7, 6] 25 = true :=
  enumDegDPAux_of_vals p_55655765 p_55655766 p_55655767 p_55655768 p_55655769

private theorem p_5565577 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 5, 7] 20 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5565578 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 5, 7] 20 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5565579 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 5, 7] 20 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_556557 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 5, 5, 7] 20 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5565575) (enumTryVal_of_cont aux_5565576) p_5565577 p_5565578 p_5565579

theorem ok_556557 :
    enumTryVal 9 30 3 [5, 5, 6, 5, 5] 16 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_556557)

private theorem p_55656565 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 5, 6] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656566 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 5, 6] 25 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656567 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 5, 6] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656568 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 5, 6] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656569 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 5, 6] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5565656 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 5, 6, 5, 6] 25 = true :=
  enumDegDPAux_of_vals p_55656565 p_55656566 p_55656567 p_55656568 p_55656569

theorem ok_5565656 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 6, 5] 21 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5565656)

theorem ok_5565767 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 7, 6] 19 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5566655 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 6, 5] 19 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_55666569 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 5, 6] 23 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

theorem ok_557568 :
    enumTryVal 9 30 3 [5, 5, 7, 5, 6] 13 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_56666655 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 6, 6, 5] 22 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_566666565 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 6, 5, 6] 26 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566666566 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 6, 5, 6] 26 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566666567 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 6, 5, 6] 26 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566666568 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 6, 5, 6] 26 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566666569 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 6, 5, 6] 26 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56666656 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 6, 6, 6, 6, 5, 6] 26 = true :=
  enumDegDPAux_of_vals p_566666565 p_566666566 p_566666567 p_566666568 p_566666569

private theorem p_56666657 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 6, 6, 5] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56666658 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 6, 6, 5] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56666659 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 6, 6, 5] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5666665 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 6, 6, 6, 6, 5] 22 = true :=
  enumDegDPAux_of_vals p_56666655 (enumTryVal_of_cont aux_56666656) p_56666657 p_56666658 p_56666659

theorem ok_5666665 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 6, 6] 17 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5666665)

end H9D09
