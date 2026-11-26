import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 9 30 3 [5, 5, 6, 5, 5] 16 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 4 [5, 5, 7, 6] 9 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true ∧
    enumTryVal 9 30 5 [5, 6, 5] 6 5 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true ∧
    enumTryVal 9 30 3 [5, 6, 5, 6, 7] 13 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 4 [5, 6, 5, 7] 9 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true ∧
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 6, 5] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true ∧
    enumTryVal 9 30 4 [5, 6, 6, 5] 10 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true ∧
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 6, 6, 6] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true ∧
    enumTryVal 9 30 2 [5, 6, 6, 6, 6, 5] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true ∧
    enumTryVal 9 30 3 [5, 6, 6, 6, 6] 13 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 5 [5, 6, 6] 5 9 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true ∧
    enumTryVal 9 30 7 [5] 0 9 (enumDegDPAux 9 outR inBClq embReqs 30 7) = true := by
  decide +kernel

theorem ok_556555 :
    enumTryVal 9 30 3 [5, 5, 6, 5, 5] 16 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  pruned_ok.1

theorem ok_55769 :
    enumTryVal 9 30 4 [5, 5, 7, 6] 9 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true :=
  pruned_ok.2.1

theorem ok_5655 :
    enumTryVal 9 30 5 [5, 6, 5] 6 5 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true :=
  pruned_ok.2.2.1

theorem ok_565678 :
    enumTryVal 9 30 3 [5, 6, 5, 6, 7] 13 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  pruned_ok.2.2.2.1

theorem ok_56579 :
    enumTryVal 9 30 4 [5, 6, 5, 7] 9 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true :=
  pruned_ok.2.2.2.2.1

theorem ok_56656655 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 6, 5] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  pruned_ok.2.2.2.2.2.1

theorem ok_56659 :
    enumTryVal 9 30 4 [5, 6, 6, 5] 10 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true :=
  pruned_ok.2.2.2.2.2.2.1

theorem ok_566656665 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 6, 6, 6] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true :=
  pruned_ok.2.2.2.2.2.2.2.1

theorem ok_5666659 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 6, 5] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.1

theorem ok_566669 :
    enumTryVal 9 30 3 [5, 6, 6, 6, 6] 13 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.1

theorem ok_5669 :
    enumTryVal 9 30 5 [5, 6, 6] 5 9 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.2.1

theorem ok_59 :
    enumTryVal 9 30 7 [5] 0 9 (enumDegDPAux 9 outR inBClq embReqs 30 7) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.2.2

private theorem p_55556765 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 6, 7, 6] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55556766 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 6, 7, 6] 24 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55556767 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 6, 7, 6] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55556768 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 6, 7, 6] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55556769 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 6, 7, 6] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5555676 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 5, 6, 7, 6] 24 = true :=
  enumDegDPAux_of_vals p_55556765 p_55556766 p_55556767 p_55556768 p_55556769

theorem ok_5555676 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 6, 7] 20 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5555676)

theorem ok_5557555 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 5, 5] 20 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55575565 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 5, 6] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55575566 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 5, 6] 25 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55575567 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 5, 6] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55575568 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 5, 6] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55575569 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 5, 6] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5557556 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 7, 5, 5, 6] 25 = true :=
  enumDegDPAux_of_vals p_55575565 p_55575566 p_55575567 p_55575568 p_55575569

theorem ok_5557556 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 5, 5] 20 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5557556)

theorem ok_5565655 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 6, 5] 21 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5565768 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 7, 6] 19 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_556587 :
    enumTryVal 9 30 3 [5, 5, 6, 5, 8] 14 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_55665667 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 6, 6] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_556665755 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 5, 7, 5] 28 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556665756 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 5, 7, 5] 28 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556665757 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 5, 7, 5] 28 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556665758 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 5, 7, 5] 28 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556665759 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 5, 7, 5] 28 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55666575 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 6, 6, 5, 7, 5] 28 = true :=
  enumDegDPAux_of_vals p_556665755 p_556665756 p_556665757 p_556665758 p_556665759

private theorem p_556665765 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 5, 7, 6] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556665766 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 5, 7, 6] 27 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556665767 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 5, 7, 6] 27 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556665768 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 5, 7, 6] 27 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556665769 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 5, 7, 6] 27 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55666576 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 6, 6, 5, 7, 6] 27 = true :=
  enumDegDPAux_of_vals p_556665765 p_556665766 p_556665767 p_556665768 p_556665769

private theorem p_55666577 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 5, 7] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55666578 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 5, 7] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55666579 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 5, 7] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5566657 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 6, 6, 5, 7] 22 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55666575) (enumTryVal_of_cont aux_55666576) p_55666577 p_55666578 p_55666579

theorem ok_5566657 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 6, 5] 19 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5566657)

private theorem p_556666665 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 6, 6] 26 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666666 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 6, 6] 26 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666667 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 6, 6] 26 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666668 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 6, 6] 26 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666669 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 6, 6] 26 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55666666 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 6, 6, 6, 6, 6] 26 = true :=
  enumDegDPAux_of_vals p_556666665 p_556666666 p_556666667 p_556666668 p_556666669

theorem ok_55666666 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 6, 6] 22 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_55666666)

private theorem p_557566655 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 6, 6, 6, 5] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557566656 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 6, 6, 6, 5] 27 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557566657 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 6, 6, 6, 5] 27 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557566658 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 6, 6, 6, 5] 27 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557566659 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 6, 6, 6, 5] 27 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55756665 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 7, 5, 6, 6, 6, 5] 27 = true :=
  enumDegDPAux_of_vals p_557566655 p_557566656 p_557566657 p_557566658 p_557566659

private theorem p_557566665 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 6, 6, 6, 6] 26 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557566666 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 6, 6, 6, 6] 26 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557566667 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 6, 6, 6, 6] 26 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557566668 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 6, 6, 6, 6] 26 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557566669 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 6, 6, 6, 6] 26 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55756666 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 7, 5, 6, 6, 6, 6] 26 = true :=
  enumDegDPAux_of_vals p_557566665 p_557566666 p_557566667 p_557566668 p_557566669

private theorem p_55756667 :
    enumTryVal 9 30 1 [5, 5, 7, 5, 6, 6, 6] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55756668 :
    enumTryVal 9 30 1 [5, 5, 7, 5, 6, 6, 6] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55756669 :
    enumTryVal 9 30 1 [5, 5, 7, 5, 6, 6, 6] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5575666 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 7, 5, 6, 6, 6] 22 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55756665) (enumTryVal_of_cont aux_55756666) p_55756667 p_55756668 p_55756669

theorem ok_5575666 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 6, 6] 18 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5575666)

theorem ok_55759 :
    enumTryVal 9 30 4 [5, 5, 7, 5] 10 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

theorem ok_6 :
    enumTryVal 9 30 8 [] 0 6 (enumDegDPAux 9 outR inBClq embReqs 30 8) = true := by
  decide +kernel

end H9D09
