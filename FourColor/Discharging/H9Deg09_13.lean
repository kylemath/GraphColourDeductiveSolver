import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 9 30 2 [5, 5, 6, 6, 5, 5] 20 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true ∧
    enumTryVal 9 30 5 [5, 5, 7] 4 8 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true ∧
    enumTryVal 9 30 3 [5, 6, 5, 6, 5] 16 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 3 [5, 6, 5, 6, 7] 13 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 5 [5, 6, 5] 6 9 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true ∧
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 5, 6] 28 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true ∧
    enumTryVal 9 30 3 [5, 6, 6, 6, 5] 14 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 3 [5, 6, 6, 6, 5] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 2 [5, 6, 6, 6, 6, 6] 17 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true ∧
    enumTryVal 9 30 4 [5, 6, 6, 6] 9 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true ∧
    enumTryVal 9 30 6 [5, 6] 0 8 (enumDegDPAux 9 outR inBClq embReqs 30 6) = true ∧
    enumTryVal 9 30 8 [] 0 7 (enumDegDPAux 9 outR inBClq embReqs 30 8) = true := by
  decide +kernel

theorem ok_5566555 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 5, 5] 20 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  pruned_ok.1

theorem ok_5578 :
    enumTryVal 9 30 5 [5, 5, 7] 4 8 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true :=
  pruned_ok.2.1

theorem ok_565655 :
    enumTryVal 9 30 3 [5, 6, 5, 6, 5] 16 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  pruned_ok.2.2.1

theorem ok_565679 :
    enumTryVal 9 30 3 [5, 6, 5, 6, 7] 13 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  pruned_ok.2.2.2.1

theorem ok_5659 :
    enumTryVal 9 30 5 [5, 6, 5] 6 9 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true :=
  pruned_ok.2.2.2.2.1

theorem ok_566566565 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 5, 6] 28 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true :=
  pruned_ok.2.2.2.2.2.1

theorem ok_566655 :
    enumTryVal 9 30 3 [5, 6, 6, 6, 5] 14 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  pruned_ok.2.2.2.2.2.2.1

theorem ok_566658 :
    enumTryVal 9 30 3 [5, 6, 6, 6, 5] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  pruned_ok.2.2.2.2.2.2.2.1

theorem ok_5666668 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 6, 6] 17 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.1

theorem ok_56668 :
    enumTryVal 9 30 4 [5, 6, 6, 6] 9 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.1

theorem ok_568 :
    enumTryVal 9 30 6 [5, 6] 0 8 (enumDegDPAux 9 outR inBClq embReqs 30 6) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.2.1

theorem ok_7 :
    enumTryVal 9 30 8 [] 0 7 (enumDegDPAux 9 outR inBClq embReqs 30 8) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.2.2

private theorem p_55565755 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 7, 5] 26 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55565756 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 7, 5] 26 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55565757 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 7, 5] 26 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55565758 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 7, 5] 26 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55565759 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 7, 5] 26 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5556575 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 6, 5, 7, 5] 26 = true :=
  enumDegDPAux_of_vals p_55565755 p_55565756 p_55565757 p_55565758 p_55565759

theorem ok_5556575 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 7] 20 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5556575)

theorem ok_555669 :
    enumTryVal 9 30 3 [5, 5, 5, 6, 6] 16 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_555695 :
    enumTryVal 9 30 3 [5, 5, 5, 6, 9] 14 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_555696 :
    enumTryVal 9 30 3 [5, 5, 5, 6, 9] 14 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_555697 :
    enumTryVal 9 30 3 [5, 5, 5, 6, 9] 14 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_555698 :
    enumTryVal 9 30 3 [5, 5, 5, 6, 9] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_555699 :
    enumTryVal 9 30 3 [5, 5, 5, 6, 9] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem aux_55569 :
    enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 6, 9] 14 = true :=
  enumDegDPAux_of_vals p_555695 p_555696 p_555697 p_555698 p_555699

theorem ok_55569 :
    enumTryVal 9 30 4 [5, 5, 5, 6] 11 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true :=
  (enumTryVal_of_cont aux_55569)

theorem ok_5557559 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 5, 5] 20 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5565759 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 7, 5] 20 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5565769 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 7, 6] 19 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55665565 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 5, 6] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_556655665 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 5, 6, 6] 30 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556655666 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 5, 6, 6] 30 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556655667 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 5, 6, 6] 30 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556655668 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 5, 6, 6] 30 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556655669 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 5, 6, 6] 30 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55665566 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 6, 5, 5, 6, 6] 30 = true :=
  enumDegDPAux_of_vals p_556655665 p_556655666 p_556655667 p_556655668 p_556655669

private theorem p_55665567 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 5, 6] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55665568 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 5, 6] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55665569 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 5, 6] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5566556 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 6, 5, 5, 6] 25 = true :=
  enumDegDPAux_of_vals p_55665565 (enumTryVal_of_cont aux_55665566) p_55665567 p_55665568 p_55665569

theorem ok_5566556 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 5, 5] 20 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5566556)

theorem ok_55666567 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 5, 6] 23 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

theorem ok_556759 :
    enumTryVal 9 30 3 [5, 5, 6, 7, 5] 13 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_565666565 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 6, 5, 6] 28 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565666566 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 6, 5, 6] 28 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565666567 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 6, 5, 6] 28 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565666568 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 6, 5, 6] 28 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565666569 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 6, 5, 6] 28 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56566656 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 5, 6, 6, 6, 5, 6] 28 = true :=
  enumDegDPAux_of_vals p_565666565 p_565666566 p_565666567 p_565666568 p_565666569

theorem ok_56566656 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 6, 5] 24 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_56566656)

private theorem p_565666575 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 6, 5, 7] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565666576 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 6, 5, 7] 27 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565666577 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 6, 5, 7] 27 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565666578 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 6, 5, 7] 27 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565666579 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 6, 5, 7] 27 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56566657 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 5, 6, 6, 6, 5, 7] 27 = true :=
  enumDegDPAux_of_vals p_565666575 p_565666576 p_565666577 p_565666578 p_565666579

theorem ok_56566657 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 6, 5] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_56566657)

theorem ok_56568 :
    enumTryVal 9 30 4 [5, 6, 5, 6] 10 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

end H9D09
