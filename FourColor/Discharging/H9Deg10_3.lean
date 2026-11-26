import H9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D10
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 10 40 5 [5, 5, 6, 6] 10 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true ∧
    enumTryVal 10 40 6 [5, 6, 5] 6 5 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 5 [5, 6, 5, 6] 10 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true ∧
    enumTryVal 10 40 6 [5, 6, 6] 5 8 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 8 [5] 0 7 (enumDegDPAux 10 outR inBClq embReqs 40 8) = true ∧
    enumTryVal 10 40 9 [] 0 9 (enumDegDPAux 10 outR inBClq embReqs 40 9) = true := by
  decide +kernel

theorem ok_55668 :
    enumTryVal 10 40 5 [5, 5, 6, 6] 10 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true :=
  pruned_ok.1

theorem ok_5655 :
    enumTryVal 10 40 6 [5, 6, 5] 6 5 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true :=
  pruned_ok.2.1

theorem ok_56568 :
    enumTryVal 10 40 5 [5, 6, 5, 6] 10 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true :=
  pruned_ok.2.2.1

theorem ok_5668 :
    enumTryVal 10 40 6 [5, 6, 6] 5 8 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true :=
  pruned_ok.2.2.2.1

theorem ok_57 :
    enumTryVal 10 40 8 [5] 0 7 (enumDegDPAux 10 outR inBClq embReqs 40 8) = true :=
  pruned_ok.2.2.2.2.1

theorem ok_9 :
    enumTryVal 10 40 9 [] 0 9 (enumDegDPAux 10 outR inBClq embReqs 40 9) = true :=
  pruned_ok.2.2.2.2.2

private theorem p_55565565 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 5, 6] 27 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_555655665 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 5, 6, 6] 32 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555655666 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 5, 6, 6] 32 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555655667 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 5, 6, 6] 32 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555655668 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 5, 6, 6] 32 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555655669 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 5, 6, 6] 32 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_55565566 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 5, 5, 6, 5, 5, 6, 6] 32 = true :=
  enumDegDPAux_of_vals p_555655665 p_555655666 p_555655667 p_555655668 p_555655669

private theorem p_55565567 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 5, 6] 27 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565568 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 5, 6] 27 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565569 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 5, 6] 27 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5556556 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 6, 5, 5, 6] 27 = true :=
  enumDegDPAux_of_vals p_55565565 (enumTryVal_of_cont aux_55565566) p_55565567 p_55565568 p_55565569

theorem ok_5556556 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 5] 22 6 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true :=
  (enumTryVal_of_cont aux_5556556)

private theorem p_55566555 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 5, 5] 26 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_555665565 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 6, 5, 5, 6] 31 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555665566 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 6, 5, 5, 6] 31 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555665567 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 6, 5, 5, 6] 31 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555665568 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 6, 5, 5, 6] 31 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555665569 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 6, 5, 5, 6] 31 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_55566556 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 5, 5, 6, 6, 5, 5, 6] 31 = true :=
  enumDegDPAux_of_vals p_555665565 p_555665566 p_555665567 p_555665568 p_555665569

private theorem p_55566557 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 5, 5] 26 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55566558 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 5, 5] 26 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55566559 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 5, 5] 26 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5556655 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 6, 6, 5, 5] 26 = true :=
  enumDegDPAux_of_vals p_55566555 (enumTryVal_of_cont aux_55566556) p_55566557 p_55566558 p_55566559

theorem ok_5556655 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 6, 5] 21 5 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true :=
  (enumTryVal_of_cont aux_5556655)

theorem ok_5556658 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 6, 5] 21 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

theorem ok_555668 :
    enumTryVal 10 40 4 [5, 5, 5, 6, 6] 16 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

theorem ok_55576 :
    enumTryVal 10 40 5 [5, 5, 5, 7] 10 6 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

theorem ok_556558 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 5] 16 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

theorem ok_556567 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 6] 15 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_55665655 :
    enumTryVal 10 40 2 [5, 5, 6, 6, 5, 6, 5] 25 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55665656 :
    enumTryVal 10 40 2 [5, 5, 6, 6, 5, 6, 5] 25 6 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55665657 :
    enumTryVal 10 40 2 [5, 5, 6, 6, 5, 6, 5] 25 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55665658 :
    enumTryVal 10 40 2 [5, 5, 6, 6, 5, 6, 5] 25 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55665659 :
    enumTryVal 10 40 2 [5, 5, 6, 6, 5, 6, 5] 25 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5566565 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 6, 6, 5, 6, 5] 25 = true :=
  enumDegDPAux_of_vals p_55665655 p_55665656 p_55665657 p_55665658 p_55665659

private theorem p_556656655 :
    enumTryVal 10 40 1 [5, 5, 6, 6, 5, 6, 6, 5] 29 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556656656 :
    enumTryVal 10 40 1 [5, 5, 6, 6, 5, 6, 6, 5] 29 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556656657 :
    enumTryVal 10 40 1 [5, 5, 6, 6, 5, 6, 6, 5] 29 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556656658 :
    enumTryVal 10 40 1 [5, 5, 6, 6, 5, 6, 6, 5] 29 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556656659 :
    enumTryVal 10 40 1 [5, 5, 6, 6, 5, 6, 6, 5] 29 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_55665665 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 5, 6, 6, 5, 6, 6, 5] 29 = true :=
  enumDegDPAux_of_vals p_556656655 p_556656656 p_556656657 p_556656658 p_556656659

private theorem p_55665666 :
    enumTryVal 10 40 2 [5, 5, 6, 6, 5, 6, 6] 24 6 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55665667 :
    enumTryVal 10 40 2 [5, 5, 6, 6, 5, 6, 6] 24 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55665668 :
    enumTryVal 10 40 2 [5, 5, 6, 6, 5, 6, 6] 24 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55665669 :
    enumTryVal 10 40 2 [5, 5, 6, 6, 5, 6, 6] 24 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5566566 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 6, 6, 5, 6, 6] 24 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55665665) p_55665666 p_55665667 p_55665668 p_55665669

private theorem p_5566567 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 5, 6] 19 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566568 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 5, 6] 19 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566569 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 5, 6] 19 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_556656 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 6, 6, 5, 6] 19 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5566565) (enumTryVal_of_cont aux_5566566) p_5566567 p_5566568 p_5566569

theorem ok_556656 :
    enumTryVal 10 40 4 [5, 5, 6, 6, 5] 15 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  (enumTryVal_of_cont aux_556656)

theorem ok_556658 :
    enumTryVal 10 40 4 [5, 5, 6, 6, 5] 15 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

theorem ok_565667 :
    enumTryVal 10 40 4 [5, 6, 5, 6, 6] 15 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_56665 :
    enumTryVal 10 40 5 [5, 6, 6, 6] 9 5 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

private theorem p_56666 :
    enumTryVal 10 40 5 [5, 6, 6, 6] 9 6 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

private theorem p_56667 :
    enumTryVal 10 40 5 [5, 6, 6, 6] 9 7 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

private theorem p_56668 :
    enumTryVal 10 40 5 [5, 6, 6, 6] 9 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

private theorem p_56669 :
    enumTryVal 10 40 5 [5, 6, 6, 6] 9 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

private theorem aux_5666 :
    enumDegDPAux 10 outR inBClq embReqs 40 6 [5, 6, 6, 6] 9 = true :=
  enumDegDPAux_of_vals p_56665 p_56666 p_56667 p_56668 p_56669

theorem ok_5666 :
    enumTryVal 10 40 6 [5, 6, 6] 5 6 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true :=
  (enumTryVal_of_cont aux_5666)

end H9D10
