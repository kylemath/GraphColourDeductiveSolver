import H9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D10
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 10 40 5 [5, 5, 6, 6] 10 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true ∧
    enumTryVal 10 40 4 [5, 6, 5, 6, 5] 16 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 5 [5, 6, 5, 6] 10 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true ∧
    enumTryVal 10 40 6 [5, 6, 6] 5 9 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 8 [5] 0 8 (enumDegDPAux 10 outR inBClq embReqs 40 8) = true := by
  decide +kernel

theorem ok_55669 :
    enumTryVal 10 40 5 [5, 5, 6, 6] 10 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true :=
  pruned_ok.1

theorem ok_565655 :
    enumTryVal 10 40 4 [5, 6, 5, 6, 5] 16 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  pruned_ok.2.1

theorem ok_56569 :
    enumTryVal 10 40 5 [5, 6, 5, 6] 10 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true :=
  pruned_ok.2.2.1

theorem ok_5669 :
    enumTryVal 10 40 6 [5, 6, 6] 5 9 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true :=
  pruned_ok.2.2.2.1

theorem ok_58 :
    enumTryVal 10 40 8 [5] 0 8 (enumDegDPAux 10 outR inBClq embReqs 40 8) = true :=
  pruned_ok.2.2.2.2

theorem ok_5555567 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 5, 6] 23 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_55556575 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 7] 26 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556576 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 7] 26 6 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556577 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 7] 26 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556578 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 7] 26 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556579 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 7] 26 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5555657 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 5, 6, 5, 7] 26 = true :=
  enumDegDPAux_of_vals p_55556575 p_55556576 p_55556577 p_55556578 p_55556579

theorem ok_5555657 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 5] 23 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true :=
  (enumTryVal_of_cont aux_5555657)

theorem ok_5555659 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 5] 23 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

theorem ok_55558 :
    enumTryVal 10 40 5 [5, 5, 5, 5] 12 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

theorem ok_5556558 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 5] 22 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_55565655 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 6, 5] 27 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_555656565 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 6, 5, 6] 31 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555656566 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 6, 5, 6] 31 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555656567 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 6, 5, 6] 31 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555656568 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 6, 5, 6] 31 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555656569 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 6, 5, 6] 31 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_55565656 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 5, 5, 6, 5, 6, 5, 6] 31 = true :=
  enumDegDPAux_of_vals p_555656565 p_555656566 p_555656567 p_555656568 p_555656569

private theorem p_55565657 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 6, 5] 27 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565658 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 6, 5] 27 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565659 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 6, 5] 27 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5556565 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 6, 5, 6, 5] 27 = true :=
  enumDegDPAux_of_vals p_55565655 (enumTryVal_of_cont aux_55565656) p_55565657 p_55565658 p_55565659

theorem ok_5556565 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 6] 21 5 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true :=
  (enumTryVal_of_cont aux_5556565)

theorem ok_5556569 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 6] 21 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_555657555 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 7, 5, 5] 30 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555657556 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 7, 5, 5] 30 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555657557 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 7, 5, 5] 30 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555657558 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 7, 5, 5] 30 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555657559 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 7, 5, 5] 30 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_55565755 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 5, 5, 6, 5, 7, 5, 5] 30 = true :=
  enumDegDPAux_of_vals p_555657555 p_555657556 p_555657557 p_555657558 p_555657559

private theorem p_555657565 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 7, 5, 6] 29 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555657566 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 7, 5, 6] 29 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555657567 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 7, 5, 6] 29 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555657568 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 7, 5, 6] 29 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555657569 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 7, 5, 6] 29 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_55565756 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 5, 5, 6, 5, 7, 5, 6] 29 = true :=
  enumDegDPAux_of_vals p_555657565 p_555657566 p_555657567 p_555657568 p_555657569

private theorem p_55565757 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 7, 5] 26 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565758 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 7, 5] 26 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565759 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 7, 5] 26 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5556575 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 6, 5, 7, 5] 26 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55565755) (enumTryVal_of_cont aux_55565756) p_55565757 p_55565758 p_55565759

private theorem p_5556576 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 7] 20 6 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556577 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 7] 20 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556578 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 7] 20 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556579 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 7] 20 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555657 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 5, 6, 5, 7] 20 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5556575) p_5556576 p_5556577 p_5556578 p_5556579

theorem ok_555657 :
    enumTryVal 10 40 4 [5, 5, 5, 6, 5] 17 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  (enumTryVal_of_cont aux_555657)

theorem ok_555669 :
    enumTryVal 10 40 4 [5, 5, 5, 6, 6] 16 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_5566575 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 5, 7] 18 5 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566576 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 5, 7] 18 6 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566577 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 5, 7] 18 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566578 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 5, 7] 18 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566579 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 5, 7] 18 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_556657 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 6, 6, 5, 7] 18 = true :=
  enumDegDPAux_of_vals p_5566575 p_5566576 p_5566577 p_5566578 p_5566579

theorem ok_556657 :
    enumTryVal 10 40 4 [5, 5, 6, 6, 5] 15 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  (enumTryVal_of_cont aux_556657)

private theorem p_56655 :
    enumTryVal 10 40 5 [5, 6, 6, 5] 10 5 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

private theorem p_566565 :
    enumTryVal 10 40 4 [5, 6, 6, 5, 6] 14 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_56656655 :
    enumTryVal 10 40 2 [5, 6, 6, 5, 6, 6, 5] 24 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_566566565 :
    enumTryVal 10 40 1 [5, 6, 6, 5, 6, 6, 5, 6] 28 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_5665665665 :
    enumTryVal 10 40 0 [5, 6, 6, 5, 6, 6, 5, 6, 6] 33 5 (enumDegDPAux 10 outR inBClq embReqs 40 0) = true := by
  decide +kernel

private theorem p_5665665666 :
    enumTryVal 10 40 0 [5, 6, 6, 5, 6, 6, 5, 6, 6] 33 6 (enumDegDPAux 10 outR inBClq embReqs 40 0) = true := by
  decide +kernel

private theorem p_5665665667 :
    enumTryVal 10 40 0 [5, 6, 6, 5, 6, 6, 5, 6, 6] 33 7 (enumDegDPAux 10 outR inBClq embReqs 40 0) = true := by
  decide +kernel

private theorem p_5665665668 :
    enumTryVal 10 40 0 [5, 6, 6, 5, 6, 6, 5, 6, 6] 33 8 (enumDegDPAux 10 outR inBClq embReqs 40 0) = true := by
  decide +kernel

private theorem p_5665665669 :
    enumTryVal 10 40 0 [5, 6, 6, 5, 6, 6, 5, 6, 6] 33 9 (enumDegDPAux 10 outR inBClq embReqs 40 0) = true := by
  decide +kernel

private theorem aux_566566566 :
    enumDegDPAux 10 outR inBClq embReqs 40 1 [5, 6, 6, 5, 6, 6, 5, 6, 6] 33 = true :=
  enumDegDPAux_of_vals p_5665665665 p_5665665666 p_5665665667 p_5665665668 p_5665665669

private theorem p_566566567 :
    enumTryVal 10 40 1 [5, 6, 6, 5, 6, 6, 5, 6] 28 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_566566568 :
    enumTryVal 10 40 1 [5, 6, 6, 5, 6, 6, 5, 6] 28 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_566566569 :
    enumTryVal 10 40 1 [5, 6, 6, 5, 6, 6, 5, 6] 28 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_56656656 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 6, 6, 5, 6, 6, 5, 6] 28 = true :=
  enumDegDPAux_of_vals p_566566565 (enumTryVal_of_cont aux_566566566) p_566566567 p_566566568 p_566566569

private theorem p_56656657 :
    enumTryVal 10 40 2 [5, 6, 6, 5, 6, 6, 5] 24 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_56656658 :
    enumTryVal 10 40 2 [5, 6, 6, 5, 6, 6, 5] 24 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_56656659 :
    enumTryVal 10 40 2 [5, 6, 6, 5, 6, 6, 5] 24 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5665665 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 6, 6, 5, 6, 6, 5] 24 = true :=
  enumDegDPAux_of_vals p_56656655 (enumTryVal_of_cont aux_56656656) p_56656657 p_56656658 p_56656659

private theorem p_56656665 :
    enumTryVal 10 40 2 [5, 6, 6, 5, 6, 6, 6] 23 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_56656666 :
    enumTryVal 10 40 2 [5, 6, 6, 5, 6, 6, 6] 23 6 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_56656667 :
    enumTryVal 10 40 2 [5, 6, 6, 5, 6, 6, 6] 23 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_56656668 :
    enumTryVal 10 40 2 [5, 6, 6, 5, 6, 6, 6] 23 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_56656669 :
    enumTryVal 10 40 2 [5, 6, 6, 5, 6, 6, 6] 23 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5665666 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 6, 6, 5, 6, 6, 6] 23 = true :=
  enumDegDPAux_of_vals p_56656665 p_56656666 p_56656667 p_56656668 p_56656669

private theorem p_5665667 :
    enumTryVal 10 40 3 [5, 6, 6, 5, 6, 6] 19 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5665668 :
    enumTryVal 10 40 3 [5, 6, 6, 5, 6, 6] 19 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5665669 :
    enumTryVal 10 40 3 [5, 6, 6, 5, 6, 6] 19 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_566566 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 6, 6, 5, 6, 6] 19 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5665665) (enumTryVal_of_cont aux_5665666) p_5665667 p_5665668 p_5665669

private theorem p_566567 :
    enumTryVal 10 40 4 [5, 6, 6, 5, 6] 14 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_566568 :
    enumTryVal 10 40 4 [5, 6, 6, 5, 6] 14 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_566569 :
    enumTryVal 10 40 4 [5, 6, 6, 5, 6] 14 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem aux_56656 :
    enumDegDPAux 10 outR inBClq embReqs 40 5 [5, 6, 6, 5, 6] 14 = true :=
  enumDegDPAux_of_vals p_566565 (enumTryVal_of_cont aux_566566) p_566567 p_566568 p_566569

private theorem p_56657 :
    enumTryVal 10 40 5 [5, 6, 6, 5] 10 7 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

private theorem p_56658 :
    enumTryVal 10 40 5 [5, 6, 6, 5] 10 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

private theorem p_56659 :
    enumTryVal 10 40 5 [5, 6, 6, 5] 10 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

private theorem aux_5665 :
    enumDegDPAux 10 outR inBClq embReqs 40 6 [5, 6, 6, 5] 10 = true :=
  enumDegDPAux_of_vals p_56655 (enumTryVal_of_cont aux_56656) p_56657 p_56658 p_56659

theorem ok_5665 :
    enumTryVal 10 40 6 [5, 6, 6] 5 5 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true :=
  (enumTryVal_of_cont aux_5665)

end H9D10
