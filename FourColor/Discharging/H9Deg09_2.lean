import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 9 30 0 [5, 5, 5, 6, 6, 6, 6, 6] 28 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true ∧
    enumTryVal 9 30 4 [5, 5, 7, 6] 9 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true ∧
    enumTryVal 9 30 6 [5, 5] 0 9 (enumDegDPAux 9 outR inBClq embReqs 30 6) = true ∧
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 6, 5] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true ∧
    enumTryVal 9 30 4 [5, 6, 5, 7] 9 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true ∧
    enumTryVal 9 30 3 [5, 6, 6, 5, 6] 14 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 6, 5] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true ∧
    enumTryVal 9 30 1 [5, 6, 6, 6, 5, 6, 6] 23 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true ∧
    enumTryVal 9 30 2 [5, 6, 6, 6, 6, 5] 18 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true ∧
    enumTryVal 9 30 3 [5, 6, 6, 6, 6] 13 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 5 [5, 6, 6] 5 8 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true ∧
    enumTryVal 9 30 7 [5] 0 8 (enumDegDPAux 9 outR inBClq embReqs 30 7) = true ∧
    enumTryVal 9 30 8 [] 0 9 (enumDegDPAux 9 outR inBClq embReqs 30 8) = true := by
  decide +kernel

theorem ok_555666665 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 6, 6, 6, 6] 28 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true :=
  pruned_ok.1

theorem ok_55768 :
    enumTryVal 9 30 4 [5, 5, 7, 6] 9 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true :=
  pruned_ok.2.1

theorem ok_559 :
    enumTryVal 9 30 6 [5, 5] 0 9 (enumDegDPAux 9 outR inBClq embReqs 30 6) = true :=
  pruned_ok.2.2.1

theorem ok_56566655 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 6, 5] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  pruned_ok.2.2.2.1

theorem ok_56578 :
    enumTryVal 9 30 4 [5, 6, 5, 7] 9 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true :=
  pruned_ok.2.2.2.2.1

theorem ok_566565 :
    enumTryVal 9 30 3 [5, 6, 6, 5, 6] 14 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  pruned_ok.2.2.2.2.2.1

theorem ok_56656659 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 6, 5] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  pruned_ok.2.2.2.2.2.2.1

theorem ok_56665665 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 5, 6, 6] 23 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  pruned_ok.2.2.2.2.2.2.2.1

theorem ok_5666655 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 6, 5] 18 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.1

theorem ok_566668 :
    enumTryVal 9 30 3 [5, 6, 6, 6, 6] 13 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.1

theorem ok_5668 :
    enumTryVal 9 30 5 [5, 6, 6] 5 8 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.2.1

theorem ok_58 :
    enumTryVal 9 30 7 [5] 0 8 (enumDegDPAux 9 outR inBClq embReqs 30 7) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem ok_9 :
    enumTryVal 9 30 8 [] 0 9 (enumDegDPAux 9 outR inBClq embReqs 30 8) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2

theorem ok_5555555 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 5, 5] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5555677 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 6, 7] 20 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5556568 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 6] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55565855 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 8, 5] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55565856 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 8, 5] 24 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55565857 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 8, 5] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55565858 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 8, 5] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55565859 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 8, 5] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5556585 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 6, 5, 8, 5] 24 = true :=
  enumDegDPAux_of_vals p_55565855 p_55565856 p_55565857 p_55565858 p_55565859

private theorem p_5556586 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 8] 20 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5556587 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 8] 20 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5556588 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 8] 20 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5556589 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 8] 20 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_555658 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 6, 5, 8] 20 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5556585) p_5556586 p_5556587 p_5556588 p_5556589

theorem ok_555658 :
    enumTryVal 9 30 3 [5, 5, 5, 6, 5] 17 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_555658)

theorem ok_5556759 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 7, 5] 19 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_555767 :
    enumTryVal 9 30 3 [5, 5, 5, 7, 6] 15 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_55666568 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 5, 6] 23 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_556667555 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 7, 5, 5] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556667556 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 7, 5, 5] 25 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556667557 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 7, 5, 5] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556667558 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 7, 5, 5] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556667559 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 7, 5, 5] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55666755 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 6, 6, 7, 5, 5] 25 = true :=
  enumDegDPAux_of_vals p_556667555 p_556667556 p_556667557 p_556667558 p_556667559

private theorem p_55666756 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 7, 5] 21 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55666757 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 7, 5] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55666758 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 7, 5] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55666759 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 7, 5] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5566675 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 6, 6, 7, 5] 21 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55666755) p_55666756 p_55666757 p_55666758 p_55666759

private theorem p_5566676 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 6, 7] 16 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5566677 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 6, 7] 16 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5566678 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 6, 7] 16 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5566679 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 6, 7] 16 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_556667 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 6, 6, 7] 16 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5566675) p_5566676 p_5566677 p_5566678 p_5566679

theorem ok_556667 :
    enumTryVal 9 30 3 [5, 5, 6, 6, 6] 14 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_556667)

private theorem p_5566765 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 7, 6] 16 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5566766 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 7, 6] 16 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5566767 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 7, 6] 16 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5566768 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 7, 6] 16 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5566769 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 7, 6] 16 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_556676 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 6, 7, 6] 16 = true :=
  enumDegDPAux_of_vals p_5566765 p_5566766 p_5566767 p_5566768 p_5566769

theorem ok_556676 :
    enumTryVal 9 30 3 [5, 5, 6, 6, 7] 12 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_556676)

private theorem p_55695 :
    enumTryVal 9 30 4 [5, 5, 6, 9] 8 5 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_55696 :
    enumTryVal 9 30 4 [5, 5, 6, 9] 8 6 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_55697 :
    enumTryVal 9 30 4 [5, 5, 6, 9] 8 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_55698 :
    enumTryVal 9 30 4 [5, 5, 6, 9] 8 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_55699 :
    enumTryVal 9 30 4 [5, 5, 6, 9] 8 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem aux_5569 :
    enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 6, 9] 8 = true :=
  enumDegDPAux_of_vals p_55695 p_55696 p_55697 p_55698 p_55699

theorem ok_5569 :
    enumTryVal 9 30 5 [5, 5, 6] 5 9 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true :=
  (enumTryVal_of_cont aux_5569)

private theorem p_55855 :
    enumTryVal 9 30 4 [5, 5, 8, 5] 8 5 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_55856 :
    enumTryVal 9 30 4 [5, 5, 8, 5] 8 6 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_55857 :
    enumTryVal 9 30 4 [5, 5, 8, 5] 8 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_55858 :
    enumTryVal 9 30 4 [5, 5, 8, 5] 8 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_55859 :
    enumTryVal 9 30 4 [5, 5, 8, 5] 8 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem aux_5585 :
    enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 8, 5] 8 = true :=
  enumDegDPAux_of_vals p_55855 p_55856 p_55857 p_55858 p_55859

private theorem p_5586 :
    enumTryVal 9 30 5 [5, 5, 8] 4 6 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := by
  decide +kernel

private theorem p_5587 :
    enumTryVal 9 30 5 [5, 5, 8] 4 7 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := by
  decide +kernel

private theorem p_5588 :
    enumTryVal 9 30 5 [5, 5, 8] 4 8 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := by
  decide +kernel

private theorem p_5589 :
    enumTryVal 9 30 5 [5, 5, 8] 4 9 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := by
  decide +kernel

private theorem aux_558 :
    enumDegDPAux 9 outR inBClq embReqs 30 6 [5, 5, 8] 4 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5585) p_5586 p_5587 p_5588 p_5589

theorem ok_558 :
    enumTryVal 9 30 6 [5, 5] 0 8 (enumDegDPAux 9 outR inBClq embReqs 30 6) = true :=
  (enumTryVal_of_cont aux_558)

private theorem p_566566665 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 6, 6] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566566666 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 6, 6] 27 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566566667 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 6, 6] 27 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566566668 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 6, 6] 27 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566566669 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 6, 6] 27 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56656666 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 6, 5, 6, 6, 6, 6] 27 = true :=
  enumDegDPAux_of_vals p_566566665 p_566566666 p_566566667 p_566566668 p_566566669

theorem ok_56656666 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 6, 6] 23 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_56656666)

end H9D09
