import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 8 20 4 [5, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true ∧
    enumTryVal 8 20 2 [5, 6, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true ∧
    enumTryVal 8 20 4 [5, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true ∧
    enumTryVal 8 20 2 [5, 7, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true ∧
    enumTryVal 8 20 5 [6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true ∧
    enumTryVal 8 20 1 [6, 6, 6, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true ∧
    enumTryVal 8 20 5 [6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true ∧
    enumTryVal 8 20 5 [6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true := by
  decide +kernel

theorem ok_5655 :
    enumTryVal 8 20 4 [5, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  pruned_ok.1

theorem ok_566755 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  pruned_ok.2.1

theorem ok_5756 :
    enumTryVal 8 20 4 [5, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  pruned_ok.2.2.1

theorem ok_576665 :
    enumTryVal 8 20 2 [5, 7, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  pruned_ok.2.2.2.1

theorem ok_665 :
    enumTryVal 8 20 5 [6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true :=
  pruned_ok.2.2.2.2.1

theorem ok_6666665 :
    enumTryVal 8 20 1 [6, 6, 6, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true :=
  pruned_ok.2.2.2.2.2.1

theorem ok_675 :
    enumTryVal 8 20 5 [6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true :=
  pruned_ok.2.2.2.2.2.2.1

theorem ok_685 :
    enumTryVal 8 20 5 [6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true :=
  pruned_ok.2.2.2.2.2.2.2

private theorem p_5556685 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556686 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556687 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556688 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556689 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555668 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 6, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_5556685 p_5556686 p_5556687 p_5556688 p_5556689

theorem ok_555668 :
    enumTryVal 8 20 2 [5, 5, 5, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555668)

private theorem p_5568655 :
    enumTryVal 8 20 1 [5, 5, 6, 8, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5568656 :
    enumTryVal 8 20 1 [5, 5, 6, 8, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5568657 :
    enumTryVal 8 20 1 [5, 5, 6, 8, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5568658 :
    enumTryVal 8 20 1 [5, 5, 6, 8, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5568659 :
    enumTryVal 8 20 1 [5, 5, 6, 8, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556865 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 8, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_5568655 p_5568656 p_5568657 p_5568658 p_5568659

private theorem p_5568665 :
    enumTryVal 8 20 1 [5, 5, 6, 8, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5568666 :
    enumTryVal 8 20 1 [5, 5, 6, 8, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5568667 :
    enumTryVal 8 20 1 [5, 5, 6, 8, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5568668 :
    enumTryVal 8 20 1 [5, 5, 6, 8, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5568669 :
    enumTryVal 8 20 1 [5, 5, 6, 8, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556866 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 8, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5568665 p_5568666 p_5568667 p_5568668 p_5568669

private theorem p_556867 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556868 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556869 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55686 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 8, 6] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_556865) (enumTryVal_of_cont aux_556866) p_556867 p_556868 p_556869

theorem ok_55686 :
    enumTryVal 8 20 3 [5, 5, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55686)

private theorem p_55757655 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55757656 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55757657 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55757658 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55757659 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5575765 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 7, 5, 7, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_55757655 p_55757656 p_55757657 p_55757658 p_55757659

private theorem p_55757665 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55757666 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55757667 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55757668 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55757669 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5575766 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 7, 5, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_55757665 p_55757666 p_55757667 p_55757668 p_55757669

private theorem p_5575767 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575768 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575769 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557576 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 5, 7, 6] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5575765) (enumTryVal_of_cont aux_5575766) p_5575767 p_5575768 p_5575769

theorem ok_557576 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_557576)

theorem ok_557578 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5656765 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_56567665 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56567666 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 7, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56567667 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56567668 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56567669 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5656766 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 5, 6, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_56567665 p_56567666 p_56567667 p_56567668 p_56567669

private theorem p_5656767 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656768 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656769 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_565676 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 5, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_5656765 (enumTryVal_of_cont aux_5656766) p_5656767 p_5656768 p_5656769

theorem ok_565676 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_565676)

private theorem p_5657755 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5657756 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5657757 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5657758 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5657759 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_565775 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 5, 7, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5657755 p_5657756 p_5657757 p_5657758 p_5657759

private theorem p_565776 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565777 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565778 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565779 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56577 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 5, 7, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_565775) p_565776 p_565777 p_565778 p_565779

theorem ok_56577 :
    enumTryVal 8 20 3 [5, 6, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56577)

theorem ok_56666669 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_5667595 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 5, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5667596 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 5, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5667597 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 5, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5667598 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 5, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5667599 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 5, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566759 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 7, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_5667595 p_5667596 p_5667597 p_5667598 p_5667599

theorem ok_566759 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_566759)

private theorem p_568665 :
    enumTryVal 8 20 2 [5, 6, 8, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568666 :
    enumTryVal 8 20 2 [5, 6, 8, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568667 :
    enumTryVal 8 20 2 [5, 6, 8, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568668 :
    enumTryVal 8 20 2 [5, 6, 8, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568669 :
    enumTryVal 8 20 2 [5, 6, 8, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56866 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_568665 p_568666 p_568667 p_568668 p_568669

theorem ok_56866 :
    enumTryVal 8 20 3 [5, 6, 8, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56866)

private theorem p_569955 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569956 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569957 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569958 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569959 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56995 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_569955 p_569956 p_569957 p_569958 p_569959

theorem ok_56995 :
    enumTryVal 8 20 3 [5, 6, 9, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56995)

private theorem p_57955 :
    enumTryVal 8 20 3 [5, 7, 9, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57956 :
    enumTryVal 8 20 3 [5, 7, 9, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57957 :
    enumTryVal 8 20 3 [5, 7, 9, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_579585 :
    enumTryVal 8 20 2 [5, 7, 9, 5, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579586 :
    enumTryVal 8 20 2 [5, 7, 9, 5, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579587 :
    enumTryVal 8 20 2 [5, 7, 9, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579588 :
    enumTryVal 8 20 2 [5, 7, 9, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579589 :
    enumTryVal 8 20 2 [5, 7, 9, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57958 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 9, 5, 8] 0 = true :=
  enumDegDPAux_of_vals p_579585 p_579586 p_579587 p_579588 p_579589

private theorem p_579595 :
    enumTryVal 8 20 2 [5, 7, 9, 5, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579596 :
    enumTryVal 8 20 2 [5, 7, 9, 5, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579597 :
    enumTryVal 8 20 2 [5, 7, 9, 5, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579598 :
    enumTryVal 8 20 2 [5, 7, 9, 5, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579599 :
    enumTryVal 8 20 2 [5, 7, 9, 5, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57959 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 9, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_579595 p_579596 p_579597 p_579598 p_579599

private theorem aux_5795 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_57955 p_57956 p_57957 (enumTryVal_of_cont aux_57958) (enumTryVal_of_cont aux_57959)

theorem ok_5795 :
    enumTryVal 8 20 4 [5, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5795)

theorem ok_666669 :
    enumTryVal 8 20 2 [6, 6, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_66775 :
    enumTryVal 8 20 3 [6, 6, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66776 :
    enumTryVal 8 20 3 [6, 6, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_667775 :
    enumTryVal 8 20 2 [6, 6, 7, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667776 :
    enumTryVal 8 20 2 [6, 6, 7, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667777 :
    enumTryVal 8 20 2 [6, 6, 7, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667778 :
    enumTryVal 8 20 2 [6, 6, 7, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667779 :
    enumTryVal 8 20 2 [6, 6, 7, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_66777 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [6, 6, 7, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_667775 p_667776 p_667777 p_667778 p_667779

private theorem p_667785 :
    enumTryVal 8 20 2 [6, 6, 7, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667786 :
    enumTryVal 8 20 2 [6, 6, 7, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667787 :
    enumTryVal 8 20 2 [6, 6, 7, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667788 :
    enumTryVal 8 20 2 [6, 6, 7, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667789 :
    enumTryVal 8 20 2 [6, 6, 7, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_66778 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [6, 6, 7, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_667785 p_667786 p_667787 p_667788 p_667789

private theorem p_667795 :
    enumTryVal 8 20 2 [6, 6, 7, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667796 :
    enumTryVal 8 20 2 [6, 6, 7, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667797 :
    enumTryVal 8 20 2 [6, 6, 7, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667798 :
    enumTryVal 8 20 2 [6, 6, 7, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667799 :
    enumTryVal 8 20 2 [6, 6, 7, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_66779 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [6, 6, 7, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_667795 p_667796 p_667797 p_667798 p_667799

private theorem aux_6677 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 6, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_66775 p_66776 (enumTryVal_of_cont aux_66777) (enumTryVal_of_cont aux_66778) (enumTryVal_of_cont aux_66779)

theorem ok_6677 :
    enumTryVal 8 20 4 [6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6677)

theorem ok_9 :
    enumTryVal 8 20 7 [] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 7) = true := by
  decide +kernel

end H9D08
