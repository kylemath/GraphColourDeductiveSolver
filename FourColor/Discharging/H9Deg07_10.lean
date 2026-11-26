import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 7 10 3 [6, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true ∧
    enumTryVal 7 10 3 [6, 7, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

theorem ok_6665 :
    enumTryVal 7 10 3 [6, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  pruned_ok.1

theorem ok_6785 :
    enumTryVal 7 10 3 [6, 7, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  pruned_ok.2

private theorem p_556785 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556786 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556787 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556788 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556789 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55678 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_556785 p_556786 p_556787 p_556788 p_556789

theorem ok_55678 :
    enumTryVal 7 10 2 [5, 5, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55678)

theorem ok_56665 :
    enumTryVal 7 10 2 [5, 6, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_566895 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566896 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566897 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566898 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566899 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56689 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_566895 p_566896 p_566897 p_566898 p_566899

theorem ok_56689 :
    enumTryVal 7 10 2 [5, 6, 6, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56689)

private theorem p_5677755 :
    enumTryVal 7 10 0 [5, 6, 7, 7, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5677756 :
    enumTryVal 7 10 0 [5, 6, 7, 7, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5677757 :
    enumTryVal 7 10 0 [5, 6, 7, 7, 7, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5677758 :
    enumTryVal 7 10 0 [5, 6, 7, 7, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5677759 :
    enumTryVal 7 10 0 [5, 6, 7, 7, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_567775 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 7, 7, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5677755 p_5677756 p_5677757 p_5677758 p_5677759

private theorem p_567776 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567777 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567778 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567779 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56777 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 7, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_567775) p_567776 p_567777 p_567778 p_567779

theorem ok_56777 :
    enumTryVal 7 10 2 [5, 6, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56777)

private theorem p_568755 :
    enumTryVal 7 10 1 [5, 6, 8, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_568756 :
    enumTryVal 7 10 1 [5, 6, 8, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_568757 :
    enumTryVal 7 10 1 [5, 6, 8, 7, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_568758 :
    enumTryVal 7 10 1 [5, 6, 8, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_568759 :
    enumTryVal 7 10 1 [5, 6, 8, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56875 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 8, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_568755 p_568756 p_568757 p_568758 p_568759

private theorem p_568765 :
    enumTryVal 7 10 1 [5, 6, 8, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_568766 :
    enumTryVal 7 10 1 [5, 6, 8, 7, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_568767 :
    enumTryVal 7 10 1 [5, 6, 8, 7, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_568768 :
    enumTryVal 7 10 1 [5, 6, 8, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_568769 :
    enumTryVal 7 10 1 [5, 6, 8, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56876 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 8, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_568765 p_568766 p_568767 p_568768 p_568769

private theorem p_56877 :
    enumTryVal 7 10 2 [5, 6, 8, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56878 :
    enumTryVal 7 10 2 [5, 6, 8, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56879 :
    enumTryVal 7 10 2 [5, 6, 8, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5687 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 8, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_56875) (enumTryVal_of_cont aux_56876) p_56877 p_56878 p_56879

theorem ok_5687 :
    enumTryVal 7 10 3 [5, 6, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5687)

private theorem p_5757755 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5757756 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5757757 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 7, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5757758 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5757759 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_575775 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 7, 5, 7, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5757755 p_5757756 p_5757757 p_5757758 p_5757759

private theorem p_575776 :
    enumTryVal 7 10 1 [5, 7, 5, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5757775 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5757776 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5757777 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5757778 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5757779 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_575777 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 7, 5, 7, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_5757775 p_5757776 p_5757777 p_5757778 p_5757779

private theorem p_575778 :
    enumTryVal 7 10 1 [5, 7, 5, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_575779 :
    enumTryVal 7 10 1 [5, 7, 5, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57577 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 5, 7, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_575775) p_575776 (enumTryVal_of_cont aux_575777) p_575778 p_575779

theorem ok_57577 :
    enumTryVal 7 10 2 [5, 7, 5, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_57577)

private theorem p_5766755 :
    enumTryVal 7 10 0 [5, 7, 6, 6, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5766756 :
    enumTryVal 7 10 0 [5, 7, 6, 6, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5766757 :
    enumTryVal 7 10 0 [5, 7, 6, 6, 7, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5766758 :
    enumTryVal 7 10 0 [5, 7, 6, 6, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5766759 :
    enumTryVal 7 10 0 [5, 7, 6, 6, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_576675 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 7, 6, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5766755 p_5766756 p_5766757 p_5766758 p_5766759

private theorem p_5766765 :
    enumTryVal 7 10 0 [5, 7, 6, 6, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5766766 :
    enumTryVal 7 10 0 [5, 7, 6, 6, 7, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5766767 :
    enumTryVal 7 10 0 [5, 7, 6, 6, 7, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5766768 :
    enumTryVal 7 10 0 [5, 7, 6, 6, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5766769 :
    enumTryVal 7 10 0 [5, 7, 6, 6, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_576676 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 7, 6, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_5766765 p_5766766 p_5766767 p_5766768 p_5766769

private theorem p_576677 :
    enumTryVal 7 10 1 [5, 7, 6, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576678 :
    enumTryVal 7 10 1 [5, 7, 6, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576679 :
    enumTryVal 7 10 1 [5, 7, 6, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57667 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_576675) (enumTryVal_of_cont aux_576676) p_576677 p_576678 p_576679

theorem ok_57667 :
    enumTryVal 7 10 2 [5, 7, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_57667)

private theorem p_576785 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576786 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576787 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576788 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576789 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57678 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 6, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_576785 p_576786 p_576787 p_576788 p_576789

theorem ok_57678 :
    enumTryVal 7 10 2 [5, 7, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_57678)

private theorem p_666785 :
    enumTryVal 7 10 1 [6, 6, 6, 7, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666786 :
    enumTryVal 7 10 1 [6, 6, 6, 7, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666787 :
    enumTryVal 7 10 1 [6, 6, 6, 7, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666788 :
    enumTryVal 7 10 1 [6, 6, 6, 7, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666789 :
    enumTryVal 7 10 1 [6, 6, 6, 7, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_66678 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [6, 6, 6, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_666785 p_666786 p_666787 p_666788 p_666789

theorem ok_66678 :
    enumTryVal 7 10 2 [6, 6, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_66678)

private theorem p_6865 :
    enumTryVal 7 10 3 [6, 8, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6866 :
    enumTryVal 7 10 3 [6, 8, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6867 :
    enumTryVal 7 10 3 [6, 8, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6868 :
    enumTryVal 7 10 3 [6, 8, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6869 :
    enumTryVal 7 10 3 [6, 8, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem aux_686 :
    enumDegDPAux 7 outR inBClq embReqs 10 4 [6, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_6865 p_6866 p_6867 p_6868 p_6869

theorem ok_686 :
    enumTryVal 7 10 4 [6, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true :=
  (enumTryVal_of_cont aux_686)

private theorem p_6875 :
    enumTryVal 7 10 3 [6, 8, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6876 :
    enumTryVal 7 10 3 [6, 8, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6877 :
    enumTryVal 7 10 3 [6, 8, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6878 :
    enumTryVal 7 10 3 [6, 8, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6879 :
    enumTryVal 7 10 3 [6, 8, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem aux_687 :
    enumDegDPAux 7 outR inBClq embReqs 10 4 [6, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_6875 p_6876 p_6877 p_6878 p_6879

theorem ok_687 :
    enumTryVal 7 10 4 [6, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true :=
  (enumTryVal_of_cont aux_687)

end H9D07
