import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 8 20 3 [5, 6, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true ∧
    enumTryVal 8 20 3 [5, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true ∧
    enumTryVal 8 20 2 [5, 7, 5, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true ∧
    enumTryVal 8 20 4 [5, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true ∧
    enumTryVal 8 20 4 [6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true ∧
    enumTryVal 8 20 0 [6, 6, 6, 6, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true ∧
    enumTryVal 8 20 4 [6, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true ∧
    enumTryVal 8 20 6 [7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 6) = true := by
  decide +kernel

theorem ok_56655 :
    enumTryVal 8 20 3 [5, 6, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  pruned_ok.1

theorem ok_56755 :
    enumTryVal 8 20 3 [5, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  pruned_ok.2.1

theorem ok_575765 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  pruned_ok.2.2.1

theorem ok_5865 :
    enumTryVal 8 20 4 [5, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  pruned_ok.2.2.2.1

theorem ok_6665 :
    enumTryVal 8 20 4 [6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  pruned_ok.2.2.2.2.1

theorem ok_66666665 :
    enumTryVal 8 20 0 [6, 6, 6, 6, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true :=
  pruned_ok.2.2.2.2.2.1

theorem ok_6775 :
    enumTryVal 8 20 4 [6, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  pruned_ok.2.2.2.2.2.2.1

theorem ok_75 :
    enumTryVal 8 20 6 [7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 6) = true :=
  pruned_ok.2.2.2.2.2.2.2

private theorem p_5566595 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566596 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566597 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566598 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566599 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556659 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_5566595 p_5566596 p_5566597 p_5566598 p_5566599

theorem ok_556659 :
    enumTryVal 8 20 2 [5, 5, 6, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556659)

private theorem p_55667575 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667576 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667577 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667578 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667579 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5566757 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 6, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_55667575 p_55667576 p_55667577 p_55667578 p_55667579

theorem ok_5566757 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true :=
  (enumTryVal_of_cont aux_5566757)

theorem ok_556769 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556885 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556886 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556887 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556888 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556889 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55688 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_556885 p_556886 p_556887 p_556888 p_556889

theorem ok_55688 :
    enumTryVal 8 20 3 [5, 5, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55688)

private theorem p_55756755 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55756756 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 6, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55756757 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 6, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55756758 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55756759 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5575675 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 7, 5, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_55756755 p_55756756 p_55756757 p_55756758 p_55756759

private theorem p_5575676 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575677 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575678 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575679 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557567 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 5, 6, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5575675) p_5575676 p_5575677 p_5575678 p_5575679

theorem ok_557567 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_557567)

theorem ok_557658 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_55865 :
    enumTryVal 8 20 3 [5, 5, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_558665 :
    enumTryVal 8 20 2 [5, 5, 8, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558666 :
    enumTryVal 8 20 2 [5, 5, 8, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558667 :
    enumTryVal 8 20 2 [5, 5, 8, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558668 :
    enumTryVal 8 20 2 [5, 5, 8, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558669 :
    enumTryVal 8 20 2 [5, 5, 8, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55866 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 8, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_558665 p_558666 p_558667 p_558668 p_558669

private theorem p_558675 :
    enumTryVal 8 20 2 [5, 5, 8, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558676 :
    enumTryVal 8 20 2 [5, 5, 8, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558677 :
    enumTryVal 8 20 2 [5, 5, 8, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558678 :
    enumTryVal 8 20 2 [5, 5, 8, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558679 :
    enumTryVal 8 20 2 [5, 5, 8, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55867 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 8, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_558675 p_558676 p_558677 p_558678 p_558679

private theorem p_558685 :
    enumTryVal 8 20 2 [5, 5, 8, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558686 :
    enumTryVal 8 20 2 [5, 5, 8, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558687 :
    enumTryVal 8 20 2 [5, 5, 8, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558688 :
    enumTryVal 8 20 2 [5, 5, 8, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558689 :
    enumTryVal 8 20 2 [5, 5, 8, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55868 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 8, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_558685 p_558686 p_558687 p_558688 p_558689

private theorem p_558695 :
    enumTryVal 8 20 2 [5, 5, 8, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558696 :
    enumTryVal 8 20 2 [5, 5, 8, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558697 :
    enumTryVal 8 20 2 [5, 5, 8, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558698 :
    enumTryVal 8 20 2 [5, 5, 8, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558699 :
    enumTryVal 8 20 2 [5, 5, 8, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55869 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 8, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_558695 p_558696 p_558697 p_558698 p_558699

private theorem aux_5586 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_55865 (enumTryVal_of_cont aux_55866) (enumTryVal_of_cont aux_55867) (enumTryVal_of_cont aux_55868) (enumTryVal_of_cont aux_55869)

theorem ok_5586 :
    enumTryVal 8 20 4 [5, 5, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5586)

private theorem p_57975 :
    enumTryVal 8 20 3 [5, 7, 9, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57976 :
    enumTryVal 8 20 3 [5, 7, 9, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57977 :
    enumTryVal 8 20 3 [5, 7, 9, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_579785 :
    enumTryVal 8 20 2 [5, 7, 9, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579786 :
    enumTryVal 8 20 2 [5, 7, 9, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579787 :
    enumTryVal 8 20 2 [5, 7, 9, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579788 :
    enumTryVal 8 20 2 [5, 7, 9, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579789 :
    enumTryVal 8 20 2 [5, 7, 9, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57978 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 9, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_579785 p_579786 p_579787 p_579788 p_579789

private theorem p_579795 :
    enumTryVal 8 20 2 [5, 7, 9, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579796 :
    enumTryVal 8 20 2 [5, 7, 9, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579797 :
    enumTryVal 8 20 2 [5, 7, 9, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579798 :
    enumTryVal 8 20 2 [5, 7, 9, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579799 :
    enumTryVal 8 20 2 [5, 7, 9, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57979 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 9, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_579795 p_579796 p_579797 p_579798 p_579799

private theorem aux_5797 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_57975 p_57976 p_57977 (enumTryVal_of_cont aux_57978) (enumTryVal_of_cont aux_57979)

theorem ok_5797 :
    enumTryVal 8 20 4 [5, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5797)

private theorem p_57995 :
    enumTryVal 8 20 3 [5, 7, 9, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57996 :
    enumTryVal 8 20 3 [5, 7, 9, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57997 :
    enumTryVal 8 20 3 [5, 7, 9, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_579985 :
    enumTryVal 8 20 2 [5, 7, 9, 9, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579986 :
    enumTryVal 8 20 2 [5, 7, 9, 9, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579987 :
    enumTryVal 8 20 2 [5, 7, 9, 9, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579988 :
    enumTryVal 8 20 2 [5, 7, 9, 9, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579989 :
    enumTryVal 8 20 2 [5, 7, 9, 9, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57998 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 9, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_579985 p_579986 p_579987 p_579988 p_579989

private theorem p_579995 :
    enumTryVal 8 20 2 [5, 7, 9, 9, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579996 :
    enumTryVal 8 20 2 [5, 7, 9, 9, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579997 :
    enumTryVal 8 20 2 [5, 7, 9, 9, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579998 :
    enumTryVal 8 20 2 [5, 7, 9, 9, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579999 :
    enumTryVal 8 20 2 [5, 7, 9, 9, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57999 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 9, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_579995 p_579996 p_579997 p_579998 p_579999

private theorem aux_5799 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_57995 p_57996 p_57997 (enumTryVal_of_cont aux_57998) (enumTryVal_of_cont aux_57999)

theorem ok_5799 :
    enumTryVal 8 20 4 [5, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5799)

private theorem p_58875 :
    enumTryVal 8 20 3 [5, 8, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58876 :
    enumTryVal 8 20 3 [5, 8, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58877 :
    enumTryVal 8 20 3 [5, 8, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58878 :
    enumTryVal 8 20 3 [5, 8, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58879 :
    enumTryVal 8 20 3 [5, 8, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5887 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 8, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_58875 p_58876 p_58877 p_58878 p_58879

theorem ok_5887 :
    enumTryVal 8 20 4 [5, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5887)

theorem ok_66666666 :
    enumTryVal 8 20 0 [6, 6, 6, 6, 6, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_66675 :
    enumTryVal 8 20 3 [6, 6, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_666765 :
    enumTryVal 8 20 2 [6, 6, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_6667665 :
    enumTryVal 8 20 1 [6, 6, 6, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_66676665 :
    enumTryVal 8 20 0 [6, 6, 6, 7, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_66676666 :
    enumTryVal 8 20 0 [6, 6, 6, 7, 6, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_66676667 :
    enumTryVal 8 20 0 [6, 6, 6, 7, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_66676668 :
    enumTryVal 8 20 0 [6, 6, 6, 7, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_66676669 :
    enumTryVal 8 20 0 [6, 6, 6, 7, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_6667666 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [6, 6, 6, 7, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_66676665 p_66676666 p_66676667 p_66676668 p_66676669

private theorem p_6667667 :
    enumTryVal 8 20 1 [6, 6, 6, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_6667668 :
    enumTryVal 8 20 1 [6, 6, 6, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_6667669 :
    enumTryVal 8 20 1 [6, 6, 6, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_666766 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [6, 6, 6, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_6667665 (enumTryVal_of_cont aux_6667666) p_6667667 p_6667668 p_6667669

private theorem p_666767 :
    enumTryVal 8 20 2 [6, 6, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_666768 :
    enumTryVal 8 20 2 [6, 6, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_666769 :
    enumTryVal 8 20 2 [6, 6, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_66676 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [6, 6, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_666765 (enumTryVal_of_cont aux_666766) p_666767 p_666768 p_666769

private theorem p_666775 :
    enumTryVal 8 20 2 [6, 6, 6, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_666776 :
    enumTryVal 8 20 2 [6, 6, 6, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_666777 :
    enumTryVal 8 20 2 [6, 6, 6, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_666778 :
    enumTryVal 8 20 2 [6, 6, 6, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_666779 :
    enumTryVal 8 20 2 [6, 6, 6, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_66677 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [6, 6, 6, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_666775 p_666776 p_666777 p_666778 p_666779

private theorem p_66678 :
    enumTryVal 8 20 3 [6, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66679 :
    enumTryVal 8 20 3 [6, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6667 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_66675 (enumTryVal_of_cont aux_66676) (enumTryVal_of_cont aux_66677) p_66678 p_66679

theorem ok_6667 :
    enumTryVal 8 20 4 [6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6667)

private theorem p_67995 :
    enumTryVal 8 20 3 [6, 7, 9, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67996 :
    enumTryVal 8 20 3 [6, 7, 9, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67997 :
    enumTryVal 8 20 3 [6, 7, 9, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67998 :
    enumTryVal 8 20 3 [6, 7, 9, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67999 :
    enumTryVal 8 20 3 [6, 7, 9, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6799 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 7, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_67995 p_67996 p_67997 p_67998 p_67999

theorem ok_6799 :
    enumTryVal 8 20 4 [6, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6799)

end H9D08
