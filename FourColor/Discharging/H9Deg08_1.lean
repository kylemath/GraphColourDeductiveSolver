import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5557655 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557656 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557657 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557658 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557659 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555765 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 7, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_5557655 p_5557656 p_5557657 p_5557658 p_5557659

theorem ok_555765 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555765)

private theorem p_55666655 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55666656 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55666657 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55666658 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55666659 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5566665 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 6, 6, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_55666655 p_55666656 p_55666657 p_55666658 p_55666659

private theorem p_55666665 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55666666 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55666667 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55666668 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55666669 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5566666 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 6, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_55666665 p_55666666 p_55666667 p_55666668 p_55666669

private theorem p_55666675 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55666676 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55666677 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55666678 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55666679 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5566667 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 6, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_55666675 p_55666676 p_55666677 p_55666678 p_55666679

private theorem p_5566668 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566669 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556666 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5566665) (enumTryVal_of_cont aux_5566666) (enumTryVal_of_cont aux_5566667) p_5566668 p_5566669

theorem ok_556666 :
    enumTryVal 8 20 2 [5, 5, 6, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556666)

private theorem p_5656775 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656776 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656777 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656778 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656779 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_565677 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 5, 6, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_5656775 p_5656776 p_5656777 p_5656778 p_5656779

theorem ok_565677 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_565677)

private theorem p_5667755 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5667756 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5667757 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5667758 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5667759 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566775 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 7, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5667755 p_5667756 p_5667757 p_5667758 p_5667759

private theorem p_5667765 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5667766 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5667767 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5667768 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5667769 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566776 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 7, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_5667765 p_5667766 p_5667767 p_5667768 p_5667769

private theorem p_566777 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566778 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566779 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56677 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 7, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_566775) (enumTryVal_of_cont aux_566776) p_566777 p_566778 p_566779

theorem ok_56677 :
    enumTryVal 8 20 3 [5, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56677)

private theorem p_566795 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566796 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566797 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566798 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566799 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56679 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_566795 p_566796 p_566797 p_566798 p_566799

theorem ok_56679 :
    enumTryVal 8 20 3 [5, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56679)

private theorem p_567595 :
    enumTryVal 8 20 2 [5, 6, 7, 5, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567596 :
    enumTryVal 8 20 2 [5, 6, 7, 5, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567597 :
    enumTryVal 8 20 2 [5, 6, 7, 5, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567598 :
    enumTryVal 8 20 2 [5, 6, 7, 5, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567599 :
    enumTryVal 8 20 2 [5, 6, 7, 5, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56759 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_567595 p_567596 p_567597 p_567598 p_567599

theorem ok_56759 :
    enumTryVal 8 20 3 [5, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56759)

private theorem p_567695 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567696 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567697 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567698 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567699 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56769 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_567695 p_567696 p_567697 p_567698 p_567699

theorem ok_56769 :
    enumTryVal 8 20 3 [5, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56769)

private theorem p_568785 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568786 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568787 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568788 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568789 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56878 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_568785 p_568786 p_568787 p_568788 p_568789

theorem ok_56878 :
    enumTryVal 8 20 3 [5, 6, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56878)

private theorem p_569775 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569776 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569777 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569778 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569779 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56977 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_569775 p_569776 p_569777 p_569778 p_569779

theorem ok_56977 :
    enumTryVal 8 20 3 [5, 6, 9, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56977)

private theorem p_57985 :
    enumTryVal 8 20 3 [5, 7, 9, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57986 :
    enumTryVal 8 20 3 [5, 7, 9, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57987 :
    enumTryVal 8 20 3 [5, 7, 9, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_579885 :
    enumTryVal 8 20 2 [5, 7, 9, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579886 :
    enumTryVal 8 20 2 [5, 7, 9, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579887 :
    enumTryVal 8 20 2 [5, 7, 9, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579888 :
    enumTryVal 8 20 2 [5, 7, 9, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579889 :
    enumTryVal 8 20 2 [5, 7, 9, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57988 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 9, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_579885 p_579886 p_579887 p_579888 p_579889

private theorem p_579895 :
    enumTryVal 8 20 2 [5, 7, 9, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579896 :
    enumTryVal 8 20 2 [5, 7, 9, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579897 :
    enumTryVal 8 20 2 [5, 7, 9, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579898 :
    enumTryVal 8 20 2 [5, 7, 9, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579899 :
    enumTryVal 8 20 2 [5, 7, 9, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57989 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 9, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_579895 p_579896 p_579897 p_579898 p_579899

private theorem aux_5798 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_57985 p_57986 p_57987 (enumTryVal_of_cont aux_57988) (enumTryVal_of_cont aux_57989)

theorem ok_5798 :
    enumTryVal 8 20 4 [5, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5798)

private theorem p_58765 :
    enumTryVal 8 20 3 [5, 8, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58766 :
    enumTryVal 8 20 3 [5, 8, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58767 :
    enumTryVal 8 20 3 [5, 8, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58768 :
    enumTryVal 8 20 3 [5, 8, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58769 :
    enumTryVal 8 20 3 [5, 8, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5876 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 8, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_58765 p_58766 p_58767 p_58768 p_58769

theorem ok_5876 :
    enumTryVal 8 20 4 [5, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5876)

private theorem p_5965 :
    enumTryVal 8 20 4 [5, 9, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_59665 :
    enumTryVal 8 20 3 [5, 9, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59666 :
    enumTryVal 8 20 3 [5, 9, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59667 :
    enumTryVal 8 20 3 [5, 9, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59668 :
    enumTryVal 8 20 3 [5, 9, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59669 :
    enumTryVal 8 20 3 [5, 9, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5966 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 9, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_59665 p_59666 p_59667 p_59668 p_59669

private theorem p_59675 :
    enumTryVal 8 20 3 [5, 9, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59676 :
    enumTryVal 8 20 3 [5, 9, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59677 :
    enumTryVal 8 20 3 [5, 9, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59678 :
    enumTryVal 8 20 3 [5, 9, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59679 :
    enumTryVal 8 20 3 [5, 9, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5967 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 9, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_59675 p_59676 p_59677 p_59678 p_59679

private theorem p_59685 :
    enumTryVal 8 20 3 [5, 9, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59686 :
    enumTryVal 8 20 3 [5, 9, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59687 :
    enumTryVal 8 20 3 [5, 9, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59688 :
    enumTryVal 8 20 3 [5, 9, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59689 :
    enumTryVal 8 20 3 [5, 9, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5968 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 9, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_59685 p_59686 p_59687 p_59688 p_59689

private theorem p_59695 :
    enumTryVal 8 20 3 [5, 9, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59696 :
    enumTryVal 8 20 3 [5, 9, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59697 :
    enumTryVal 8 20 3 [5, 9, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59698 :
    enumTryVal 8 20 3 [5, 9, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59699 :
    enumTryVal 8 20 3 [5, 9, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5969 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 9, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_59695 p_59696 p_59697 p_59698 p_59699

private theorem aux_596 :
    enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_5965 (enumTryVal_of_cont aux_5966) (enumTryVal_of_cont aux_5967) (enumTryVal_of_cont aux_5968) (enumTryVal_of_cont aux_5969)

theorem ok_596 :
    enumTryVal 8 20 5 [5, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true :=
  (enumTryVal_of_cont aux_596)

private theorem p_666675 :
    enumTryVal 8 20 2 [6, 6, 6, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_6666765 :
    enumTryVal 8 20 1 [6, 6, 6, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_66667665 :
    enumTryVal 8 20 0 [6, 6, 6, 6, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_66667666 :
    enumTryVal 8 20 0 [6, 6, 6, 6, 7, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_66667667 :
    enumTryVal 8 20 0 [6, 6, 6, 6, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_66667668 :
    enumTryVal 8 20 0 [6, 6, 6, 6, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_66667669 :
    enumTryVal 8 20 0 [6, 6, 6, 6, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_6666766 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [6, 6, 6, 6, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_66667665 p_66667666 p_66667667 p_66667668 p_66667669

private theorem p_6666767 :
    enumTryVal 8 20 1 [6, 6, 6, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_6666768 :
    enumTryVal 8 20 1 [6, 6, 6, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_6666769 :
    enumTryVal 8 20 1 [6, 6, 6, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_666676 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [6, 6, 6, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_6666765 (enumTryVal_of_cont aux_6666766) p_6666767 p_6666768 p_6666769

private theorem p_666677 :
    enumTryVal 8 20 2 [6, 6, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_666678 :
    enumTryVal 8 20 2 [6, 6, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_666679 :
    enumTryVal 8 20 2 [6, 6, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_66667 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [6, 6, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_666675 (enumTryVal_of_cont aux_666676) p_666677 p_666678 p_666679

theorem ok_66667 :
    enumTryVal 8 20 3 [6, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_66667)

private theorem p_6695 :
    enumTryVal 8 20 4 [6, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_66965 :
    enumTryVal 8 20 3 [6, 6, 9, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66966 :
    enumTryVal 8 20 3 [6, 6, 9, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66967 :
    enumTryVal 8 20 3 [6, 6, 9, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66968 :
    enumTryVal 8 20 3 [6, 6, 9, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66969 :
    enumTryVal 8 20 3 [6, 6, 9, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6696 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 6, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_66965 p_66966 p_66967 p_66968 p_66969

private theorem p_6697 :
    enumTryVal 8 20 4 [6, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_6698 :
    enumTryVal 8 20 4 [6, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_6699 :
    enumTryVal 8 20 4 [6, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem aux_669 :
    enumDegDPAux 8 outR inBClq embReqs 20 5 [6, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_6695 (enumTryVal_of_cont aux_6696) p_6697 p_6698 p_6699

theorem ok_669 :
    enumTryVal 8 20 5 [6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true :=
  (enumTryVal_of_cont aux_669)

end H9D08
