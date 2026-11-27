import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

private theorem p_556665 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5566665 :
    enumTryVal 7 10 0 [5, 5, 6, 6, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5566666 :
    enumTryVal 7 10 0 [5, 5, 6, 6, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5566667 :
    enumTryVal 7 10 0 [5, 5, 6, 6, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5566668 :
    enumTryVal 7 10 0 [5, 5, 6, 6, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5566669 :
    enumTryVal 7 10 0 [5, 5, 6, 6, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_556666 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 5, 6, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5566665 p_5566666 p_5566667 p_5566668 p_5566669

private theorem p_5566675 :
    enumTryVal 7 10 0 [5, 5, 6, 6, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5566676 :
    enumTryVal 7 10 0 [5, 5, 6, 6, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5566677 :
    enumTryVal 7 10 0 [5, 5, 6, 6, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5566678 :
    enumTryVal 7 10 0 [5, 5, 6, 6, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5566679 :
    enumTryVal 7 10 0 [5, 5, 6, 6, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_556667 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 5, 6, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5566675 p_5566676 p_5566677 p_5566678 p_5566679

private theorem p_556668 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556669 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55666 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_556665 (enumTryVal_of_cont aux_556666) (enumTryVal_of_cont aux_556667) p_556668 p_556669

theorem ok_55666 :
    enumTryVal 7 10 2 [5, 5, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55666)

theorem ok_56565 :
    enumTryVal 7 10 2 [5, 6, 5, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_565675 :
    enumTryVal 7 10 1 [5, 6, 5, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565676 :
    enumTryVal 7 10 1 [5, 6, 5, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565677 :
    enumTryVal 7 10 1 [5, 6, 5, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565678 :
    enumTryVal 7 10 1 [5, 6, 5, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565679 :
    enumTryVal 7 10 1 [5, 6, 5, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56567 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 5, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_565675 p_565676 p_565677 p_565678 p_565679

theorem ok_56567 :
    enumTryVal 7 10 2 [5, 6, 5, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56567)

private theorem p_565775 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565776 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565777 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565778 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565779 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56577 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 5, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_565775 p_565776 p_565777 p_565778 p_565779

theorem ok_56577 :
    enumTryVal 7 10 2 [5, 6, 5, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56577)

private theorem p_566755 :
    enumTryVal 7 10 1 [5, 6, 6, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566756 :
    enumTryVal 7 10 1 [5, 6, 6, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5667575 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 5, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667576 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 5, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667577 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 5, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667578 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667579 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566757 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_5667575 p_5667576 p_5667577 p_5667578 p_5667579

private theorem p_566758 :
    enumTryVal 7 10 1 [5, 6, 6, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566759 :
    enumTryVal 7 10 1 [5, 6, 6, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56675 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_566755 p_566756 (enumTryVal_of_cont aux_566757) p_566758 p_566759

theorem ok_56675 :
    enumTryVal 7 10 2 [5, 6, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56675)

private theorem p_567595 :
    enumTryVal 7 10 1 [5, 6, 7, 5, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567596 :
    enumTryVal 7 10 1 [5, 6, 7, 5, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567597 :
    enumTryVal 7 10 1 [5, 6, 7, 5, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567598 :
    enumTryVal 7 10 1 [5, 6, 7, 5, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567599 :
    enumTryVal 7 10 1 [5, 6, 7, 5, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56759 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_567595 p_567596 p_567597 p_567598 p_567599

theorem ok_56759 :
    enumTryVal 7 10 2 [5, 6, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56759)

private theorem p_5855 :
    enumTryVal 7 10 3 [5, 8, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_5856 :
    enumTryVal 7 10 3 [5, 8, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_5857 :
    enumTryVal 7 10 3 [5, 8, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_58585 :
    enumTryVal 7 10 2 [5, 8, 5, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58586 :
    enumTryVal 7 10 2 [5, 8, 5, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58587 :
    enumTryVal 7 10 2 [5, 8, 5, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58588 :
    enumTryVal 7 10 2 [5, 8, 5, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58589 :
    enumTryVal 7 10 2 [5, 8, 5, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5858 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 8, 5, 8] 0 = true :=
  enumDegDPAux_of_vals p_58585 p_58586 p_58587 p_58588 p_58589

private theorem p_5859 :
    enumTryVal 7 10 3 [5, 8, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem aux_585 :
    enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_5855 p_5856 p_5857 (enumTryVal_of_cont aux_5858) p_5859

theorem ok_585 :
    enumTryVal 7 10 4 [5, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true :=
  (enumTryVal_of_cont aux_585)

private theorem p_58895 :
    enumTryVal 7 10 2 [5, 8, 8, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58896 :
    enumTryVal 7 10 2 [5, 8, 8, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58897 :
    enumTryVal 7 10 2 [5, 8, 8, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58898 :
    enumTryVal 7 10 2 [5, 8, 8, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58899 :
    enumTryVal 7 10 2 [5, 8, 8, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5889 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 8, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_58895 p_58896 p_58897 p_58898 p_58899

theorem ok_5889 :
    enumTryVal 7 10 3 [5, 8, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5889)

private theorem p_666665 :
    enumTryVal 7 10 1 [6, 6, 6, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_6666665 :
    enumTryVal 7 10 0 [6, 6, 6, 6, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6666666 :
    enumTryVal 7 10 0 [6, 6, 6, 6, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6666667 :
    enumTryVal 7 10 0 [6, 6, 6, 6, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6666668 :
    enumTryVal 7 10 0 [6, 6, 6, 6, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6666669 :
    enumTryVal 7 10 0 [6, 6, 6, 6, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_666666 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [6, 6, 6, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_6666665 p_6666666 p_6666667 p_6666668 p_6666669

private theorem p_6666675 :
    enumTryVal 7 10 0 [6, 6, 6, 6, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6666676 :
    enumTryVal 7 10 0 [6, 6, 6, 6, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6666677 :
    enumTryVal 7 10 0 [6, 6, 6, 6, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6666678 :
    enumTryVal 7 10 0 [6, 6, 6, 6, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6666679 :
    enumTryVal 7 10 0 [6, 6, 6, 6, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_666667 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [6, 6, 6, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_6666675 p_6666676 p_6666677 p_6666678 p_6666679

private theorem p_666668 :
    enumTryVal 7 10 1 [6, 6, 6, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666669 :
    enumTryVal 7 10 1 [6, 6, 6, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_66666 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [6, 6, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_666665 (enumTryVal_of_cont aux_666666) (enumTryVal_of_cont aux_666667) p_666668 p_666669

theorem ok_66666 :
    enumTryVal 7 10 2 [6, 6, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_66666)

private theorem p_66695 :
    enumTryVal 7 10 2 [6, 6, 6, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66696 :
    enumTryVal 7 10 2 [6, 6, 6, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66697 :
    enumTryVal 7 10 2 [6, 6, 6, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66698 :
    enumTryVal 7 10 2 [6, 6, 6, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66699 :
    enumTryVal 7 10 2 [6, 6, 6, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_6669 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 6, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_66695 p_66696 p_66697 p_66698 p_66699

theorem ok_6669 :
    enumTryVal 7 10 3 [6, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_6669)

private theorem p_695 :
    enumTryVal 7 10 4 [6, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by
  decide +kernel

private theorem p_696 :
    enumTryVal 7 10 4 [6, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by
  decide +kernel

private theorem p_697 :
    enumTryVal 7 10 4 [6, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by
  decide +kernel

private theorem p_698 :
    enumTryVal 7 10 4 [6, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by
  decide +kernel

private theorem p_699 :
    enumTryVal 7 10 4 [6, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by
  decide +kernel

private theorem aux_69 :
    enumDegDPAux 7 outR inBClq embReqs 10 5 [6, 9] 0 = true :=
  enumDegDPAux_of_vals p_695 p_696 p_697 p_698 p_699

theorem ok_69 :
    enumTryVal 7 10 5 [6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 5) = true :=
  (enumTryVal_of_cont aux_69)

end H9D07
