import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

private theorem p_556755 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556756 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5567575 :
    enumTryVal 7 10 0 [5, 5, 6, 7, 5, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5567576 :
    enumTryVal 7 10 0 [5, 5, 6, 7, 5, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5567577 :
    enumTryVal 7 10 0 [5, 5, 6, 7, 5, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5567578 :
    enumTryVal 7 10 0 [5, 5, 6, 7, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5567579 :
    enumTryVal 7 10 0 [5, 5, 6, 7, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_556757 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 5, 6, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_5567575 p_5567576 p_5567577 p_5567578 p_5567579

private theorem p_556758 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556759 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55675 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_556755 p_556756 (enumTryVal_of_cont aux_556757) p_556758 p_556759

theorem ok_55675 :
    enumTryVal 7 10 2 [5, 5, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55675)

private theorem p_565755 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565756 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565757 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565758 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565759 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56575 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 5, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_565755 p_565756 p_565757 p_565758 p_565759

theorem ok_56575 :
    enumTryVal 7 10 2 [5, 6, 5, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56575)

private theorem p_5667755 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667756 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667757 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 7, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667758 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667759 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566775 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 7, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5667755 p_5667756 p_5667757 p_5667758 p_5667759

private theorem p_5667765 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667766 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 7, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667767 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 7, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667768 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667769 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566776 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 7, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_5667765 p_5667766 p_5667767 p_5667768 p_5667769

private theorem p_5667775 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667776 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667777 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667778 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667779 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566777 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 7, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_5667775 p_5667776 p_5667777 p_5667778 p_5667779

private theorem p_566778 :
    enumTryVal 7 10 1 [5, 6, 6, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566779 :
    enumTryVal 7 10 1 [5, 6, 6, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56677 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 7, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_566775) (enumTryVal_of_cont aux_566776) (enumTryVal_of_cont aux_566777) p_566778 p_566779

theorem ok_56677 :
    enumTryVal 7 10 2 [5, 6, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56677)

private theorem p_566875 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566876 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566877 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566878 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566879 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56687 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_566875 p_566876 p_566877 p_566878 p_566879

theorem ok_56687 :
    enumTryVal 7 10 2 [5, 6, 6, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56687)

private theorem p_567695 :
    enumTryVal 7 10 1 [5, 6, 7, 6, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567696 :
    enumTryVal 7 10 1 [5, 6, 7, 6, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567697 :
    enumTryVal 7 10 1 [5, 6, 7, 6, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567698 :
    enumTryVal 7 10 1 [5, 6, 7, 6, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567699 :
    enumTryVal 7 10 1 [5, 6, 7, 6, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56769 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_567695 p_567696 p_567697 p_567698 p_567699

theorem ok_56769 :
    enumTryVal 7 10 2 [5, 6, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56769)

private theorem p_5677655 :
    enumTryVal 7 10 0 [5, 6, 7, 7, 6, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5677656 :
    enumTryVal 7 10 0 [5, 6, 7, 7, 6, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5677657 :
    enumTryVal 7 10 0 [5, 6, 7, 7, 6, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5677658 :
    enumTryVal 7 10 0 [5, 6, 7, 7, 6, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5677659 :
    enumTryVal 7 10 0 [5, 6, 7, 7, 6, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_567765 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 7, 7, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_5677655 p_5677656 p_5677657 p_5677658 p_5677659

private theorem p_5677665 :
    enumTryVal 7 10 0 [5, 6, 7, 7, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5677666 :
    enumTryVal 7 10 0 [5, 6, 7, 7, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5677667 :
    enumTryVal 7 10 0 [5, 6, 7, 7, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5677668 :
    enumTryVal 7 10 0 [5, 6, 7, 7, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5677669 :
    enumTryVal 7 10 0 [5, 6, 7, 7, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_567766 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 7, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5677665 p_5677666 p_5677667 p_5677668 p_5677669

private theorem p_567767 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567768 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567769 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56776 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 7, 6] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_567765) (enumTryVal_of_cont aux_567766) p_567767 p_567768 p_567769

theorem ok_56776 :
    enumTryVal 7 10 2 [5, 6, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56776)

private theorem p_57775 :
    enumTryVal 7 10 2 [5, 7, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57776 :
    enumTryVal 7 10 2 [5, 7, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57777 :
    enumTryVal 7 10 2 [5, 7, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57778 :
    enumTryVal 7 10 2 [5, 7, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57779 :
    enumTryVal 7 10 2 [5, 7, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5777 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_57775 p_57776 p_57777 p_57778 p_57779

theorem ok_5777 :
    enumTryVal 7 10 3 [5, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5777)

private theorem p_57785 :
    enumTryVal 7 10 2 [5, 7, 7, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57786 :
    enumTryVal 7 10 2 [5, 7, 7, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57787 :
    enumTryVal 7 10 2 [5, 7, 7, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57788 :
    enumTryVal 7 10 2 [5, 7, 7, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57789 :
    enumTryVal 7 10 2 [5, 7, 7, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5778 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_57785 p_57786 p_57787 p_57788 p_57789

theorem ok_5778 :
    enumTryVal 7 10 3 [5, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5778)

theorem ok_5795 :
    enumTryVal 7 10 3 [5, 7, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_58695 :
    enumTryVal 7 10 2 [5, 8, 6, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58696 :
    enumTryVal 7 10 2 [5, 8, 6, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58697 :
    enumTryVal 7 10 2 [5, 8, 6, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58698 :
    enumTryVal 7 10 2 [5, 8, 6, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58699 :
    enumTryVal 7 10 2 [5, 8, 6, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5869 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 8, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_58695 p_58696 p_58697 p_58698 p_58699

theorem ok_5869 :
    enumTryVal 7 10 3 [5, 8, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5869)

theorem ok_599 :
    enumTryVal 7 10 4 [5, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by
  decide +kernel

end H9D07
