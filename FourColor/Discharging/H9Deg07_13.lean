import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

private theorem p_555655 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555656 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555657 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555658 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555659 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55565 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 5, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_555655 p_555656 p_555657 p_555658 p_555659

theorem ok_55565 :
    enumTryVal 7 10 2 [5, 5, 5, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55565)

private theorem p_555685 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555686 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555687 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555688 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555689 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55568 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 5, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_555685 p_555686 p_555687 p_555688 p_555689

theorem ok_55568 :
    enumTryVal 7 10 2 [5, 5, 5, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55568)

theorem ok_55778 :
    enumTryVal 7 10 2 [5, 5, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_565665 :
    enumTryVal 7 10 1 [5, 6, 5, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565666 :
    enumTryVal 7 10 1 [5, 6, 5, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5656675 :
    enumTryVal 7 10 0 [5, 6, 5, 6, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5656676 :
    enumTryVal 7 10 0 [5, 6, 5, 6, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5656677 :
    enumTryVal 7 10 0 [5, 6, 5, 6, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5656678 :
    enumTryVal 7 10 0 [5, 6, 5, 6, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5656679 :
    enumTryVal 7 10 0 [5, 6, 5, 6, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_565667 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 5, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5656675 p_5656676 p_5656677 p_5656678 p_5656679

private theorem p_565668 :
    enumTryVal 7 10 1 [5, 6, 5, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565669 :
    enumTryVal 7 10 1 [5, 6, 5, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56566 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 5, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_565665 p_565666 (enumTryVal_of_cont aux_565667) p_565668 p_565669

theorem ok_56566 :
    enumTryVal 7 10 2 [5, 6, 5, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56566)

private theorem p_566785 :
    enumTryVal 7 10 1 [5, 6, 6, 7, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566786 :
    enumTryVal 7 10 1 [5, 6, 6, 7, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566787 :
    enumTryVal 7 10 1 [5, 6, 6, 7, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566788 :
    enumTryVal 7 10 1 [5, 6, 6, 7, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566789 :
    enumTryVal 7 10 1 [5, 6, 6, 7, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56678 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_566785 p_566786 p_566787 p_566788 p_566789

theorem ok_56678 :
    enumTryVal 7 10 2 [5, 6, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56678)

private theorem p_575765 :
    enumTryVal 7 10 1 [5, 7, 5, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5757665 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5757666 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5757667 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5757668 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5757669 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_575766 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 7, 5, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5757665 p_5757666 p_5757667 p_5757668 p_5757669

private theorem p_5757675 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5757676 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5757677 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5757678 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5757679 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_575767 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 7, 5, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5757675 p_5757676 p_5757677 p_5757678 p_5757679

private theorem p_575768 :
    enumTryVal 7 10 1 [5, 7, 5, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_575769 :
    enumTryVal 7 10 1 [5, 7, 5, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57576 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 5, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_575765 (enumTryVal_of_cont aux_575766) (enumTryVal_of_cont aux_575767) p_575768 p_575769

theorem ok_57576 :
    enumTryVal 7 10 2 [5, 7, 5, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_57576)

private theorem p_5985 :
    enumTryVal 7 10 3 [5, 9, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_5986 :
    enumTryVal 7 10 3 [5, 9, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_5987 :
    enumTryVal 7 10 3 [5, 9, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_5988 :
    enumTryVal 7 10 3 [5, 9, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_5989 :
    enumTryVal 7 10 3 [5, 9, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem aux_598 :
    enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_5985 p_5986 p_5987 p_5988 p_5989

theorem ok_598 :
    enumTryVal 7 10 4 [5, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true :=
  (enumTryVal_of_cont aux_598)

private theorem p_666675 :
    enumTryVal 7 10 1 [6, 6, 6, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_6666765 :
    enumTryVal 7 10 0 [6, 6, 6, 6, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6666766 :
    enumTryVal 7 10 0 [6, 6, 6, 6, 7, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6666767 :
    enumTryVal 7 10 0 [6, 6, 6, 6, 7, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6666768 :
    enumTryVal 7 10 0 [6, 6, 6, 6, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6666769 :
    enumTryVal 7 10 0 [6, 6, 6, 6, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_666676 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [6, 6, 6, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_6666765 p_6666766 p_6666767 p_6666768 p_6666769

private theorem p_666677 :
    enumTryVal 7 10 1 [6, 6, 6, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666678 :
    enumTryVal 7 10 1 [6, 6, 6, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666679 :
    enumTryVal 7 10 1 [6, 6, 6, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_66667 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [6, 6, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_666675 (enumTryVal_of_cont aux_666676) p_666677 p_666678 p_666679

theorem ok_66667 :
    enumTryVal 7 10 2 [6, 6, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_66667)

private theorem p_666795 :
    enumTryVal 7 10 1 [6, 6, 6, 7, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666796 :
    enumTryVal 7 10 1 [6, 6, 6, 7, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666797 :
    enumTryVal 7 10 1 [6, 6, 6, 7, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666798 :
    enumTryVal 7 10 1 [6, 6, 6, 7, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666799 :
    enumTryVal 7 10 1 [6, 6, 6, 7, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_66679 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [6, 6, 6, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_666795 p_666796 p_666797 p_666798 p_666799

theorem ok_66679 :
    enumTryVal 7 10 2 [6, 6, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_66679)

private theorem p_667665 :
    enumTryVal 7 10 1 [6, 6, 7, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_667666 :
    enumTryVal 7 10 1 [6, 6, 7, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_6676675 :
    enumTryVal 7 10 0 [6, 6, 7, 6, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6676676 :
    enumTryVal 7 10 0 [6, 6, 7, 6, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6676677 :
    enumTryVal 7 10 0 [6, 6, 7, 6, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6676678 :
    enumTryVal 7 10 0 [6, 6, 7, 6, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6676679 :
    enumTryVal 7 10 0 [6, 6, 7, 6, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_667667 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [6, 6, 7, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_6676675 p_6676676 p_6676677 p_6676678 p_6676679

private theorem p_667668 :
    enumTryVal 7 10 1 [6, 6, 7, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_667669 :
    enumTryVal 7 10 1 [6, 6, 7, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_66766 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [6, 6, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_667665 p_667666 (enumTryVal_of_cont aux_667667) p_667668 p_667669

theorem ok_66766 :
    enumTryVal 7 10 2 [6, 6, 7, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_66766)

end H9D07
