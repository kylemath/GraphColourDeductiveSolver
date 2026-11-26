import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_555555 :
    enumTryVal 8 20 2 [5, 5, 5, 5, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5555565 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555566 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555567 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555568 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555569 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555556 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 5, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_5555565 p_5555566 p_5555567 p_5555568 p_5555569

private theorem p_555557 :
    enumTryVal 8 20 2 [5, 5, 5, 5, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555558 :
    enumTryVal 8 20 2 [5, 5, 5, 5, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555559 :
    enumTryVal 8 20 2 [5, 5, 5, 5, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55555 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 5, 5] 0 = true :=
  enumDegDPAux_of_vals p_555555 (enumTryVal_of_cont aux_555556) p_555557 p_555558 p_555559

theorem ok_55555 :
    enumTryVal 8 20 3 [5, 5, 5, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55555)

private theorem p_5555685 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555686 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555687 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555688 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555689 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555568 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 5, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_5555685 p_5555686 p_5555687 p_5555688 p_5555689

theorem ok_555568 :
    enumTryVal 8 20 2 [5, 5, 5, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555568)

private theorem p_5555775 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555776 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555777 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555778 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555779 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555577 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 5, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_5555775 p_5555776 p_5555777 p_5555778 p_5555779

theorem ok_555577 :
    enumTryVal 8 20 2 [5, 5, 5, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555577)

private theorem p_5566855 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566856 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566857 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566858 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566859 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556685 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_5566855 p_5566856 p_5566857 p_5566858 p_5566859

private theorem p_5566865 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566866 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566867 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566868 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566869 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556686 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_5566865 p_5566866 p_5566867 p_5566868 p_5566869

private theorem p_5566875 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566876 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566877 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566878 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566879 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556687 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_5566875 p_5566876 p_5566877 p_5566878 p_5566879

private theorem p_5566885 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566886 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566887 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566888 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566889 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556688 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_5566885 p_5566886 p_5566887 p_5566888 p_5566889

private theorem p_5566895 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566896 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566897 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566898 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566899 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556689 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_5566895 p_5566896 p_5566897 p_5566898 p_5566899

private theorem aux_55668 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 6, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_556685) (enumTryVal_of_cont aux_556686) (enumTryVal_of_cont aux_556687) (enumTryVal_of_cont aux_556688) (enumTryVal_of_cont aux_556689)

theorem ok_55668 :
    enumTryVal 8 20 3 [5, 5, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55668)

private theorem p_556995 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556996 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556997 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556998 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556999 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55699 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_556995 p_556996 p_556997 p_556998 p_556999

theorem ok_55699 :
    enumTryVal 8 20 3 [5, 5, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55699)

private theorem p_55965 :
    enumTryVal 8 20 3 [5, 5, 9, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55966 :
    enumTryVal 8 20 3 [5, 5, 9, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55967 :
    enumTryVal 8 20 3 [5, 5, 9, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55968 :
    enumTryVal 8 20 3 [5, 5, 9, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55969 :
    enumTryVal 8 20 3 [5, 5, 9, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5596 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_55965 p_55966 p_55967 p_55968 p_55969

theorem ok_5596 :
    enumTryVal 8 20 4 [5, 5, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5596)

theorem ok_565678 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_56676755 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676756 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676757 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676758 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676759 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5667675 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 7, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_56676755 p_56676756 p_56676757 p_56676758 p_56676759

private theorem p_56676765 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676766 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676767 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676768 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676769 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5667676 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 7, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_56676765 p_56676766 p_56676767 p_56676768 p_56676769

private theorem p_5667677 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5667678 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5667679 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566767 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5667675) (enumTryVal_of_cont aux_5667676) p_5667677 p_5667678 p_5667679

theorem ok_566767 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_566767)

private theorem p_575795 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_575796 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_575797 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_575798 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_575799 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57579 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 5, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_575795 p_575796 p_575797 p_575798 p_575799

theorem ok_57579 :
    enumTryVal 8 20 3 [5, 7, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_57579)

private theorem p_5766675 :
    enumTryVal 8 20 1 [5, 7, 6, 6, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_57666765 :
    enumTryVal 8 20 0 [5, 7, 6, 6, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57666766 :
    enumTryVal 8 20 0 [5, 7, 6, 6, 6, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57666767 :
    enumTryVal 8 20 0 [5, 7, 6, 6, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57666768 :
    enumTryVal 8 20 0 [5, 7, 6, 6, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57666769 :
    enumTryVal 8 20 0 [5, 7, 6, 6, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5766676 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 7, 6, 6, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_57666765 p_57666766 p_57666767 p_57666768 p_57666769

private theorem p_5766677 :
    enumTryVal 8 20 1 [5, 7, 6, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5766678 :
    enumTryVal 8 20 1 [5, 7, 6, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5766679 :
    enumTryVal 8 20 1 [5, 7, 6, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_576667 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 7, 6, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5766675 (enumTryVal_of_cont aux_5766676) p_5766677 p_5766678 p_5766679

theorem ok_576667 :
    enumTryVal 8 20 2 [5, 7, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_576667)

private theorem p_66685 :
    enumTryVal 8 20 3 [6, 6, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66686 :
    enumTryVal 8 20 3 [6, 6, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66687 :
    enumTryVal 8 20 3 [6, 6, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66688 :
    enumTryVal 8 20 3 [6, 6, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66689 :
    enumTryVal 8 20 3 [6, 6, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6668 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 6, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_66685 p_66686 p_66687 p_66688 p_66689

theorem ok_6668 :
    enumTryVal 8 20 4 [6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6668)

private theorem p_66885 :
    enumTryVal 8 20 3 [6, 6, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66886 :
    enumTryVal 8 20 3 [6, 6, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66887 :
    enumTryVal 8 20 3 [6, 6, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66888 :
    enumTryVal 8 20 3 [6, 6, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66889 :
    enumTryVal 8 20 3 [6, 6, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6688 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 6, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_66885 p_66886 p_66887 p_66888 p_66889

theorem ok_6688 :
    enumTryVal 8 20 4 [6, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6688)

private theorem p_67975 :
    enumTryVal 8 20 3 [6, 7, 9, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67976 :
    enumTryVal 8 20 3 [6, 7, 9, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67977 :
    enumTryVal 8 20 3 [6, 7, 9, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67978 :
    enumTryVal 8 20 3 [6, 7, 9, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67979 :
    enumTryVal 8 20 3 [6, 7, 9, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6797 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 7, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_67975 p_67976 p_67977 p_67978 p_67979

theorem ok_6797 :
    enumTryVal 8 20 4 [6, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6797)

private theorem p_695 :
    enumTryVal 8 20 5 [6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true := by
  decide +kernel

private theorem p_696 :
    enumTryVal 8 20 5 [6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true := by
  decide +kernel

private theorem p_6975 :
    enumTryVal 8 20 4 [6, 9, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_6976 :
    enumTryVal 8 20 4 [6, 9, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_6977 :
    enumTryVal 8 20 4 [6, 9, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_6978 :
    enumTryVal 8 20 4 [6, 9, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_6979 :
    enumTryVal 8 20 4 [6, 9, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem aux_697 :
    enumDegDPAux 8 outR inBClq embReqs 20 5 [6, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_6975 p_6976 p_6977 p_6978 p_6979

private theorem p_6985 :
    enumTryVal 8 20 4 [6, 9, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_6986 :
    enumTryVal 8 20 4 [6, 9, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_6987 :
    enumTryVal 8 20 4 [6, 9, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_6988 :
    enumTryVal 8 20 4 [6, 9, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_6989 :
    enumTryVal 8 20 4 [6, 9, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem aux_698 :
    enumDegDPAux 8 outR inBClq embReqs 20 5 [6, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_6985 p_6986 p_6987 p_6988 p_6989

private theorem p_699 :
    enumTryVal 8 20 5 [6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true := by
  decide +kernel

private theorem aux_69 :
    enumDegDPAux 8 outR inBClq embReqs 20 6 [6, 9] 0 = true :=
  enumDegDPAux_of_vals p_695 p_696 (enumTryVal_of_cont aux_697) (enumTryVal_of_cont aux_698) p_699

theorem ok_69 :
    enumTryVal 8 20 6 [6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 6) = true :=
  (enumTryVal_of_cont aux_69)

end H9D08
