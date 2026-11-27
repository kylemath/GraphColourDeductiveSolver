import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5555675 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555676 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555677 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555678 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555679 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555567 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 5, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5555675 p_5555676 p_5555677 p_5555678 p_5555679

theorem ok_555567 :
    enumTryVal 8 20 2 [5, 5, 5, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555567)

theorem ok_565665 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5665855 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665856 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 8, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665857 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 8, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665858 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 8, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665859 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 8, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566585 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 5, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_5665855 p_5665856 p_5665857 p_5665858 p_5665859

private theorem p_566586 :
    enumTryVal 8 20 2 [5, 6, 6, 5, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566587 :
    enumTryVal 8 20 2 [5, 6, 6, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566588 :
    enumTryVal 8 20 2 [5, 6, 6, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566589 :
    enumTryVal 8 20 2 [5, 6, 6, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56658 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 5, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_566585) p_566586 p_566587 p_566588 p_566589

theorem ok_56658 :
    enumTryVal 8 20 3 [5, 6, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56658)

theorem ok_56666667 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

theorem ok_5666768 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666855 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666856 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666857 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666858 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666859 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566685 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_5666855 p_5666856 p_5666857 p_5666858 p_5666859

private theorem p_5666865 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666866 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666867 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666868 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666869 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566686 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_5666865 p_5666866 p_5666867 p_5666868 p_5666869

private theorem p_5666875 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666876 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666877 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666878 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666879 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566687 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_5666875 p_5666876 p_5666877 p_5666878 p_5666879

private theorem p_5666885 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666886 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666887 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666888 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666889 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566688 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_5666885 p_5666886 p_5666887 p_5666888 p_5666889

private theorem p_5666895 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666896 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666897 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666898 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666899 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566689 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_5666895 p_5666896 p_5666897 p_5666898 p_5666899

private theorem aux_56668 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 6, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_566685) (enumTryVal_of_cont aux_566686) (enumTryVal_of_cont aux_566687) (enumTryVal_of_cont aux_566688) (enumTryVal_of_cont aux_566689)

theorem ok_56668 :
    enumTryVal 8 20 3 [5, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56668)

private theorem p_566855 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566856 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566857 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566858 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566859 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56685 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_566855 p_566856 p_566857 p_566858 p_566859

theorem ok_56685 :
    enumTryVal 8 20 3 [5, 6, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56685)

private theorem p_566895 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566896 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566897 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566898 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566899 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56689 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_566895 p_566896 p_566897 p_566898 p_566899

theorem ok_56689 :
    enumTryVal 8 20 3 [5, 6, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56689)

private theorem p_56757665 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56757666 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56757667 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56757668 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56757669 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5675766 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 7, 5, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_56757665 p_56757666 p_56757667 p_56757668 p_56757669

theorem ok_5675766 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true :=
  (enumTryVal_of_cont aux_5675766)

private theorem p_568685 :
    enumTryVal 8 20 2 [5, 6, 8, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568686 :
    enumTryVal 8 20 2 [5, 6, 8, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568687 :
    enumTryVal 8 20 2 [5, 6, 8, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568688 :
    enumTryVal 8 20 2 [5, 6, 8, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568689 :
    enumTryVal 8 20 2 [5, 6, 8, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56868 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_568685 p_568686 p_568687 p_568688 p_568689

theorem ok_56868 :
    enumTryVal 8 20 3 [5, 6, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56868)

private theorem p_569755 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569756 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569757 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569758 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569759 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56975 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_569755 p_569756 p_569757 p_569758 p_569759

theorem ok_56975 :
    enumTryVal 8 20 3 [5, 6, 9, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56975)

private theorem p_569885 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569886 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569887 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569888 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569889 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56988 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_569885 p_569886 p_569887 p_569888 p_569889

theorem ok_56988 :
    enumTryVal 8 20 3 [5, 6, 9, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56988)

private theorem p_569965 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569966 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569967 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569968 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569969 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56996 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_569965 p_569966 p_569967 p_569968 p_569969

theorem ok_56996 :
    enumTryVal 8 20 3 [5, 6, 9, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56996)

private theorem p_66785 :
    enumTryVal 8 20 3 [6, 6, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66786 :
    enumTryVal 8 20 3 [6, 6, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66787 :
    enumTryVal 8 20 3 [6, 6, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66788 :
    enumTryVal 8 20 3 [6, 6, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66789 :
    enumTryVal 8 20 3 [6, 6, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6678 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 6, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_66785 p_66786 p_66787 p_66788 p_66789

theorem ok_6678 :
    enumTryVal 8 20 4 [6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6678)

end H9D08
