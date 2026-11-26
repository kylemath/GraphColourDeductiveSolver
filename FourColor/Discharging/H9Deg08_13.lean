import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5555695 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555696 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555697 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555698 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555699 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555569 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 5, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_5555695 p_5555696 p_5555697 p_5555698 p_5555699

theorem ok_555569 :
    enumTryVal 8 20 2 [5, 5, 5, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555569)

private theorem p_5557575 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557576 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557577 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557578 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557579 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555757 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_5557575 p_5557576 p_5557577 p_5557578 p_5557579

theorem ok_555757 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555757)

private theorem p_5565765 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_55657665 :
    enumTryVal 8 20 0 [5, 5, 6, 5, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55657666 :
    enumTryVal 8 20 0 [5, 5, 6, 5, 7, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55657667 :
    enumTryVal 8 20 0 [5, 5, 6, 5, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55657668 :
    enumTryVal 8 20 0 [5, 5, 6, 5, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55657669 :
    enumTryVal 8 20 0 [5, 5, 6, 5, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5565766 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 5, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_55657665 p_55657666 p_55657667 p_55657668 p_55657669

private theorem p_5565767 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565768 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565769 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556576 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_5565765 (enumTryVal_of_cont aux_5565766) p_5565767 p_5565768 p_5565769

theorem ok_556576 :
    enumTryVal 8 20 2 [5, 5, 6, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556576)

private theorem p_5566955 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566956 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566957 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566958 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566959 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556695 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_5566955 p_5566956 p_5566957 p_5566958 p_5566959

private theorem p_5566965 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566966 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566967 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566968 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566969 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556696 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_5566965 p_5566966 p_5566967 p_5566968 p_5566969

private theorem p_5566975 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566976 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566977 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566978 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566979 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556697 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_5566975 p_5566976 p_5566977 p_5566978 p_5566979

private theorem p_5566985 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566986 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566987 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566988 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566989 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556698 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_5566985 p_5566986 p_5566987 p_5566988 p_5566989

private theorem p_5566995 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566996 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566997 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566998 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566999 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 9, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556699 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_5566995 p_5566996 p_5566997 p_5566998 p_5566999

private theorem aux_55669 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 6, 9] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_556695) (enumTryVal_of_cont aux_556696) (enumTryVal_of_cont aux_556697) (enumTryVal_of_cont aux_556698) (enumTryVal_of_cont aux_556699)

theorem ok_55669 :
    enumTryVal 8 20 3 [5, 5, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55669)

private theorem p_55676755 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55676756 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55676757 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55676758 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55676759 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5567675 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 7, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_55676755 p_55676756 p_55676757 p_55676758 p_55676759

private theorem p_5567676 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567677 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567678 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567679 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556767 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5567675) p_5567676 p_5567677 p_5567678 p_5567679

theorem ok_556767 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556767)

private theorem p_556895 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556896 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556897 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556898 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556899 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55689 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_556895 p_556896 p_556897 p_556898 p_556899

theorem ok_55689 :
    enumTryVal 8 20 3 [5, 5, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55689)

private theorem p_556955 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5569565 :
    enumTryVal 8 20 1 [5, 5, 6, 9, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5569566 :
    enumTryVal 8 20 1 [5, 5, 6, 9, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5569567 :
    enumTryVal 8 20 1 [5, 5, 6, 9, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5569568 :
    enumTryVal 8 20 1 [5, 5, 6, 9, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5569569 :
    enumTryVal 8 20 1 [5, 5, 6, 9, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556956 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 9, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_5569565 p_5569566 p_5569567 p_5569568 p_5569569

private theorem p_556957 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556958 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556959 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55695 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_556955 (enumTryVal_of_cont aux_556956) p_556957 p_556958 p_556959

theorem ok_55695 :
    enumTryVal 8 20 3 [5, 5, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55695)

private theorem p_557795 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557796 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557797 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557798 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557799 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55779 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_557795 p_557796 p_557797 p_557798 p_557799

theorem ok_55779 :
    enumTryVal 8 20 3 [5, 5, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55779)

private theorem p_557875 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557876 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557877 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557878 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557879 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55787 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_557875 p_557876 p_557877 p_557878 p_557879

theorem ok_55787 :
    enumTryVal 8 20 3 [5, 5, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55787)

private theorem p_56955 :
    enumTryVal 8 20 3 [5, 6, 9, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_56956 :
    enumTryVal 8 20 3 [5, 6, 9, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_569575 :
    enumTryVal 8 20 2 [5, 6, 9, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569576 :
    enumTryVal 8 20 2 [5, 6, 9, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569577 :
    enumTryVal 8 20 2 [5, 6, 9, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569578 :
    enumTryVal 8 20 2 [5, 6, 9, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569579 :
    enumTryVal 8 20 2 [5, 6, 9, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56957 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_569575 p_569576 p_569577 p_569578 p_569579

private theorem p_569585 :
    enumTryVal 8 20 2 [5, 6, 9, 5, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569586 :
    enumTryVal 8 20 2 [5, 6, 9, 5, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569587 :
    enumTryVal 8 20 2 [5, 6, 9, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569588 :
    enumTryVal 8 20 2 [5, 6, 9, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569589 :
    enumTryVal 8 20 2 [5, 6, 9, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56958 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 5, 8] 0 = true :=
  enumDegDPAux_of_vals p_569585 p_569586 p_569587 p_569588 p_569589

private theorem p_569595 :
    enumTryVal 8 20 2 [5, 6, 9, 5, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569596 :
    enumTryVal 8 20 2 [5, 6, 9, 5, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569597 :
    enumTryVal 8 20 2 [5, 6, 9, 5, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569598 :
    enumTryVal 8 20 2 [5, 6, 9, 5, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569599 :
    enumTryVal 8 20 2 [5, 6, 9, 5, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56959 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_569595 p_569596 p_569597 p_569598 p_569599

private theorem aux_5695 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_56955 p_56956 (enumTryVal_of_cont aux_56957) (enumTryVal_of_cont aux_56958) (enumTryVal_of_cont aux_56959)

theorem ok_5695 :
    enumTryVal 8 20 4 [5, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5695)

private theorem p_576695 :
    enumTryVal 8 20 2 [5, 7, 6, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576696 :
    enumTryVal 8 20 2 [5, 7, 6, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576697 :
    enumTryVal 8 20 2 [5, 7, 6, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576698 :
    enumTryVal 8 20 2 [5, 7, 6, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576699 :
    enumTryVal 8 20 2 [5, 7, 6, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57669 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 6, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_576695 p_576696 p_576697 p_576698 p_576699

theorem ok_57669 :
    enumTryVal 8 20 3 [5, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_57669)

theorem ok_5885 :
    enumTryVal 8 20 4 [5, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_58895 :
    enumTryVal 8 20 3 [5, 8, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58896 :
    enumTryVal 8 20 3 [5, 8, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58897 :
    enumTryVal 8 20 3 [5, 8, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58898 :
    enumTryVal 8 20 3 [5, 8, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58899 :
    enumTryVal 8 20 3 [5, 8, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5889 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 8, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_58895 p_58896 p_58897 p_58898 p_58899

theorem ok_5889 :
    enumTryVal 8 20 4 [5, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5889)

private theorem p_67865 :
    enumTryVal 8 20 3 [6, 7, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67866 :
    enumTryVal 8 20 3 [6, 7, 8, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67867 :
    enumTryVal 8 20 3 [6, 7, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67868 :
    enumTryVal 8 20 3 [6, 7, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67869 :
    enumTryVal 8 20 3 [6, 7, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6786 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 7, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_67865 p_67866 p_67867 p_67868 p_67869

theorem ok_6786 :
    enumTryVal 8 20 4 [6, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6786)

end H9D08
