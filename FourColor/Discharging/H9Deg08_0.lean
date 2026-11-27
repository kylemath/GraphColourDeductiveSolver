import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5567755 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567756 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567757 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567758 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567759 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556775 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 7, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5567755 p_5567756 p_5567757 p_5567758 p_5567759

private theorem p_5567765 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567766 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567767 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567768 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567769 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556776 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 7, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_5567765 p_5567766 p_5567767 p_5567768 p_5567769

private theorem p_556777 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556778 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556779 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55677 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 7, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_556775) (enumTryVal_of_cont aux_556776) p_556777 p_556778 p_556779

theorem ok_55677 :
    enumTryVal 8 20 3 [5, 5, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55677)

private theorem p_556795 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556796 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556797 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556798 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556799 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55679 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_556795 p_556796 p_556797 p_556798 p_556799

theorem ok_55679 :
    enumTryVal 8 20 3 [5, 5, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55679)

private theorem p_55766655 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 6, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55766656 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 6, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55766657 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 6, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55766658 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 6, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55766659 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 6, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5576665 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 7, 6, 6, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_55766655 p_55766656 p_55766657 p_55766658 p_55766659

private theorem p_55766665 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55766666 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 6, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55766667 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55766668 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55766669 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5576666 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 7, 6, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_55766665 p_55766666 p_55766667 p_55766668 p_55766669

private theorem p_5576667 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5576668 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5576669 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557666 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5576665) (enumTryVal_of_cont aux_5576666) p_5576667 p_5576668 p_5576669

theorem ok_557666 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_557666)

private theorem p_557955 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557956 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557957 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557958 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557959 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55795 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_557955 p_557956 p_557957 p_557958 p_557959

private theorem p_557965 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557966 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557967 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557968 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557969 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55796 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_557965 p_557966 p_557967 p_557968 p_557969

private theorem p_557975 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557976 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557977 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557978 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557979 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55797 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_557975 p_557976 p_557977 p_557978 p_557979

private theorem p_557985 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557986 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557987 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557988 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557989 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55798 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_557985 p_557986 p_557987 p_557988 p_557989

private theorem p_557995 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557996 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557997 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557998 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557999 :
    enumTryVal 8 20 2 [5, 5, 7, 9, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55799 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_557995 p_557996 p_557997 p_557998 p_557999

private theorem aux_5579 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 7, 9] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55795) (enumTryVal_of_cont aux_55796) (enumTryVal_of_cont aux_55797) (enumTryVal_of_cont aux_55798) (enumTryVal_of_cont aux_55799)

theorem ok_5579 :
    enumTryVal 8 20 4 [5, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5579)

theorem ok_5598 :
    enumTryVal 8 20 4 [5, 5, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_565655 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5656565 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656566 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656567 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656568 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656569 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_565656 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 5, 6, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_5656565 p_5656566 p_5656567 p_5656568 p_5656569

private theorem p_565657 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565658 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565659 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56565 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 5, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_565655 (enumTryVal_of_cont aux_565656) p_565657 p_565658 p_565659

theorem ok_56565 :
    enumTryVal 8 20 3 [5, 6, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56565)

private theorem p_566785 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566786 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566787 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566788 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566789 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56678 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_566785 p_566786 p_566787 p_566788 p_566789

theorem ok_56678 :
    enumTryVal 8 20 3 [5, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56678)

private theorem p_56757675 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56757676 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56757677 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56757678 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56757679 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5675767 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 7, 5, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_56757675 p_56757676 p_56757677 p_56757678 p_56757679

theorem ok_5675767 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true :=
  (enumTryVal_of_cont aux_5675767)

private theorem p_567875 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567876 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567877 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567878 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567879 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56787 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_567875 p_567876 p_567877 p_567878 p_567879

theorem ok_56787 :
    enumTryVal 8 20 3 [5, 6, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56787)

private theorem p_567995 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567996 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567997 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567998 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567999 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56799 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_567995 p_567996 p_567997 p_567998 p_567999

theorem ok_56799 :
    enumTryVal 8 20 3 [5, 6, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56799)

theorem ok_56965 :
    enumTryVal 8 20 3 [5, 6, 9, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57595 :
    enumTryVal 8 20 3 [5, 7, 5, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57596 :
    enumTryVal 8 20 3 [5, 7, 5, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57597 :
    enumTryVal 8 20 3 [5, 7, 5, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57598 :
    enumTryVal 8 20 3 [5, 7, 5, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57599 :
    enumTryVal 8 20 3 [5, 7, 5, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5759 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_57595 p_57596 p_57597 p_57598 p_57599

theorem ok_5759 :
    enumTryVal 8 20 4 [5, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5759)

private theorem p_5975 :
    enumTryVal 8 20 4 [5, 9, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_59765 :
    enumTryVal 8 20 3 [5, 9, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59766 :
    enumTryVal 8 20 3 [5, 9, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59767 :
    enumTryVal 8 20 3 [5, 9, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59768 :
    enumTryVal 8 20 3 [5, 9, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59769 :
    enumTryVal 8 20 3 [5, 9, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5976 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 9, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_59765 p_59766 p_59767 p_59768 p_59769

private theorem p_59775 :
    enumTryVal 8 20 3 [5, 9, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59776 :
    enumTryVal 8 20 3 [5, 9, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59777 :
    enumTryVal 8 20 3 [5, 9, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59778 :
    enumTryVal 8 20 3 [5, 9, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59779 :
    enumTryVal 8 20 3 [5, 9, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5977 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 9, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_59775 p_59776 p_59777 p_59778 p_59779

private theorem p_59785 :
    enumTryVal 8 20 3 [5, 9, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59786 :
    enumTryVal 8 20 3 [5, 9, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59787 :
    enumTryVal 8 20 3 [5, 9, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59788 :
    enumTryVal 8 20 3 [5, 9, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59789 :
    enumTryVal 8 20 3 [5, 9, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5978 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 9, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_59785 p_59786 p_59787 p_59788 p_59789

private theorem p_5979 :
    enumTryVal 8 20 4 [5, 9, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem aux_597 :
    enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_5975 (enumTryVal_of_cont aux_5976) (enumTryVal_of_cont aux_5977) (enumTryVal_of_cont aux_5978) p_5979

theorem ok_597 :
    enumTryVal 8 20 5 [5, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true :=
  (enumTryVal_of_cont aux_597)

theorem ok_666668 :
    enumTryVal 8 20 2 [6, 6, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

end H9D08
