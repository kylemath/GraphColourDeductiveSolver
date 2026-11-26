import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

private theorem p_557665 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5576665 :
    enumTryVal 7 10 0 [5, 5, 7, 6, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5576666 :
    enumTryVal 7 10 0 [5, 5, 7, 6, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5576667 :
    enumTryVal 7 10 0 [5, 5, 7, 6, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5576668 :
    enumTryVal 7 10 0 [5, 5, 7, 6, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5576669 :
    enumTryVal 7 10 0 [5, 5, 7, 6, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_557666 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 5, 7, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5576665 p_5576666 p_5576667 p_5576668 p_5576669

private theorem p_5576675 :
    enumTryVal 7 10 0 [5, 5, 7, 6, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5576676 :
    enumTryVal 7 10 0 [5, 5, 7, 6, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5576677 :
    enumTryVal 7 10 0 [5, 5, 7, 6, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5576678 :
    enumTryVal 7 10 0 [5, 5, 7, 6, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5576679 :
    enumTryVal 7 10 0 [5, 5, 7, 6, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_557667 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 5, 7, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5576675 p_5576676 p_5576677 p_5576678 p_5576679

private theorem p_557668 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557669 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55766 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_557665 (enumTryVal_of_cont aux_557666) (enumTryVal_of_cont aux_557667) p_557668 p_557669

theorem ok_55766 :
    enumTryVal 7 10 2 [5, 5, 7, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55766)

private theorem p_565785 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565786 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565787 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565788 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565789 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56578 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 5, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_565785 p_565786 p_565787 p_565788 p_565789

theorem ok_56578 :
    enumTryVal 7 10 2 [5, 6, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56578)

private theorem p_566975 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566976 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566977 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566978 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566979 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56697 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_566975 p_566976 p_566977 p_566978 p_566979

theorem ok_56697 :
    enumTryVal 7 10 2 [5, 6, 6, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56697)

private theorem p_566985 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566986 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566987 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566988 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566989 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56698 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_566985 p_566986 p_566987 p_566988 p_566989

theorem ok_56698 :
    enumTryVal 7 10 2 [5, 6, 6, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56698)

private theorem p_56855 :
    enumTryVal 7 10 2 [5, 6, 8, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56856 :
    enumTryVal 7 10 2 [5, 6, 8, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_568575 :
    enumTryVal 7 10 1 [5, 6, 8, 5, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_568576 :
    enumTryVal 7 10 1 [5, 6, 8, 5, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_568577 :
    enumTryVal 7 10 1 [5, 6, 8, 5, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_568578 :
    enumTryVal 7 10 1 [5, 6, 8, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_568579 :
    enumTryVal 7 10 1 [5, 6, 8, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56857 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 8, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_568575 p_568576 p_568577 p_568578 p_568579

private theorem p_56858 :
    enumTryVal 7 10 2 [5, 6, 8, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56859 :
    enumTryVal 7 10 2 [5, 6, 8, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5685 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_56855 p_56856 (enumTryVal_of_cont aux_56857) p_56858 p_56859

theorem ok_5685 :
    enumTryVal 7 10 3 [5, 6, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5685)

private theorem p_56885 :
    enumTryVal 7 10 2 [5, 6, 8, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56886 :
    enumTryVal 7 10 2 [5, 6, 8, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56887 :
    enumTryVal 7 10 2 [5, 6, 8, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56888 :
    enumTryVal 7 10 2 [5, 6, 8, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56889 :
    enumTryVal 7 10 2 [5, 6, 8, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5688 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_56885 p_56886 p_56887 p_56888 p_56889

theorem ok_5688 :
    enumTryVal 7 10 3 [5, 6, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5688)

theorem ok_5759 :
    enumTryVal 7 10 3 [5, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_57765 :
    enumTryVal 7 10 2 [5, 7, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_577665 :
    enumTryVal 7 10 1 [5, 7, 7, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5776665 :
    enumTryVal 7 10 0 [5, 7, 7, 6, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5776666 :
    enumTryVal 7 10 0 [5, 7, 7, 6, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5776667 :
    enumTryVal 7 10 0 [5, 7, 7, 6, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5776668 :
    enumTryVal 7 10 0 [5, 7, 7, 6, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5776669 :
    enumTryVal 7 10 0 [5, 7, 7, 6, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_577666 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 7, 7, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5776665 p_5776666 p_5776667 p_5776668 p_5776669

private theorem p_5776675 :
    enumTryVal 7 10 0 [5, 7, 7, 6, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5776676 :
    enumTryVal 7 10 0 [5, 7, 7, 6, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5776677 :
    enumTryVal 7 10 0 [5, 7, 7, 6, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5776678 :
    enumTryVal 7 10 0 [5, 7, 7, 6, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5776679 :
    enumTryVal 7 10 0 [5, 7, 7, 6, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_577667 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 7, 7, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5776675 p_5776676 p_5776677 p_5776678 p_5776679

private theorem p_577668 :
    enumTryVal 7 10 1 [5, 7, 7, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_577669 :
    enumTryVal 7 10 1 [5, 7, 7, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57766 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_577665 (enumTryVal_of_cont aux_577666) (enumTryVal_of_cont aux_577667) p_577668 p_577669

private theorem p_57767 :
    enumTryVal 7 10 2 [5, 7, 7, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57768 :
    enumTryVal 7 10 2 [5, 7, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57769 :
    enumTryVal 7 10 2 [5, 7, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5776 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_57765 (enumTryVal_of_cont aux_57766) p_57767 p_57768 p_57769

theorem ok_5776 :
    enumTryVal 7 10 3 [5, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5776)

theorem ok_66669 :
    enumTryVal 7 10 2 [6, 6, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67865 :
    enumTryVal 7 10 2 [6, 7, 8, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67866 :
    enumTryVal 7 10 2 [6, 7, 8, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67867 :
    enumTryVal 7 10 2 [6, 7, 8, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67868 :
    enumTryVal 7 10 2 [6, 7, 8, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67869 :
    enumTryVal 7 10 2 [6, 7, 8, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_6786 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 7, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_67865 p_67866 p_67867 p_67868 p_67869

theorem ok_6786 :
    enumTryVal 7 10 3 [6, 7, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_6786)

private theorem p_6885 :
    enumTryVal 7 10 3 [6, 8, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6886 :
    enumTryVal 7 10 3 [6, 8, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6887 :
    enumTryVal 7 10 3 [6, 8, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6888 :
    enumTryVal 7 10 3 [6, 8, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6889 :
    enumTryVal 7 10 3 [6, 8, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem aux_688 :
    enumDegDPAux 7 outR inBClq embReqs 10 4 [6, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_6885 p_6886 p_6887 p_6888 p_6889

theorem ok_688 :
    enumTryVal 7 10 4 [6, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true :=
  (enumTryVal_of_cont aux_688)

end H9D07
