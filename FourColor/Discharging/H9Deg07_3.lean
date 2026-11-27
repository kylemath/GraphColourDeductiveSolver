import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

private theorem p_556855 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556856 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556857 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556858 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556859 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55685 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_556855 p_556856 p_556857 p_556858 p_556859

private theorem p_556865 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556866 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556867 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556868 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556869 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55686 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_556865 p_556866 p_556867 p_556868 p_556869

private theorem p_556875 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556876 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556877 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556878 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556879 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55687 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_556875 p_556876 p_556877 p_556878 p_556879

private theorem p_556885 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556886 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556887 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556888 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556889 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55688 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_556885 p_556886 p_556887 p_556888 p_556889

private theorem p_556895 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556896 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556897 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556898 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556899 :
    enumTryVal 7 10 1 [5, 5, 6, 8, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55689 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_556895 p_556896 p_556897 p_556898 p_556899

private theorem aux_5568 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 6, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55685) (enumTryVal_of_cont aux_55686) (enumTryVal_of_cont aux_55687) (enumTryVal_of_cont aux_55688) (enumTryVal_of_cont aux_55689)

theorem ok_5568 :
    enumTryVal 7 10 3 [5, 5, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5568)

private theorem p_557555 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557556 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557557 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557558 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557559 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55755 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 7, 5, 5] 0 = true :=
  enumDegDPAux_of_vals p_557555 p_557556 p_557557 p_557558 p_557559

theorem ok_55755 :
    enumTryVal 7 10 2 [5, 5, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55755)

private theorem p_557575 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557576 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557577 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557578 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557579 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55757 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_557575 p_557576 p_557577 p_557578 p_557579

theorem ok_55757 :
    enumTryVal 7 10 2 [5, 5, 7, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55757)

private theorem p_565685 :
    enumTryVal 7 10 1 [5, 6, 5, 6, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565686 :
    enumTryVal 7 10 1 [5, 6, 5, 6, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565687 :
    enumTryVal 7 10 1 [5, 6, 5, 6, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565688 :
    enumTryVal 7 10 1 [5, 6, 5, 6, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565689 :
    enumTryVal 7 10 1 [5, 6, 5, 6, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56568 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 5, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_565685 p_565686 p_565687 p_565688 p_565689

theorem ok_56568 :
    enumTryVal 7 10 2 [5, 6, 5, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56568)

private theorem p_566685 :
    enumTryVal 7 10 1 [5, 6, 6, 6, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5666865 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 8, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666866 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 8, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666867 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 8, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666868 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 8, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666869 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 8, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566686 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 6, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_5666865 p_5666866 p_5666867 p_5666868 p_5666869

private theorem p_5666875 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 8, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666876 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 8, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666877 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 8, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666878 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 8, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666879 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 8, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566687 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 6, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_5666875 p_5666876 p_5666877 p_5666878 p_5666879

private theorem p_566688 :
    enumTryVal 7 10 1 [5, 6, 6, 6, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566689 :
    enumTryVal 7 10 1 [5, 6, 6, 6, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56668 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_566685 (enumTryVal_of_cont aux_566686) (enumTryVal_of_cont aux_566687) p_566688 p_566689

theorem ok_56668 :
    enumTryVal 7 10 2 [5, 6, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56668)

private theorem p_566865 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5668665 :
    enumTryVal 7 10 0 [5, 6, 6, 8, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5668666 :
    enumTryVal 7 10 0 [5, 6, 6, 8, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5668667 :
    enumTryVal 7 10 0 [5, 6, 6, 8, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5668668 :
    enumTryVal 7 10 0 [5, 6, 6, 8, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5668669 :
    enumTryVal 7 10 0 [5, 6, 6, 8, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566866 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 8, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5668665 p_5668666 p_5668667 p_5668668 p_5668669

private theorem p_566867 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566868 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566869 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56686 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_566865 (enumTryVal_of_cont aux_566866) p_566867 p_566868 p_566869

theorem ok_56686 :
    enumTryVal 7 10 2 [5, 6, 6, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56686)

private theorem p_56975 :
    enumTryVal 7 10 2 [5, 6, 9, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56976 :
    enumTryVal 7 10 2 [5, 6, 9, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56977 :
    enumTryVal 7 10 2 [5, 6, 9, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56978 :
    enumTryVal 7 10 2 [5, 6, 9, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56979 :
    enumTryVal 7 10 2 [5, 6, 9, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5697 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_56975 p_56976 p_56977 p_56978 p_56979

theorem ok_5697 :
    enumTryVal 7 10 3 [5, 6, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5697)

private theorem p_56985 :
    enumTryVal 7 10 2 [5, 6, 9, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56986 :
    enumTryVal 7 10 2 [5, 6, 9, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56987 :
    enumTryVal 7 10 2 [5, 6, 9, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56988 :
    enumTryVal 7 10 2 [5, 6, 9, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56989 :
    enumTryVal 7 10 2 [5, 6, 9, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5698 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_56985 p_56986 p_56987 p_56988 p_56989

theorem ok_5698 :
    enumTryVal 7 10 3 [5, 6, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5698)

private theorem p_57885 :
    enumTryVal 7 10 2 [5, 7, 8, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57886 :
    enumTryVal 7 10 2 [5, 7, 8, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57887 :
    enumTryVal 7 10 2 [5, 7, 8, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57888 :
    enumTryVal 7 10 2 [5, 7, 8, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57889 :
    enumTryVal 7 10 2 [5, 7, 8, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5788 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_57885 p_57886 p_57887 p_57888 p_57889

theorem ok_5788 :
    enumTryVal 7 10 3 [5, 7, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5788)

private theorem p_58795 :
    enumTryVal 7 10 2 [5, 8, 7, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58796 :
    enumTryVal 7 10 2 [5, 8, 7, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58797 :
    enumTryVal 7 10 2 [5, 8, 7, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58798 :
    enumTryVal 7 10 2 [5, 8, 7, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58799 :
    enumTryVal 7 10 2 [5, 8, 7, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5879 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 8, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_58795 p_58796 p_58797 p_58798 p_58799

theorem ok_5879 :
    enumTryVal 7 10 3 [5, 8, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5879)

theorem ok_595 :
    enumTryVal 7 10 4 [5, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by
  decide +kernel

private theorem p_6695 :
    enumTryVal 7 10 3 [6, 6, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6696 :
    enumTryVal 7 10 3 [6, 6, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6697 :
    enumTryVal 7 10 3 [6, 6, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6698 :
    enumTryVal 7 10 3 [6, 6, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6699 :
    enumTryVal 7 10 3 [6, 6, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem aux_669 :
    enumDegDPAux 7 outR inBClq embReqs 10 4 [6, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_6695 p_6696 p_6697 p_6698 p_6699

theorem ok_669 :
    enumTryVal 7 10 4 [6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true :=
  (enumTryVal_of_cont aux_669)

end H9D07
