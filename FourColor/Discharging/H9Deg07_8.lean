import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

private theorem p_555775 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555776 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555777 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555778 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555779 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55577 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 5, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_555775 p_555776 p_555777 p_555778 p_555779

theorem ok_55577 :
    enumTryVal 7 10 2 [5, 5, 5, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55577)

private theorem p_5567755 :
    enumTryVal 7 10 0 [5, 5, 6, 7, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5567756 :
    enumTryVal 7 10 0 [5, 5, 6, 7, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5567757 :
    enumTryVal 7 10 0 [5, 5, 6, 7, 7, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5567758 :
    enumTryVal 7 10 0 [5, 5, 6, 7, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5567759 :
    enumTryVal 7 10 0 [5, 5, 6, 7, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_556775 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 5, 6, 7, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5567755 p_5567756 p_5567757 p_5567758 p_5567759

private theorem p_556776 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556777 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556778 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556779 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55677 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 7, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_556775) p_556776 p_556777 p_556778 p_556779

theorem ok_55677 :
    enumTryVal 7 10 2 [5, 5, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55677)

private theorem p_556955 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556956 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556957 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556958 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556959 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55695 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_556955 p_556956 p_556957 p_556958 p_556959

private theorem p_556965 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556966 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556967 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556968 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556969 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55696 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_556965 p_556966 p_556967 p_556968 p_556969

private theorem p_556975 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556976 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556977 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556978 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556979 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55697 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_556975 p_556976 p_556977 p_556978 p_556979

private theorem p_556985 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556986 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556987 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556988 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556989 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55698 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_556985 p_556986 p_556987 p_556988 p_556989

private theorem p_556995 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556996 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556997 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556998 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556999 :
    enumTryVal 7 10 1 [5, 5, 6, 9, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55699 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_556995 p_556996 p_556997 p_556998 p_556999

private theorem aux_5569 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 6, 9] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55695) (enumTryVal_of_cont aux_55696) (enumTryVal_of_cont aux_55697) (enumTryVal_of_cont aux_55698) (enumTryVal_of_cont aux_55699)

theorem ok_5569 :
    enumTryVal 7 10 3 [5, 5, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5569)

private theorem p_566855 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566856 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5668575 :
    enumTryVal 7 10 0 [5, 6, 6, 8, 5, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5668576 :
    enumTryVal 7 10 0 [5, 6, 6, 8, 5, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5668577 :
    enumTryVal 7 10 0 [5, 6, 6, 8, 5, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5668578 :
    enumTryVal 7 10 0 [5, 6, 6, 8, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5668579 :
    enumTryVal 7 10 0 [5, 6, 6, 8, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566857 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 8, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_5668575 p_5668576 p_5668577 p_5668578 p_5668579

private theorem p_566858 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566859 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56685 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_566855 p_566856 (enumTryVal_of_cont aux_566857) p_566858 p_566859

theorem ok_56685 :
    enumTryVal 7 10 2 [5, 6, 6, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56685)

private theorem p_575855 :
    enumTryVal 7 10 1 [5, 7, 5, 8, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_575856 :
    enumTryVal 7 10 1 [5, 7, 5, 8, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_575857 :
    enumTryVal 7 10 1 [5, 7, 5, 8, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_575858 :
    enumTryVal 7 10 1 [5, 7, 5, 8, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_575859 :
    enumTryVal 7 10 1 [5, 7, 5, 8, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57585 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 5, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_575855 p_575856 p_575857 p_575858 p_575859

private theorem p_57586 :
    enumTryVal 7 10 2 [5, 7, 5, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57587 :
    enumTryVal 7 10 2 [5, 7, 5, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57588 :
    enumTryVal 7 10 2 [5, 7, 5, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57589 :
    enumTryVal 7 10 2 [5, 7, 5, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5758 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 5, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_57585) p_57586 p_57587 p_57588 p_57589

theorem ok_5758 :
    enumTryVal 7 10 3 [5, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5758)

private theorem p_57865 :
    enumTryVal 7 10 2 [5, 7, 8, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_578665 :
    enumTryVal 7 10 1 [5, 7, 8, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_578666 :
    enumTryVal 7 10 1 [5, 7, 8, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_578667 :
    enumTryVal 7 10 1 [5, 7, 8, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_578668 :
    enumTryVal 7 10 1 [5, 7, 8, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_578669 :
    enumTryVal 7 10 1 [5, 7, 8, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57866 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 8, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_578665 p_578666 p_578667 p_578668 p_578669

private theorem p_57867 :
    enumTryVal 7 10 2 [5, 7, 8, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57868 :
    enumTryVal 7 10 2 [5, 7, 8, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57869 :
    enumTryVal 7 10 2 [5, 7, 8, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5786 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_57865 (enumTryVal_of_cont aux_57866) p_57867 p_57868 p_57869

theorem ok_5786 :
    enumTryVal 7 10 3 [5, 7, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5786)

private theorem p_57975 :
    enumTryVal 7 10 2 [5, 7, 9, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57976 :
    enumTryVal 7 10 2 [5, 7, 9, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57977 :
    enumTryVal 7 10 2 [5, 7, 9, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57978 :
    enumTryVal 7 10 2 [5, 7, 9, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57979 :
    enumTryVal 7 10 2 [5, 7, 9, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5797 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_57975 p_57976 p_57977 p_57978 p_57979

theorem ok_5797 :
    enumTryVal 7 10 3 [5, 7, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5797)

private theorem p_57995 :
    enumTryVal 7 10 2 [5, 7, 9, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57996 :
    enumTryVal 7 10 2 [5, 7, 9, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57997 :
    enumTryVal 7 10 2 [5, 7, 9, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57998 :
    enumTryVal 7 10 2 [5, 7, 9, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57999 :
    enumTryVal 7 10 2 [5, 7, 9, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5799 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_57995 p_57996 p_57997 p_57998 p_57999

theorem ok_5799 :
    enumTryVal 7 10 3 [5, 7, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5799)

private theorem p_58775 :
    enumTryVal 7 10 2 [5, 8, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58776 :
    enumTryVal 7 10 2 [5, 8, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58777 :
    enumTryVal 7 10 2 [5, 8, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58778 :
    enumTryVal 7 10 2 [5, 8, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58779 :
    enumTryVal 7 10 2 [5, 8, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5877 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 8, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_58775 p_58776 p_58777 p_58778 p_58779

theorem ok_5877 :
    enumTryVal 7 10 3 [5, 8, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5877)

theorem ok_5887 :
    enumTryVal 7 10 3 [5, 8, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_667675 :
    enumTryVal 7 10 1 [6, 6, 7, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_6676765 :
    enumTryVal 7 10 0 [6, 6, 7, 6, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6676766 :
    enumTryVal 7 10 0 [6, 6, 7, 6, 7, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6676767 :
    enumTryVal 7 10 0 [6, 6, 7, 6, 7, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6676768 :
    enumTryVal 7 10 0 [6, 6, 7, 6, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6676769 :
    enumTryVal 7 10 0 [6, 6, 7, 6, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_667676 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [6, 6, 7, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_6676765 p_6676766 p_6676767 p_6676768 p_6676769

private theorem p_667677 :
    enumTryVal 7 10 1 [6, 6, 7, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_667678 :
    enumTryVal 7 10 1 [6, 6, 7, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_667679 :
    enumTryVal 7 10 1 [6, 6, 7, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_66767 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [6, 6, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_667675 (enumTryVal_of_cont aux_667676) p_667677 p_667678 p_667679

theorem ok_66767 :
    enumTryVal 7 10 2 [6, 6, 7, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_66767)

private theorem p_667685 :
    enumTryVal 7 10 1 [6, 6, 7, 6, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_667686 :
    enumTryVal 7 10 1 [6, 6, 7, 6, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_667687 :
    enumTryVal 7 10 1 [6, 6, 7, 6, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_667688 :
    enumTryVal 7 10 1 [6, 6, 7, 6, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_667689 :
    enumTryVal 7 10 1 [6, 6, 7, 6, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_66768 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [6, 6, 7, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_667685 p_667686 p_667687 p_667688 p_667689

theorem ok_66768 :
    enumTryVal 7 10 2 [6, 6, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_66768)

end H9D07
