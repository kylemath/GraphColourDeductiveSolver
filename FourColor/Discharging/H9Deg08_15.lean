import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5557675 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557676 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557677 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557678 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557679 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555767 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5557675 p_5557676 p_5557677 p_5557678 p_5557679

theorem ok_555767 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555767)

private theorem p_5558555 :
    enumTryVal 8 20 1 [5, 5, 5, 8, 5, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5558556 :
    enumTryVal 8 20 1 [5, 5, 5, 8, 5, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5558557 :
    enumTryVal 8 20 1 [5, 5, 5, 8, 5, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5558558 :
    enumTryVal 8 20 1 [5, 5, 5, 8, 5, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5558559 :
    enumTryVal 8 20 1 [5, 5, 5, 8, 5, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555855 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 8, 5, 5] 0 = true :=
  enumDegDPAux_of_vals p_5558555 p_5558556 p_5558557 p_5558558 p_5558559

private theorem p_5558565 :
    enumTryVal 8 20 1 [5, 5, 5, 8, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5558566 :
    enumTryVal 8 20 1 [5, 5, 5, 8, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5558567 :
    enumTryVal 8 20 1 [5, 5, 5, 8, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5558568 :
    enumTryVal 8 20 1 [5, 5, 5, 8, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5558569 :
    enumTryVal 8 20 1 [5, 5, 5, 8, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555856 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 8, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_5558565 p_5558566 p_5558567 p_5558568 p_5558569

private theorem p_5558575 :
    enumTryVal 8 20 1 [5, 5, 5, 8, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5558576 :
    enumTryVal 8 20 1 [5, 5, 5, 8, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5558577 :
    enumTryVal 8 20 1 [5, 5, 5, 8, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5558578 :
    enumTryVal 8 20 1 [5, 5, 5, 8, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5558579 :
    enumTryVal 8 20 1 [5, 5, 5, 8, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555857 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 8, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_5558575 p_5558576 p_5558577 p_5558578 p_5558579

private theorem p_555858 :
    enumTryVal 8 20 2 [5, 5, 5, 8, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555859 :
    enumTryVal 8 20 2 [5, 5, 5, 8, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55585 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 8, 5] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555855) (enumTryVal_of_cont aux_555856) (enumTryVal_of_cont aux_555857) p_555858 p_555859

private theorem p_555865 :
    enumTryVal 8 20 2 [5, 5, 5, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555866 :
    enumTryVal 8 20 2 [5, 5, 5, 8, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555867 :
    enumTryVal 8 20 2 [5, 5, 5, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555868 :
    enumTryVal 8 20 2 [5, 5, 5, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555869 :
    enumTryVal 8 20 2 [5, 5, 5, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55586 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_555865 p_555866 p_555867 p_555868 p_555869

private theorem p_55587 :
    enumTryVal 8 20 3 [5, 5, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55588 :
    enumTryVal 8 20 3 [5, 5, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55589 :
    enumTryVal 8 20 3 [5, 5, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5558 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 5, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55585) (enumTryVal_of_cont aux_55586) p_55587 p_55588 p_55589

theorem ok_5558 :
    enumTryVal 8 20 4 [5, 5, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5558)

theorem ok_557569 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_55955 :
    enumTryVal 8 20 3 [5, 5, 9, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55956 :
    enumTryVal 8 20 3 [5, 5, 9, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55957 :
    enumTryVal 8 20 3 [5, 5, 9, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55958 :
    enumTryVal 8 20 3 [5, 5, 9, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55959 :
    enumTryVal 8 20 3 [5, 5, 9, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5595 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_55955 p_55956 p_55957 p_55958 p_55959

theorem ok_5595 :
    enumTryVal 8 20 4 [5, 5, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5595)

private theorem p_56656755 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56656756 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 6, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56656757 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 6, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56656758 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56656759 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5665675 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 5, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_56656755 p_56656756 p_56656757 p_56656758 p_56656759

private theorem p_56656765 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56656766 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 6, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56656767 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56656768 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56656769 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5665676 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 5, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_56656765 p_56656766 p_56656767 p_56656768 p_56656769

private theorem p_5665677 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665678 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665679 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566567 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 5, 6, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5665675) (enumTryVal_of_cont aux_5665676) p_5665677 p_5665678 p_5665679

theorem ok_566567 :
    enumTryVal 8 20 2 [5, 6, 6, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_566567)

private theorem p_5666685 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666686 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666687 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666688 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666689 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566668 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_5666685 p_5666686 p_5666687 p_5666688 p_5666689

theorem ok_566668 :
    enumTryVal 8 20 2 [5, 6, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_566668)

private theorem p_56675755 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56675756 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56675757 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56675758 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56675759 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5667575 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 7, 5, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_56675755 p_56675756 p_56675757 p_56675758 p_56675759

theorem ok_5667575 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true :=
  (enumTryVal_of_cont aux_5667575)

private theorem p_567985 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567986 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567987 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567988 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567989 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56798 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_567985 p_567986 p_567987 p_567988 p_567989

theorem ok_56798 :
    enumTryVal 8 20 3 [5, 6, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56798)

private theorem p_57785 :
    enumTryVal 8 20 3 [5, 7, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_577865 :
    enumTryVal 8 20 2 [5, 7, 7, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577866 :
    enumTryVal 8 20 2 [5, 7, 7, 8, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577867 :
    enumTryVal 8 20 2 [5, 7, 7, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577868 :
    enumTryVal 8 20 2 [5, 7, 7, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577869 :
    enumTryVal 8 20 2 [5, 7, 7, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57786 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 7, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_577865 p_577866 p_577867 p_577868 p_577869

private theorem p_577875 :
    enumTryVal 8 20 2 [5, 7, 7, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577876 :
    enumTryVal 8 20 2 [5, 7, 7, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577877 :
    enumTryVal 8 20 2 [5, 7, 7, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577878 :
    enumTryVal 8 20 2 [5, 7, 7, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577879 :
    enumTryVal 8 20 2 [5, 7, 7, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57787 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 7, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_577875 p_577876 p_577877 p_577878 p_577879

private theorem p_577885 :
    enumTryVal 8 20 2 [5, 7, 7, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577886 :
    enumTryVal 8 20 2 [5, 7, 7, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577887 :
    enumTryVal 8 20 2 [5, 7, 7, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577888 :
    enumTryVal 8 20 2 [5, 7, 7, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577889 :
    enumTryVal 8 20 2 [5, 7, 7, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57788 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 7, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_577885 p_577886 p_577887 p_577888 p_577889

private theorem p_577895 :
    enumTryVal 8 20 2 [5, 7, 7, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577896 :
    enumTryVal 8 20 2 [5, 7, 7, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577897 :
    enumTryVal 8 20 2 [5, 7, 7, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577898 :
    enumTryVal 8 20 2 [5, 7, 7, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577899 :
    enumTryVal 8 20 2 [5, 7, 7, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57789 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 7, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_577895 p_577896 p_577897 p_577898 p_577899

private theorem aux_5778 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_57785 (enumTryVal_of_cont aux_57786) (enumTryVal_of_cont aux_57787) (enumTryVal_of_cont aux_57788) (enumTryVal_of_cont aux_57789)

theorem ok_5778 :
    enumTryVal 8 20 4 [5, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5778)

private theorem p_58795 :
    enumTryVal 8 20 3 [5, 8, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58796 :
    enumTryVal 8 20 3 [5, 8, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58797 :
    enumTryVal 8 20 3 [5, 8, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58798 :
    enumTryVal 8 20 3 [5, 8, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58799 :
    enumTryVal 8 20 3 [5, 8, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5879 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 8, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_58795 p_58796 p_58797 p_58798 p_58799

theorem ok_5879 :
    enumTryVal 8 20 4 [5, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5879)

private theorem p_5955 :
    enumTryVal 8 20 4 [5, 9, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_5956 :
    enumTryVal 8 20 4 [5, 9, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_5957 :
    enumTryVal 8 20 4 [5, 9, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_5958 :
    enumTryVal 8 20 4 [5, 9, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_59595 :
    enumTryVal 8 20 3 [5, 9, 5, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59596 :
    enumTryVal 8 20 3 [5, 9, 5, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59597 :
    enumTryVal 8 20 3 [5, 9, 5, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59598 :
    enumTryVal 8 20 3 [5, 9, 5, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_59599 :
    enumTryVal 8 20 3 [5, 9, 5, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5959 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 9, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_59595 p_59596 p_59597 p_59598 p_59599

private theorem aux_595 :
    enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_5955 p_5956 p_5957 p_5958 (enumTryVal_of_cont aux_5959)

theorem ok_595 :
    enumTryVal 8 20 5 [5, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true :=
  (enumTryVal_of_cont aux_595)

theorem ok_66666667 :
    enumTryVal 8 20 0 [6, 6, 6, 6, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_66795 :
    enumTryVal 8 20 3 [6, 6, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66796 :
    enumTryVal 8 20 3 [6, 6, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66797 :
    enumTryVal 8 20 3 [6, 6, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66798 :
    enumTryVal 8 20 3 [6, 6, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66799 :
    enumTryVal 8 20 3 [6, 6, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6679 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 6, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_66795 p_66796 p_66797 p_66798 p_66799

theorem ok_6679 :
    enumTryVal 8 20 4 [6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6679)

private theorem p_775 :
    enumTryVal 8 20 5 [7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true := by
  decide +kernel

private theorem p_776 :
    enumTryVal 8 20 5 [7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true := by
  decide +kernel

private theorem p_7775 :
    enumTryVal 8 20 4 [7, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_7776 :
    enumTryVal 8 20 4 [7, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_7777 :
    enumTryVal 8 20 4 [7, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_77785 :
    enumTryVal 8 20 3 [7, 7, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_77786 :
    enumTryVal 8 20 3 [7, 7, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_77787 :
    enumTryVal 8 20 3 [7, 7, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_77788 :
    enumTryVal 8 20 3 [7, 7, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_77789 :
    enumTryVal 8 20 3 [7, 7, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_7778 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [7, 7, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_77785 p_77786 p_77787 p_77788 p_77789

private theorem p_7779 :
    enumTryVal 8 20 4 [7, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem aux_777 :
    enumDegDPAux 8 outR inBClq embReqs 20 5 [7, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_7775 p_7776 p_7777 (enumTryVal_of_cont aux_7778) p_7779

private theorem p_7785 :
    enumTryVal 8 20 4 [7, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_7786 :
    enumTryVal 8 20 4 [7, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_77875 :
    enumTryVal 8 20 3 [7, 7, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_77876 :
    enumTryVal 8 20 3 [7, 7, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_77877 :
    enumTryVal 8 20 3 [7, 7, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_77878 :
    enumTryVal 8 20 3 [7, 7, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_77879 :
    enumTryVal 8 20 3 [7, 7, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_7787 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [7, 7, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_77875 p_77876 p_77877 p_77878 p_77879

private theorem p_7788 :
    enumTryVal 8 20 4 [7, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_7789 :
    enumTryVal 8 20 4 [7, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem aux_778 :
    enumDegDPAux 8 outR inBClq embReqs 20 5 [7, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_7785 p_7786 (enumTryVal_of_cont aux_7787) p_7788 p_7789

private theorem p_779 :
    enumTryVal 8 20 5 [7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true := by
  decide +kernel

private theorem aux_77 :
    enumDegDPAux 8 outR inBClq embReqs 20 6 [7, 7] 0 = true :=
  enumDegDPAux_of_vals p_775 p_776 (enumTryVal_of_cont aux_777) (enumTryVal_of_cont aux_778) p_779

theorem ok_77 :
    enumTryVal 8 20 6 [7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 6) = true :=
  (enumTryVal_of_cont aux_77)

end H9D08
