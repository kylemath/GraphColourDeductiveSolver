import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5555755 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555756 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555757 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555758 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555759 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555575 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 5, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5555755 p_5555756 p_5555757 p_5555758 p_5555759

theorem ok_555575 :
    enumTryVal 8 20 2 [5, 5, 5, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555575)

private theorem p_5556675 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_55566765 :
    enumTryVal 8 20 0 [5, 5, 5, 6, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55566766 :
    enumTryVal 8 20 0 [5, 5, 5, 6, 6, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55566767 :
    enumTryVal 8 20 0 [5, 5, 5, 6, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55566768 :
    enumTryVal 8 20 0 [5, 5, 5, 6, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55566769 :
    enumTryVal 8 20 0 [5, 5, 5, 6, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5556676 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 5, 6, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_55566765 p_55566766 p_55566767 p_55566768 p_55566769

private theorem p_5556677 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556678 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556679 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555667 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5556675 (enumTryVal_of_cont aux_5556676) p_5556677 p_5556678 p_5556679

theorem ok_555667 :
    enumTryVal 8 20 2 [5, 5, 5, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555667)

private theorem p_5557555 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557556 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557557 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557558 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557559 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555755 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 7, 5, 5] 0 = true :=
  enumDegDPAux_of_vals p_5557555 p_5557556 p_5557557 p_5557558 p_5557559

theorem ok_555755 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555755)

private theorem p_556975 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556976 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556977 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556978 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556979 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55697 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_556975 p_556976 p_556977 p_556978 p_556979

theorem ok_55697 :
    enumTryVal 8 20 3 [5, 5, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55697)

private theorem p_55756655 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 6, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55756656 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 6, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55756657 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 6, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55756658 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 6, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55756659 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 6, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5575665 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 7, 5, 6, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_55756655 p_55756656 p_55756657 p_55756658 p_55756659

private theorem p_55756665 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55756666 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 6, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55756667 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55756668 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55756669 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5575666 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 7, 5, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_55756665 p_55756666 p_55756667 p_55756668 p_55756669

private theorem p_5575667 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575668 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575669 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557566 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 5, 6, 6] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5575665) (enumTryVal_of_cont aux_5575666) p_5575667 p_5575668 p_5575669

theorem ok_557566 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_557566)

private theorem p_557775 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557776 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557777 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557778 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557779 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55777 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_557775 p_557776 p_557777 p_557778 p_557779

theorem ok_55777 :
    enumTryVal 8 20 3 [5, 5, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55777)

private theorem p_56595 :
    enumTryVal 8 20 3 [5, 6, 5, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_56596 :
    enumTryVal 8 20 3 [5, 6, 5, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_56597 :
    enumTryVal 8 20 3 [5, 6, 5, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_56598 :
    enumTryVal 8 20 3 [5, 6, 5, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_56599 :
    enumTryVal 8 20 3 [5, 6, 5, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5659 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_56595 p_56596 p_56597 p_56598 p_56599

theorem ok_5659 :
    enumTryVal 8 20 4 [5, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5659)

theorem ok_56666668 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_566875 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566876 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566877 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566878 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566879 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56687 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_566875 p_566876 p_566877 p_566878 p_566879

theorem ok_56687 :
    enumTryVal 8 20 3 [5, 6, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56687)

private theorem p_5676755 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5676756 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5676757 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5676758 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5676759 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_567675 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 7, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5676755 p_5676756 p_5676757 p_5676758 p_5676759

private theorem p_56767655 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 7, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56767656 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 7, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56767657 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 7, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56767658 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 7, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56767659 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 7, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5676765 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 7, 6, 7, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_56767655 p_56767656 p_56767657 p_56767658 p_56767659

private theorem p_56767665 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56767666 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 7, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56767667 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56767668 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56767669 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5676766 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 7, 6, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_56767665 p_56767666 p_56767667 p_56767668 p_56767669

private theorem p_5676767 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5676768 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5676769 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_567676 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 7, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5676765) (enumTryVal_of_cont aux_5676766) p_5676767 p_5676768 p_5676769

private theorem p_567677 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567678 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567679 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56767 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_567675) (enumTryVal_of_cont aux_567676) p_567677 p_567678 p_567679

theorem ok_56767 :
    enumTryVal 8 20 3 [5, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56767)

private theorem p_568995 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568996 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568997 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568998 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568999 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56899 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_568995 p_568996 p_568997 p_568998 p_568999

theorem ok_56899 :
    enumTryVal 8 20 3 [5, 6, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56899)

private theorem p_569685 :
    enumTryVal 8 20 2 [5, 6, 9, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569686 :
    enumTryVal 8 20 2 [5, 6, 9, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569687 :
    enumTryVal 8 20 2 [5, 6, 9, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569688 :
    enumTryVal 8 20 2 [5, 6, 9, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569689 :
    enumTryVal 8 20 2 [5, 6, 9, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56968 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_569685 p_569686 p_569687 p_569688 p_569689

theorem ok_56968 :
    enumTryVal 8 20 3 [5, 6, 9, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56968)

private theorem p_58775 :
    enumTryVal 8 20 3 [5, 8, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58776 :
    enumTryVal 8 20 3 [5, 8, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58777 :
    enumTryVal 8 20 3 [5, 8, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58778 :
    enumTryVal 8 20 3 [5, 8, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58779 :
    enumTryVal 8 20 3 [5, 8, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5877 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 8, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_58775 p_58776 p_58777 p_58778 p_58779

theorem ok_5877 :
    enumTryVal 8 20 4 [5, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5877)

private theorem p_67785 :
    enumTryVal 8 20 3 [6, 7, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67786 :
    enumTryVal 8 20 3 [6, 7, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67787 :
    enumTryVal 8 20 3 [6, 7, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67788 :
    enumTryVal 8 20 3 [6, 7, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67789 :
    enumTryVal 8 20 3 [6, 7, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6778 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 7, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_67785 p_67786 p_67787 p_67788 p_67789

theorem ok_6778 :
    enumTryVal 8 20 4 [6, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6778)

end H9D08
