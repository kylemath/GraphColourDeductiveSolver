import H9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D10
open DampedB2Core H9CircularDP

private theorem p_55566555 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 5, 5] 26 5 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55566556 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 5, 5] 26 6 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55566557 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 5, 5] 26 7 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55566558 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 5, 5] 26 8 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55566559 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 5, 5] 26 9 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5556655 :
    enumDegDPAux 10 outR inB embReqs 40 3 [5, 5, 5, 6, 6, 5, 5] 26 = true :=
  enumDegDPAux_of_vals p_55566555 p_55566556 p_55566557 p_55566558 p_55566559

private theorem p_5556656 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 6, 5] 21 6 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556657 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 6, 5] 21 7 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556658 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 6, 5] 21 8 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556659 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 6, 5] 21 9 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555665 :
    enumDegDPAux 10 outR inB embReqs 40 4 [5, 5, 5, 6, 6, 5] 21 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5556655) p_5556656 p_5556657 p_5556658 p_5556659

private theorem p_5556665 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 6, 6] 20 5 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556666 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 6, 6] 20 6 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556667 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 6, 6] 20 7 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556668 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 6, 6] 20 8 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556669 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 6, 6] 20 9 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555666 :
    enumDegDPAux 10 outR inB embReqs 40 4 [5, 5, 5, 6, 6, 6] 20 = true :=
  enumDegDPAux_of_vals p_5556665 p_5556666 p_5556667 p_5556668 p_5556669

private theorem p_555667 :
    enumTryVal 10 40 4 [5, 5, 5, 6, 6] 16 7 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_555668 :
    enumTryVal 10 40 4 [5, 5, 5, 6, 6] 16 8 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_555669 :
    enumTryVal 10 40 4 [5, 5, 5, 6, 6] 16 9 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem aux_55566 :
    enumDegDPAux 10 outR inB embReqs 40 5 [5, 5, 5, 6, 6] 16 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555665) (enumTryVal_of_cont aux_555666) p_555667 p_555668 p_555669

theorem ok_5556_6 :
    enumTryVal 10 40 5 [5, 5, 5, 6] 11 6 (enumDegDPAux 10 outR inB embReqs 40 5) = true :=
  (enumTryVal_of_cont aux_55566)

private theorem p_5556755 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 7, 5] 19 5 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556756 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 7, 5] 19 6 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556757 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 7, 5] 19 7 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556758 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 7, 5] 19 8 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556759 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 7, 5] 19 9 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555675 :
    enumDegDPAux 10 outR inB embReqs 40 4 [5, 5, 5, 6, 7, 5] 19 = true :=
  enumDegDPAux_of_vals p_5556755 p_5556756 p_5556757 p_5556758 p_5556759

private theorem p_555676 :
    enumTryVal 10 40 4 [5, 5, 5, 6, 7] 14 6 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_555677 :
    enumTryVal 10 40 4 [5, 5, 5, 6, 7] 14 7 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_555678 :
    enumTryVal 10 40 4 [5, 5, 5, 6, 7] 14 8 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_555679 :
    enumTryVal 10 40 4 [5, 5, 5, 6, 7] 14 9 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem aux_55567 :
    enumDegDPAux 10 outR inB embReqs 40 5 [5, 5, 5, 6, 7] 14 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555675) p_555676 p_555677 p_555678 p_555679

private theorem p_55568 :
    enumTryVal 10 40 5 [5, 5, 5, 6] 11 8 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem p_55569 :
    enumTryVal 10 40 5 [5, 5, 5, 6] 11 9 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

theorem ok_5556_789 :
    enumTryVal 10 40 5 [5, 5, 5, 6] 11 7 (enumDegDPAux 10 outR inB embReqs 40 5) = true ∧
    enumTryVal 10 40 5 [5, 5, 5, 6] 11 8 (enumDegDPAux 10 outR inB embReqs 40 5) = true ∧
    enumTryVal 10 40 5 [5, 5, 5, 6] 11 9 (enumDegDPAux 10 outR inB embReqs 40 5) = true :=
  ⟨(enumTryVal_of_cont aux_55567), ⟨p_55568, p_55569⟩⟩

private theorem p_5557555 :
    enumTryVal 10 40 3 [5, 5, 5, 7, 5, 5] 20 5 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5557556 :
    enumTryVal 10 40 3 [5, 5, 5, 7, 5, 5] 20 6 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5557557 :
    enumTryVal 10 40 3 [5, 5, 5, 7, 5, 5] 20 7 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5557558 :
    enumTryVal 10 40 3 [5, 5, 5, 7, 5, 5] 20 8 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5557559 :
    enumTryVal 10 40 3 [5, 5, 5, 7, 5, 5] 20 9 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555755 :
    enumDegDPAux 10 outR inB embReqs 40 4 [5, 5, 5, 7, 5, 5] 20 = true :=
  enumDegDPAux_of_vals p_5557555 p_5557556 p_5557557 p_5557558 p_5557559

private theorem p_5557565 :
    enumTryVal 10 40 3 [5, 5, 5, 7, 5, 6] 19 5 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5557566 :
    enumTryVal 10 40 3 [5, 5, 5, 7, 5, 6] 19 6 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5557567 :
    enumTryVal 10 40 3 [5, 5, 5, 7, 5, 6] 19 7 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5557568 :
    enumTryVal 10 40 3 [5, 5, 5, 7, 5, 6] 19 8 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5557569 :
    enumTryVal 10 40 3 [5, 5, 5, 7, 5, 6] 19 9 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555756 :
    enumDegDPAux 10 outR inB embReqs 40 4 [5, 5, 5, 7, 5, 6] 19 = true :=
  enumDegDPAux_of_vals p_5557565 p_5557566 p_5557567 p_5557568 p_5557569

private theorem p_555757 :
    enumTryVal 10 40 4 [5, 5, 5, 7, 5] 16 7 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_555758 :
    enumTryVal 10 40 4 [5, 5, 5, 7, 5] 16 8 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_555759 :
    enumTryVal 10 40 4 [5, 5, 5, 7, 5] 16 9 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem aux_55575 :
    enumDegDPAux 10 outR inB embReqs 40 5 [5, 5, 5, 7, 5] 16 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555755) (enumTryVal_of_cont aux_555756) p_555757 p_555758 p_555759

private theorem p_55576 :
    enumTryVal 10 40 5 [5, 5, 5, 7] 10 6 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem p_55577 :
    enumTryVal 10 40 5 [5, 5, 5, 7] 10 7 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem p_55578 :
    enumTryVal 10 40 5 [5, 5, 5, 7] 10 8 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem p_55579 :
    enumTryVal 10 40 5 [5, 5, 5, 7] 10 9 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem aux_5557 :
    enumDegDPAux 10 outR inB embReqs 40 6 [5, 5, 5, 7] 10 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55575) p_55576 p_55577 p_55578 p_55579

private theorem p_5558 :
    enumTryVal 10 40 6 [5, 5, 5] 6 8 (enumDegDPAux 10 outR inB embReqs 40 6) = true := by
  decide +kernel

private theorem p_5559 :
    enumTryVal 10 40 6 [5, 5, 5] 6 9 (enumDegDPAux 10 outR inB embReqs 40 6) = true := by
  decide +kernel

theorem ok_555_789 :
    enumTryVal 10 40 6 [5, 5, 5] 6 7 (enumDegDPAux 10 outR inB embReqs 40 6) = true ∧
    enumTryVal 10 40 6 [5, 5, 5] 6 8 (enumDegDPAux 10 outR inB embReqs 40 6) = true ∧
    enumTryVal 10 40 6 [5, 5, 5] 6 9 (enumDegDPAux 10 outR inB embReqs 40 6) = true :=
  ⟨(enumTryVal_of_cont aux_5557), ⟨p_5558, p_5559⟩⟩

end H9D10
