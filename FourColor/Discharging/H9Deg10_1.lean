import H9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D10
open DampedB2Core H9CircularDP

private theorem p_55556555 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 5] 28 5 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556556 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 5] 28 6 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556557 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 5] 28 7 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556558 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 5] 28 8 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556559 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 5] 28 9 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5555655 :
    enumDegDPAux 10 outR inB embReqs 40 3 [5, 5, 5, 5, 6, 5, 5] 28 = true :=
  enumDegDPAux_of_vals p_55556555 p_55556556 p_55556557 p_55556558 p_55556559

private theorem p_55556565 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 6] 27 5 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556566 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 6] 27 6 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556567 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 6] 27 7 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556568 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 6] 27 8 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556569 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 6] 27 9 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5555656 :
    enumDegDPAux 10 outR inB embReqs 40 3 [5, 5, 5, 5, 6, 5, 6] 27 = true :=
  enumDegDPAux_of_vals p_55556565 p_55556566 p_55556567 p_55556568 p_55556569

private theorem p_5555657 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 5] 23 7 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555658 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 5] 23 8 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555659 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 5] 23 9 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555565 :
    enumDegDPAux 10 outR inB embReqs 40 4 [5, 5, 5, 5, 6, 5] 23 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5555655) (enumTryVal_of_cont aux_5555656) p_5555657 p_5555658 p_5555659

private theorem p_55556655 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 6, 5] 27 5 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556656 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 6, 5] 27 6 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556657 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 6, 5] 27 7 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556658 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 6, 5] 27 8 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556659 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 6, 5] 27 9 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5555665 :
    enumDegDPAux 10 outR inB embReqs 40 3 [5, 5, 5, 5, 6, 6, 5] 27 = true :=
  enumDegDPAux_of_vals p_55556655 p_55556656 p_55556657 p_55556658 p_55556659

private theorem p_5555666 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 6] 22 6 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555667 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 6] 22 7 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555668 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 6] 22 8 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555669 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 6] 22 9 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555566 :
    enumDegDPAux 10 outR inB embReqs 40 4 [5, 5, 5, 5, 6, 6] 22 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5555665) p_5555666 p_5555667 p_5555668 p_5555669

private theorem p_5555675 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 7] 20 5 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555676 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 7] 20 6 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555677 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 7] 20 7 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555678 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 7] 20 8 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555679 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 7] 20 9 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555567 :
    enumDegDPAux 10 outR inB embReqs 40 4 [5, 5, 5, 5, 6, 7] 20 = true :=
  enumDegDPAux_of_vals p_5555675 p_5555676 p_5555677 p_5555678 p_5555679

private theorem p_555568 :
    enumTryVal 10 40 4 [5, 5, 5, 5, 6] 17 8 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_555569 :
    enumTryVal 10 40 4 [5, 5, 5, 5, 6] 17 9 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem aux_55556 :
    enumDegDPAux 10 outR inB embReqs 40 5 [5, 5, 5, 5, 6] 17 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555565) (enumTryVal_of_cont aux_555566) (enumTryVal_of_cont aux_555567) p_555568 p_555569

theorem ok_5555_6 :
    enumTryVal 10 40 5 [5, 5, 5, 5] 12 6 (enumDegDPAux 10 outR inB embReqs 40 5) = true :=
  (enumTryVal_of_cont aux_55556)

private theorem p_5555755 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 7, 5] 22 5 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555756 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 7, 5] 22 6 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555757 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 7, 5] 22 7 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555758 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 7, 5] 22 8 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555759 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 7, 5] 22 9 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555575 :
    enumDegDPAux 10 outR inB embReqs 40 4 [5, 5, 5, 5, 7, 5] 22 = true :=
  enumDegDPAux_of_vals p_5555755 p_5555756 p_5555757 p_5555758 p_5555759

private theorem p_555576 :
    enumTryVal 10 40 4 [5, 5, 5, 5, 7] 16 6 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_555577 :
    enumTryVal 10 40 4 [5, 5, 5, 5, 7] 16 7 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_555578 :
    enumTryVal 10 40 4 [5, 5, 5, 5, 7] 16 8 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_555579 :
    enumTryVal 10 40 4 [5, 5, 5, 5, 7] 16 9 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem aux_55557 :
    enumDegDPAux 10 outR inB embReqs 40 5 [5, 5, 5, 5, 7] 16 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555575) p_555576 p_555577 p_555578 p_555579

private theorem p_55558 :
    enumTryVal 10 40 5 [5, 5, 5, 5] 12 8 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem p_55559 :
    enumTryVal 10 40 5 [5, 5, 5, 5] 12 9 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

theorem ok_5555_789 :
    enumTryVal 10 40 5 [5, 5, 5, 5] 12 7 (enumDegDPAux 10 outR inB embReqs 40 5) = true ∧
    enumTryVal 10 40 5 [5, 5, 5, 5] 12 8 (enumDegDPAux 10 outR inB embReqs 40 5) = true ∧
    enumTryVal 10 40 5 [5, 5, 5, 5] 12 9 (enumDegDPAux 10 outR inB embReqs 40 5) = true :=
  ⟨(enumTryVal_of_cont aux_55557), ⟨p_55558, p_55559⟩⟩

end H9D10
