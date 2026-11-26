import H9Deg11Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D11
open DampedB2Core H9CircularDP

private theorem p_55556555 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 5, 5] 28 5 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556556 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 5, 5] 28 6 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556557 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 5, 5] 28 7 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556558 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 5, 5] 28 8 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556559 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 5, 5] 28 9 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem aux_5555655 :
    enumDegDPAux 11 outR inB embReqs 50 4 [5, 5, 5, 5, 6, 5, 5] 28 = true :=
  enumDegDPAux_of_vals p_55556555 p_55556556 p_55556557 p_55556558 p_55556559

private theorem p_55556565 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 5, 6] 27 5 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556566 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 5, 6] 27 6 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556567 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 5, 6] 27 7 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556568 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 5, 6] 27 8 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556569 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 5, 6] 27 9 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem aux_5555656 :
    enumDegDPAux 11 outR inB embReqs 50 4 [5, 5, 5, 5, 6, 5, 6] 27 = true :=
  enumDegDPAux_of_vals p_55556565 p_55556566 p_55556567 p_55556568 p_55556569

private theorem p_5555657 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 6, 5] 23 7 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5555658 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 6, 5] 23 8 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5555659 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 6, 5] 23 9 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem aux_555565 :
    enumDegDPAux 11 outR inB embReqs 50 5 [5, 5, 5, 5, 6, 5] 23 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5555655) (enumTryVal_of_cont aux_5555656) p_5555657 p_5555658 p_5555659

private theorem p_55556655 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 6, 5] 27 5 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556656 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 6, 5] 27 6 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556657 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 6, 5] 27 7 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556658 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 6, 5] 27 8 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556659 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 6, 5] 27 9 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem aux_5555665 :
    enumDegDPAux 11 outR inB embReqs 50 4 [5, 5, 5, 5, 6, 6, 5] 27 = true :=
  enumDegDPAux_of_vals p_55556655 p_55556656 p_55556657 p_55556658 p_55556659

private theorem p_5555666 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 6, 6] 22 6 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5555667 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 6, 6] 22 7 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5555668 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 6, 6] 22 8 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5555669 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 6, 6] 22 9 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem aux_555566 :
    enumDegDPAux 11 outR inB embReqs 50 5 [5, 5, 5, 5, 6, 6] 22 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5555665) p_5555666 p_5555667 p_5555668 p_5555669

private theorem p_555567 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 6] 17 7 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem p_555568 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 6] 17 8 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem p_555569 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 6] 17 9 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem aux_55556 :
    enumDegDPAux 11 outR inB embReqs 50 6 [5, 5, 5, 5, 6] 17 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555565) (enumTryVal_of_cont aux_555566) p_555567 p_555568 p_555569

theorem ok_5555_6 :
    enumTryVal 11 50 6 [5, 5, 5, 5] 12 6 (enumDegDPAux 11 outR inB embReqs 50 6) = true :=
  (enumTryVal_of_cont aux_55556)

private theorem p_555575 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 7] 16 5 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem p_555576 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 7] 16 6 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem p_555577 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 7] 16 7 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem p_555578 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 7] 16 8 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem p_555579 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 7] 16 9 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem aux_55557 :
    enumDegDPAux 11 outR inB embReqs 50 6 [5, 5, 5, 5, 7] 16 = true :=
  enumDegDPAux_of_vals p_555575 p_555576 p_555577 p_555578 p_555579

private theorem p_55558 :
    enumTryVal 11 50 6 [5, 5, 5, 5] 12 8 (enumDegDPAux 11 outR inB embReqs 50 6) = true := by
  decide +kernel

private theorem p_55559 :
    enumTryVal 11 50 6 [5, 5, 5, 5] 12 9 (enumDegDPAux 11 outR inB embReqs 50 6) = true := by
  decide +kernel

theorem ok_5555_789 :
    enumTryVal 11 50 6 [5, 5, 5, 5] 12 7 (enumDegDPAux 11 outR inB embReqs 50 6) = true ∧
    enumTryVal 11 50 6 [5, 5, 5, 5] 12 8 (enumDegDPAux 11 outR inB embReqs 50 6) = true ∧
    enumTryVal 11 50 6 [5, 5, 5, 5] 12 9 (enumDegDPAux 11 outR inB embReqs 50 6) = true :=
  ⟨(enumTryVal_of_cont aux_55557), ⟨p_55558, p_55559⟩⟩

end H9D11
