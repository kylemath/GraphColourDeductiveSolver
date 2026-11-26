import H9Deg11Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D11
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 11 50 4 [5, 5, 5, 5, 5, 6] 23 9 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true ∧
    enumTryVal 11 50 4 [5, 5, 5, 5, 6, 5] 23 9 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true ∧
    enumTryVal 11 50 5 [5, 5, 5, 5, 6] 17 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true ∧
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 5] 22 9 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true ∧
    enumTryVal 11 50 6 [5, 5, 5, 6] 11 8 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true ∧
    enumTryVal 11 50 7 [5, 5, 5] 6 8 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true ∧
    enumTryVal 11 50 5 [5, 5, 6, 5, 6] 15 8 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true ∧
    enumTryVal 11 50 7 [5, 5, 6] 5 8 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true ∧
    enumTryVal 11 50 9 [5] 0 7 (enumDegDPAux 11 outR inBClq embReqs 50 9) = true ∧
    enumTryVal 11 50 10 [] 0 7 (enumDegDPAux 11 outR inBClq embReqs 50 10) = true := by
  decide +kernel

theorem ok_5555569 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 5, 6] 23 9 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true :=
  pruned_ok.1

theorem ok_5555659 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 6, 5] 23 9 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true :=
  pruned_ok.2.1

theorem ok_555569 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 6] 17 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true :=
  pruned_ok.2.2.1

theorem ok_5556559 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 5] 22 9 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true :=
  pruned_ok.2.2.2.1

theorem ok_55568 :
    enumTryVal 11 50 6 [5, 5, 5, 6] 11 8 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true :=
  pruned_ok.2.2.2.2.1

theorem ok_5558 :
    enumTryVal 11 50 7 [5, 5, 5] 6 8 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true :=
  pruned_ok.2.2.2.2.2.1

theorem ok_556568 :
    enumTryVal 11 50 5 [5, 5, 6, 5, 6] 15 8 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true :=
  pruned_ok.2.2.2.2.2.2.1

theorem ok_5568 :
    enumTryVal 11 50 7 [5, 5, 6] 5 8 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true :=
  pruned_ok.2.2.2.2.2.2.2.1

theorem ok_57 :
    enumTryVal 11 50 9 [5] 0 7 (enumDegDPAux 11 outR inBClq embReqs 50 9) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.1

theorem ok_7 :
    enumTryVal 11 50 10 [] 0 7 (enumDegDPAux 11 outR inBClq embReqs 50 10) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2

private theorem p_555555655 :
    enumTryVal 11 50 2 [5, 5, 5, 5, 5, 5, 6, 5] 35 5 (enumDegDPAux 11 outR inBClq embReqs 50 2) = true := by
  decide +kernel

private theorem p_555555656 :
    enumTryVal 11 50 2 [5, 5, 5, 5, 5, 5, 6, 5] 35 6 (enumDegDPAux 11 outR inBClq embReqs 50 2) = true := by
  decide +kernel

private theorem p_555555657 :
    enumTryVal 11 50 2 [5, 5, 5, 5, 5, 5, 6, 5] 35 7 (enumDegDPAux 11 outR inBClq embReqs 50 2) = true := by
  decide +kernel

private theorem p_555555658 :
    enumTryVal 11 50 2 [5, 5, 5, 5, 5, 5, 6, 5] 35 8 (enumDegDPAux 11 outR inBClq embReqs 50 2) = true := by
  decide +kernel

private theorem p_555555659 :
    enumTryVal 11 50 2 [5, 5, 5, 5, 5, 5, 6, 5] 35 9 (enumDegDPAux 11 outR inBClq embReqs 50 2) = true := by
  decide +kernel

private theorem aux_55555565 :
    enumDegDPAux 11 outR inBClq embReqs 50 3 [5, 5, 5, 5, 5, 5, 6, 5] 35 = true :=
  enumDegDPAux_of_vals p_555555655 p_555555656 p_555555657 p_555555658 p_555555659

private theorem p_55555566 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 5, 6] 29 6 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555567 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 5, 6] 29 7 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555568 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 5, 6] 29 8 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555569 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 5, 6] 29 9 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem aux_5555556 :
    enumDegDPAux 11 outR inBClq embReqs 50 4 [5, 5, 5, 5, 5, 5, 6] 29 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55555565) p_55555566 p_55555567 p_55555568 p_55555569

theorem ok_5555556 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 5, 5] 24 6 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true :=
  (enumTryVal_of_cont aux_5555556)

private theorem p_55555665 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 6, 6] 28 5 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555666 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 6, 6] 28 6 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555667 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 6, 6] 28 7 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555668 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 6, 6] 28 8 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555669 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 6, 6] 28 9 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem aux_5555566 :
    enumDegDPAux 11 outR inBClq embReqs 50 4 [5, 5, 5, 5, 5, 6, 6] 28 = true :=
  enumDegDPAux_of_vals p_55555665 p_55555666 p_55555667 p_55555668 p_55555669

theorem ok_5555566 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 5, 6] 23 6 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true :=
  (enumTryVal_of_cont aux_5555566)

theorem ok_555558 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 5] 18 8 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by
  decide +kernel

private theorem p_5555755 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 7, 5] 22 5 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5555756 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 7, 5] 22 6 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5555757 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 7, 5] 22 7 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5555758 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 7, 5] 22 8 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5555759 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 7, 5] 22 9 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem aux_555575 :
    enumDegDPAux 11 outR inBClq embReqs 50 5 [5, 5, 5, 5, 7, 5] 22 = true :=
  enumDegDPAux_of_vals p_5555755 p_5555756 p_5555757 p_5555758 p_5555759

private theorem p_555576 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 7] 16 6 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by
  decide +kernel

private theorem p_555577 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 7] 16 7 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by
  decide +kernel

private theorem p_555578 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 7] 16 8 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by
  decide +kernel

private theorem p_555579 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 7] 16 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by
  decide +kernel

private theorem aux_55557 :
    enumDegDPAux 11 outR inBClq embReqs 50 6 [5, 5, 5, 5, 7] 16 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555575) p_555576 p_555577 p_555578 p_555579

theorem ok_55557 :
    enumTryVal 11 50 6 [5, 5, 5, 5] 12 7 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true :=
  (enumTryVal_of_cont aux_55557)

theorem ok_555658 :
    enumTryVal 11 50 5 [5, 5, 5, 6, 5] 17 8 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by
  decide +kernel

private theorem p_556555 :
    enumTryVal 11 50 5 [5, 5, 6, 5, 5] 16 5 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by
  decide +kernel

private theorem p_55655655 :
    enumTryVal 11 50 3 [5, 5, 6, 5, 5, 6, 5] 27 5 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55655656 :
    enumTryVal 11 50 3 [5, 5, 6, 5, 5, 6, 5] 27 6 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55655657 :
    enumTryVal 11 50 3 [5, 5, 6, 5, 5, 6, 5] 27 7 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55655658 :
    enumTryVal 11 50 3 [5, 5, 6, 5, 5, 6, 5] 27 8 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55655659 :
    enumTryVal 11 50 3 [5, 5, 6, 5, 5, 6, 5] 27 9 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem aux_5565565 :
    enumDegDPAux 11 outR inBClq embReqs 50 4 [5, 5, 6, 5, 5, 6, 5] 27 = true :=
  enumDegDPAux_of_vals p_55655655 p_55655656 p_55655657 p_55655658 p_55655659

private theorem p_5565566 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 5, 6] 21 6 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5565567 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 5, 6] 21 7 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5565568 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 5, 6] 21 8 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5565569 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 5, 6] 21 9 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem aux_556556 :
    enumDegDPAux 11 outR inBClq embReqs 50 5 [5, 5, 6, 5, 5, 6] 21 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5565565) p_5565566 p_5565567 p_5565568 p_5565569

private theorem p_556557 :
    enumTryVal 11 50 5 [5, 5, 6, 5, 5] 16 7 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by
  decide +kernel

private theorem p_556558 :
    enumTryVal 11 50 5 [5, 5, 6, 5, 5] 16 8 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by
  decide +kernel

private theorem p_556559 :
    enumTryVal 11 50 5 [5, 5, 6, 5, 5] 16 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by
  decide +kernel

private theorem aux_55655 :
    enumDegDPAux 11 outR inBClq embReqs 50 6 [5, 5, 6, 5, 5] 16 = true :=
  enumDegDPAux_of_vals p_556555 (enumTryVal_of_cont aux_556556) p_556557 p_556558 p_556559

theorem ok_55655 :
    enumTryVal 11 50 6 [5, 5, 6, 5] 11 5 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true :=
  (enumTryVal_of_cont aux_55655)

theorem ok_55657 :
    enumTryVal 11 50 6 [5, 5, 6, 5] 11 7 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true := by
  decide +kernel

theorem ok_55658 :
    enumTryVal 11 50 6 [5, 5, 6, 5] 11 8 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true := by
  decide +kernel

private theorem p_55665 :
    enumTryVal 11 50 6 [5, 5, 6, 6] 10 5 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true := by
  decide +kernel

private theorem p_55666 :
    enumTryVal 11 50 6 [5, 5, 6, 6] 10 6 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true := by
  decide +kernel

private theorem p_55667 :
    enumTryVal 11 50 6 [5, 5, 6, 6] 10 7 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true := by
  decide +kernel

private theorem p_55668 :
    enumTryVal 11 50 6 [5, 5, 6, 6] 10 8 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true := by
  decide +kernel

private theorem p_55669 :
    enumTryVal 11 50 6 [5, 5, 6, 6] 10 9 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true := by
  decide +kernel

private theorem aux_5566 :
    enumDegDPAux 11 outR inBClq embReqs 50 7 [5, 5, 6, 6] 10 = true :=
  enumDegDPAux_of_vals p_55665 p_55666 p_55667 p_55668 p_55669

theorem ok_5566 :
    enumTryVal 11 50 7 [5, 5, 6] 5 6 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true :=
  (enumTryVal_of_cont aux_5566)

theorem ok_557 :
    enumTryVal 11 50 8 [5, 5] 0 7 (enumDegDPAux 11 outR inBClq embReqs 50 8) = true := by
  decide +kernel

theorem ok_56 :
    enumTryVal 11 50 9 [5] 0 6 (enumDegDPAux 11 outR inBClq embReqs 50 9) = true := by
  decide +kernel

end H9D11
