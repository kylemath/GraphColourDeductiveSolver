import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

private theorem p_55555665 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 5, 6, 6] 28 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55555666 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 5, 6, 6] 28 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55555667 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 5, 6, 6] 28 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55555668 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 5, 6, 6] 28 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55555669 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 5, 6, 6] 28 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5555566 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 5, 5, 6, 6] 28 = true :=
  enumDegDPAux_of_vals p_55555665 p_55555666 p_55555667 p_55555668 p_55555669

theorem ok_5555566 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 5, 6] 23 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5555566)

theorem ok_5555655 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 6, 5] 23 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_555569 :
    enumTryVal 9 30 3 [5, 5, 5, 5, 6] 17 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_55557565 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 7, 5, 6] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55557566 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 7, 5, 6] 25 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55557567 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 7, 5, 6] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55557568 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 7, 5, 6] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55557569 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 7, 5, 6] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5555756 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 5, 7, 5, 6] 25 = true :=
  enumDegDPAux_of_vals p_55557565 p_55557566 p_55557567 p_55557568 p_55557569

theorem ok_5555756 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 7, 5] 22 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5555756)

theorem ok_555666669 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 6, 6, 6, 6] 28 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666575 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 5, 7] 26 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666576 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 5, 7] 26 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666577 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 5, 7] 26 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666578 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 5, 7] 26 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666579 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 5, 7] 26 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55666657 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 6, 6, 6, 5, 7] 26 = true :=
  enumDegDPAux_of_vals p_556666575 p_556666576 p_556666577 p_556666578 p_556666579

theorem ok_55666657 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 6, 5] 23 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_55666657)

private theorem p_556666655 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 6, 5] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666656 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 6, 5] 27 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666657 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 6, 5] 27 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666658 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 6, 5] 27 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666659 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 6, 5] 27 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55666665 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 6, 6, 6, 6, 5] 27 = true :=
  enumDegDPAux_of_vals p_556666655 p_556666656 p_556666657 p_556666658 p_556666659

theorem ok_55666665 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 6, 6] 22 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_55666665)

theorem ok_556678 :
    enumTryVal 9 30 3 [5, 5, 6, 6, 7] 12 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_55669 :
    enumTryVal 9 30 4 [5, 5, 6, 6] 10 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_557655 :
    enumTryVal 9 30 3 [5, 5, 7, 6, 5] 12 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_55765655 :
    enumTryVal 9 30 1 [5, 5, 7, 6, 5, 6, 5] 22 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_557656565 :
    enumTryVal 9 30 0 [5, 5, 7, 6, 5, 6, 5, 6] 26 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557656566 :
    enumTryVal 9 30 0 [5, 5, 7, 6, 5, 6, 5, 6] 26 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557656567 :
    enumTryVal 9 30 0 [5, 5, 7, 6, 5, 6, 5, 6] 26 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557656568 :
    enumTryVal 9 30 0 [5, 5, 7, 6, 5, 6, 5, 6] 26 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557656569 :
    enumTryVal 9 30 0 [5, 5, 7, 6, 5, 6, 5, 6] 26 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55765656 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 7, 6, 5, 6, 5, 6] 26 = true :=
  enumDegDPAux_of_vals p_557656565 p_557656566 p_557656567 p_557656568 p_557656569

private theorem p_55765657 :
    enumTryVal 9 30 1 [5, 5, 7, 6, 5, 6, 5] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55765658 :
    enumTryVal 9 30 1 [5, 5, 7, 6, 5, 6, 5] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55765659 :
    enumTryVal 9 30 1 [5, 5, 7, 6, 5, 6, 5] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5576565 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 7, 6, 5, 6, 5] 22 = true :=
  enumDegDPAux_of_vals p_55765655 (enumTryVal_of_cont aux_55765656) p_55765657 p_55765658 p_55765659

private theorem p_55765665 :
    enumTryVal 9 30 1 [5, 5, 7, 6, 5, 6, 6] 21 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55765666 :
    enumTryVal 9 30 1 [5, 5, 7, 6, 5, 6, 6] 21 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55765667 :
    enumTryVal 9 30 1 [5, 5, 7, 6, 5, 6, 6] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55765668 :
    enumTryVal 9 30 1 [5, 5, 7, 6, 5, 6, 6] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55765669 :
    enumTryVal 9 30 1 [5, 5, 7, 6, 5, 6, 6] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5576566 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 7, 6, 5, 6, 6] 21 = true :=
  enumDegDPAux_of_vals p_55765665 p_55765666 p_55765667 p_55765668 p_55765669

private theorem p_5576567 :
    enumTryVal 9 30 2 [5, 5, 7, 6, 5, 6] 16 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5576568 :
    enumTryVal 9 30 2 [5, 5, 7, 6, 5, 6] 16 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5576569 :
    enumTryVal 9 30 2 [5, 5, 7, 6, 5, 6] 16 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_557656 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 7, 6, 5, 6] 16 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5576565) (enumTryVal_of_cont aux_5576566) p_5576567 p_5576568 p_5576569

private theorem p_557657 :
    enumTryVal 9 30 3 [5, 5, 7, 6, 5] 12 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_557658 :
    enumTryVal 9 30 3 [5, 5, 7, 6, 5] 12 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_557659 :
    enumTryVal 9 30 3 [5, 5, 7, 6, 5] 12 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem aux_55765 :
    enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 7, 6, 5] 12 = true :=
  enumDegDPAux_of_vals p_557655 (enumTryVal_of_cont aux_557656) p_557657 p_557658 p_557659

theorem ok_55765 :
    enumTryVal 9 30 4 [5, 5, 7, 6] 9 5 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true :=
  (enumTryVal_of_cont aux_55765)

theorem ok_5665668 :
    enumTryVal 9 30 2 [5, 6, 6, 5, 6, 6] 19 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_56658 :
    enumTryVal 9 30 4 [5, 6, 6, 5] 10 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

theorem ok_57 :
    enumTryVal 9 30 7 [5] 0 7 (enumDegDPAux 9 outR inBClq embReqs 30 7) = true := by
  decide +kernel

end H9D09
