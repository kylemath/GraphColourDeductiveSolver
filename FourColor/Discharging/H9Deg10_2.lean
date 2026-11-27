import H9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D10
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 10 40 7 [5, 5] 0 9 (enumDegDPAux 10 outR inBClq embReqs 40 7) = true ∧
    enumTryVal 10 40 4 [5, 6, 5, 6, 6] 15 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 6 [5, 6, 6] 5 7 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 7 [5, 6] 0 9 (enumDegDPAux 10 outR inBClq embReqs 40 7) = true ∧
    enumTryVal 10 40 9 [] 0 8 (enumDegDPAux 10 outR inBClq embReqs 40 9) = true := by
  decide +kernel

theorem ok_559 :
    enumTryVal 10 40 7 [5, 5] 0 9 (enumDegDPAux 10 outR inBClq embReqs 40 7) = true :=
  pruned_ok.1

theorem ok_565669 :
    enumTryVal 10 40 4 [5, 6, 5, 6, 6] 15 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  pruned_ok.2.1

theorem ok_5667 :
    enumTryVal 10 40 6 [5, 6, 6] 5 7 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true :=
  pruned_ok.2.2.1

theorem ok_569 :
    enumTryVal 10 40 7 [5, 6] 0 9 (enumDegDPAux 10 outR inBClq embReqs 40 7) = true :=
  pruned_ok.2.2.2.1

theorem ok_8 :
    enumTryVal 10 40 9 [] 0 8 (enumDegDPAux 10 outR inBClq embReqs 40 9) = true :=
  pruned_ok.2.2.2.2

theorem ok_555569 :
    enumTryVal 10 40 4 [5, 5, 5, 5, 6] 17 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_5555755 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 7, 5] 22 5 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555756 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 7, 5] 22 6 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555757 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 7, 5] 22 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555758 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 7, 5] 22 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555759 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 7, 5] 22 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555575 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 5, 5, 7, 5] 22 = true :=
  enumDegDPAux_of_vals p_5555755 p_5555756 p_5555757 p_5555758 p_5555759

private theorem p_555576 :
    enumTryVal 10 40 4 [5, 5, 5, 5, 7] 16 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_555577 :
    enumTryVal 10 40 4 [5, 5, 5, 5, 7] 16 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_555578 :
    enumTryVal 10 40 4 [5, 5, 5, 5, 7] 16 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_555579 :
    enumTryVal 10 40 4 [5, 5, 5, 5, 7] 16 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem aux_55557 :
    enumDegDPAux 10 outR inBClq embReqs 40 5 [5, 5, 5, 5, 7] 16 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555575) p_555576 p_555577 p_555578 p_555579

theorem ok_55557 :
    enumTryVal 10 40 5 [5, 5, 5, 5] 12 7 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true :=
  (enumTryVal_of_cont aux_55557)

private theorem p_55565555 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 5, 5] 28 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_555655565 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 5, 5, 6] 33 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_5556555665 :
    enumTryVal 10 40 0 [5, 5, 5, 6, 5, 5, 5, 6, 6] 38 5 (enumDegDPAux 10 outR inBClq embReqs 40 0) = true := by
  decide +kernel

private theorem p_5556555666 :
    enumTryVal 10 40 0 [5, 5, 5, 6, 5, 5, 5, 6, 6] 38 6 (enumDegDPAux 10 outR inBClq embReqs 40 0) = true := by
  decide +kernel

private theorem p_5556555667 :
    enumTryVal 10 40 0 [5, 5, 5, 6, 5, 5, 5, 6, 6] 38 7 (enumDegDPAux 10 outR inBClq embReqs 40 0) = true := by
  decide +kernel

private theorem p_5556555668 :
    enumTryVal 10 40 0 [5, 5, 5, 6, 5, 5, 5, 6, 6] 38 8 (enumDegDPAux 10 outR inBClq embReqs 40 0) = true := by
  decide +kernel

private theorem p_5556555669 :
    enumTryVal 10 40 0 [5, 5, 5, 6, 5, 5, 5, 6, 6] 38 9 (enumDegDPAux 10 outR inBClq embReqs 40 0) = true := by
  decide +kernel

private theorem aux_555655566 :
    enumDegDPAux 10 outR inBClq embReqs 40 1 [5, 5, 5, 6, 5, 5, 5, 6, 6] 38 = true :=
  enumDegDPAux_of_vals p_5556555665 p_5556555666 p_5556555667 p_5556555668 p_5556555669

private theorem p_555655567 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 5, 5, 6] 33 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555655568 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 5, 5, 6] 33 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555655569 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 5, 5, 6] 33 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_55565556 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 5, 5, 6, 5, 5, 5, 6] 33 = true :=
  enumDegDPAux_of_vals p_555655565 (enumTryVal_of_cont aux_555655566) p_555655567 p_555655568 p_555655569

private theorem p_55565557 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 5, 5] 28 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565558 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 5, 5] 28 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565559 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 5, 5] 28 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5556555 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 6, 5, 5, 5] 28 = true :=
  enumDegDPAux_of_vals p_55565555 (enumTryVal_of_cont aux_55565556) p_55565557 p_55565558 p_55565559

theorem ok_5556555 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 5] 22 5 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true :=
  (enumTryVal_of_cont aux_5556555)

private theorem p_5556755 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 7, 5] 19 5 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556756 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 7, 5] 19 6 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556757 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 7, 5] 19 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556758 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 7, 5] 19 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556759 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 7, 5] 19 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555675 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 5, 6, 7, 5] 19 = true :=
  enumDegDPAux_of_vals p_5556755 p_5556756 p_5556757 p_5556758 p_5556759

private theorem p_555676 :
    enumTryVal 10 40 4 [5, 5, 5, 6, 7] 14 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_555677 :
    enumTryVal 10 40 4 [5, 5, 5, 6, 7] 14 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_555678 :
    enumTryVal 10 40 4 [5, 5, 5, 6, 7] 14 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_555679 :
    enumTryVal 10 40 4 [5, 5, 5, 6, 7] 14 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem aux_55567 :
    enumDegDPAux 10 outR inBClq embReqs 40 5 [5, 5, 5, 6, 7] 14 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555675) p_555676 p_555677 p_555678 p_555679

theorem ok_55567 :
    enumTryVal 10 40 5 [5, 5, 5, 6] 11 7 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true :=
  (enumTryVal_of_cont aux_55567)

theorem ok_55569 :
    enumTryVal 10 40 5 [5, 5, 5, 6] 11 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

theorem ok_5565658 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 6, 5] 21 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

theorem ok_556569 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 6] 15 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_5565855 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 8, 5] 18 5 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565856 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 8, 5] 18 6 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565857 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 8, 5] 18 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565858 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 8, 5] 18 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565859 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 8, 5] 18 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_556585 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 6, 5, 8, 5] 18 = true :=
  enumDegDPAux_of_vals p_5565855 p_5565856 p_5565857 p_5565858 p_5565859

private theorem p_556586 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 8] 14 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_556587 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 8] 14 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_556588 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 8] 14 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_556589 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 8] 14 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem aux_55658 :
    enumDegDPAux 10 outR inBClq embReqs 40 5 [5, 5, 6, 5, 8] 14 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_556585) p_556586 p_556587 p_556588 p_556589

theorem ok_55658 :
    enumTryVal 10 40 5 [5, 5, 6, 5] 11 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true :=
  (enumTryVal_of_cont aux_55658)

private theorem p_5566655 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 6, 5] 19 5 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_55666565 :
    enumTryVal 10 40 2 [5, 5, 6, 6, 6, 5, 6] 23 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55666566 :
    enumTryVal 10 40 2 [5, 5, 6, 6, 6, 5, 6] 23 6 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55666567 :
    enumTryVal 10 40 2 [5, 5, 6, 6, 6, 5, 6] 23 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55666568 :
    enumTryVal 10 40 2 [5, 5, 6, 6, 6, 5, 6] 23 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55666569 :
    enumTryVal 10 40 2 [5, 5, 6, 6, 6, 5, 6] 23 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5566656 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 6, 6, 6, 5, 6] 23 = true :=
  enumDegDPAux_of_vals p_55666565 p_55666566 p_55666567 p_55666568 p_55666569

private theorem p_5566657 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 6, 5] 19 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566658 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 6, 5] 19 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566659 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 6, 5] 19 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_556665 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 6, 6, 6, 5] 19 = true :=
  enumDegDPAux_of_vals p_5566655 (enumTryVal_of_cont aux_5566656) p_5566657 p_5566658 p_5566659

private theorem p_5566665 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 6, 6] 18 5 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566666 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 6, 6] 18 6 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566667 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 6, 6] 18 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566668 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 6, 6] 18 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566669 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 6, 6] 18 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_556666 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 6, 6, 6, 6] 18 = true :=
  enumDegDPAux_of_vals p_5566665 p_5566666 p_5566667 p_5566668 p_5566669

private theorem p_556667 :
    enumTryVal 10 40 4 [5, 5, 6, 6, 6] 14 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_556668 :
    enumTryVal 10 40 4 [5, 5, 6, 6, 6] 14 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_556669 :
    enumTryVal 10 40 4 [5, 5, 6, 6, 6] 14 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem aux_55666 :
    enumDegDPAux 10 outR inBClq embReqs 40 5 [5, 5, 6, 6, 6] 14 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_556665) (enumTryVal_of_cont aux_556666) p_556667 p_556668 p_556669

theorem ok_55666 :
    enumTryVal 10 40 5 [5, 5, 6, 6] 10 6 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true :=
  (enumTryVal_of_cont aux_55666)

private theorem p_55675 :
    enumTryVal 10 40 5 [5, 5, 6, 7] 8 5 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

private theorem p_55676 :
    enumTryVal 10 40 5 [5, 5, 6, 7] 8 6 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

private theorem p_55677 :
    enumTryVal 10 40 5 [5, 5, 6, 7] 8 7 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

private theorem p_55678 :
    enumTryVal 10 40 5 [5, 5, 6, 7] 8 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

private theorem p_55679 :
    enumTryVal 10 40 5 [5, 5, 6, 7] 8 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

private theorem aux_5567 :
    enumDegDPAux 10 outR inBClq embReqs 40 6 [5, 5, 6, 7] 8 = true :=
  enumDegDPAux_of_vals p_55675 p_55676 p_55677 p_55678 p_55679

theorem ok_5567 :
    enumTryVal 10 40 6 [5, 5, 6] 5 7 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true :=
  (enumTryVal_of_cont aux_5567)

theorem ok_56567 :
    enumTryVal 10 40 5 [5, 6, 5, 6] 10 7 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

end H9D10
