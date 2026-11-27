import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

private theorem p_55557655 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 7, 6, 5] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55557656 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 7, 6, 5] 24 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55557657 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 7, 6, 5] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55557658 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 7, 6, 5] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55557659 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 7, 6, 5] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5555765 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 5, 7, 6, 5] 24 = true :=
  enumDegDPAux_of_vals p_55557655 p_55557656 p_55557657 p_55557658 p_55557659

private theorem p_55557665 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 7, 6, 6] 23 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55557666 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 7, 6, 6] 23 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55557667 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 7, 6, 6] 23 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55557668 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 7, 6, 6] 23 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55557669 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 7, 6, 6] 23 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5555766 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 5, 7, 6, 6] 23 = true :=
  enumDegDPAux_of_vals p_55557665 p_55557666 p_55557667 p_55557668 p_55557669

private theorem p_5555767 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 7, 6] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5555768 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 7, 6] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5555769 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 7, 6] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_555576 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 5, 7, 6] 21 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5555765) (enumTryVal_of_cont aux_5555766) p_5555767 p_5555768 p_5555769

theorem ok_555576 :
    enumTryVal 9 30 3 [5, 5, 5, 5, 7] 16 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_555576)

theorem ok_5556558 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 5] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_555685 :
    enumTryVal 9 30 3 [5, 5, 5, 6, 8] 14 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_555686 :
    enumTryVal 9 30 3 [5, 5, 5, 6, 8] 14 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_555687 :
    enumTryVal 9 30 3 [5, 5, 5, 6, 8] 14 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_555688 :
    enumTryVal 9 30 3 [5, 5, 5, 6, 8] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_555689 :
    enumTryVal 9 30 3 [5, 5, 5, 6, 8] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem aux_55568 :
    enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 6, 8] 14 = true :=
  enumDegDPAux_of_vals p_555685 p_555686 p_555687 p_555688 p_555689

theorem ok_55568 :
    enumTryVal 9 30 4 [5, 5, 5, 6] 11 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true :=
  (enumTryVal_of_cont aux_55568)

private theorem p_5557655 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 6, 5] 18 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55576565 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 6, 5, 6] 22 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55576566 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 6, 5, 6] 22 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55576567 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 6, 5, 6] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55576568 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 6, 5, 6] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55576569 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 6, 5, 6] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5557656 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 7, 6, 5, 6] 22 = true :=
  enumDegDPAux_of_vals p_55576565 p_55576566 p_55576567 p_55576568 p_55576569

private theorem p_5557657 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 6, 5] 18 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5557658 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 6, 5] 18 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5557659 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 6, 5] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_555765 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 7, 6, 5] 18 = true :=
  enumDegDPAux_of_vals p_5557655 (enumTryVal_of_cont aux_5557656) p_5557657 p_5557658 p_5557659

theorem ok_555765 :
    enumTryVal 9 30 3 [5, 5, 5, 7, 6] 15 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_555765)

theorem ok_5565565 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 5, 6] 21 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_55656667 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 6, 6] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

theorem ok_55656668 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 6, 6] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

theorem ok_5566579 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 5, 7] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5577 :
    enumTryVal 9 30 5 [5, 5, 7] 4 7 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := by
  decide +kernel

theorem ok_56566659 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 6, 5] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_566566655 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 6, 5] 28 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566566656 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 6, 5] 28 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566566657 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 6, 5] 28 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566566658 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 6, 5] 28 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566566659 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 6, 5] 28 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56656665 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 6, 5, 6, 6, 6, 5] 28 = true :=
  enumDegDPAux_of_vals p_566566655 p_566566656 p_566566657 p_566566658 p_566566659

theorem ok_56656665 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 6, 6] 23 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_56656665)

theorem ok_56656668 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 6, 6] 23 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56755 :
    enumTryVal 9 30 4 [5, 6, 7, 5] 8 5 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_56756 :
    enumTryVal 9 30 4 [5, 6, 7, 5] 8 6 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_56757 :
    enumTryVal 9 30 4 [5, 6, 7, 5] 8 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_56758 :
    enumTryVal 9 30 4 [5, 6, 7, 5] 8 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_56759 :
    enumTryVal 9 30 4 [5, 6, 7, 5] 8 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem aux_5675 :
    enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 6, 7, 5] 8 = true :=
  enumDegDPAux_of_vals p_56755 p_56756 p_56757 p_56758 p_56759

private theorem p_5676 :
    enumTryVal 9 30 5 [5, 6, 7] 3 6 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := by
  decide +kernel

private theorem p_5677 :
    enumTryVal 9 30 5 [5, 6, 7] 3 7 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := by
  decide +kernel

private theorem p_5678 :
    enumTryVal 9 30 5 [5, 6, 7] 3 8 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := by
  decide +kernel

private theorem p_5679 :
    enumTryVal 9 30 5 [5, 6, 7] 3 9 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := by
  decide +kernel

private theorem aux_567 :
    enumDegDPAux 9 outR inBClq embReqs 30 6 [5, 6, 7] 3 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5675) p_5676 p_5677 p_5678 p_5679

theorem ok_567 :
    enumTryVal 9 30 6 [5, 6] 0 7 (enumDegDPAux 9 outR inBClq embReqs 30 6) = true :=
  (enumTryVal_of_cont aux_567)

end H9D09
