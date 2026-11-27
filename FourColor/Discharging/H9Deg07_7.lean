import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

theorem ok_5698 : enumTryVal 7 10 3 [5, 6, 9] 3 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_55669 : enumTryVal 7 10 2 [5, 5, 6, 6] 10 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56678 : enumTryVal 7 10 2 [5, 6, 6, 7] 7 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55678 : enumTryVal 7 10 2 [5, 5, 6, 7] 8 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56759 : enumTryVal 7 10 2 [5, 6, 7, 5] 8 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55688 : enumTryVal 7 10 2 [5, 5, 6, 8] 8 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55569 : enumTryVal 7 10 2 [5, 5, 5, 6] 11 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55698 : enumTryVal 7 10 2 [5, 5, 6, 9] 8 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55557 : enumTryVal 7 10 2 [5, 5, 5, 5] 12 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56675 : enumTryVal 7 10 2 [5, 6, 6, 7] 7 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56576 : enumTryVal 7 10 2 [5, 6, 5, 7] 9 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55775 : enumTryVal 7 10 2 [5, 5, 7, 7] 7 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56775 : enumTryVal 7 10 2 [5, 6, 7, 7] 6 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55787 : enumTryVal 7 10 2 [5, 5, 7, 8] 7 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56756 : enumTryVal 7 10 2 [5, 6, 7, 5] 8 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_66667 : enumTryVal 7 10 2 [6, 6, 6, 6] 8 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56699 : enumTryVal 7 10 2 [5, 6, 6, 9] 7 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57676 : enumTryVal 7 10 2 [5, 7, 6, 7] 5 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55655 : enumTryVal 7 10 2 [5, 5, 6, 5] 11 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56658 : enumTryVal 7 10 2 [5, 6, 6, 5] 10 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_66666 : enumTryVal 7 10 2 [6, 6, 6, 6] 8 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56858 : enumTryVal 7 10 2 [5, 6, 8, 5] 3 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56585 : enumTryVal 7 10 2 [5, 6, 5, 8] 9 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57678 : enumTryVal 7 10 2 [5, 7, 6, 7] 5 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57687 : enumTryVal 7 10 2 [5, 7, 6, 8] 5 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_5759 : enumTryVal 7 10 3 [5, 7, 5] 6 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_56868 : enumTryVal 7 10 2 [5, 6, 8, 6] 3 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56888 : enumTryVal 7 10 2 [5, 6, 8, 8] 4 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_6668 : enumTryVal 7 10 3 [6, 6, 6] 4 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_56978 : enumTryVal 7 10 2 [5, 6, 9, 7] 3 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_5779 : enumTryVal 7 10 3 [5, 7, 7] 3 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel

end H9D07
