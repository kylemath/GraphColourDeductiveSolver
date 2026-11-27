import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

theorem ok_55658 : enumTryVal 7 10 2 [5, 5, 6, 5] 11 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55667 : enumTryVal 7 10 2 [5, 5, 6, 6] 10 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56669 : enumTryVal 7 10 2 [5, 6, 6, 6] 9 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55676 : enumTryVal 7 10 2 [5, 5, 6, 7] 8 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56757 : enumTryVal 7 10 2 [5, 6, 7, 5] 8 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55686 : enumTryVal 7 10 2 [5, 5, 6, 8] 8 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_5758 : enumTryVal 7 10 3 [5, 7, 5] 6 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_56696 : enumTryVal 7 10 2 [5, 6, 6, 9] 7 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55758 : enumTryVal 7 10 2 [5, 5, 7, 5] 10 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55576 : enumTryVal 7 10 2 [5, 5, 5, 7] 10 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55768 : enumTryVal 7 10 2 [5, 5, 7, 6] 9 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_5786 : enumTryVal 7 10 3 [5, 7, 8] 3 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_55578 : enumTryVal 7 10 2 [5, 5, 5, 7] 10 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55785 : enumTryVal 7 10 2 [5, 5, 7, 8] 7 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56697 : enumTryVal 7 10 2 [5, 6, 6, 9] 7 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57666 : enumTryVal 7 10 2 [5, 7, 6, 6] 7 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55799 : enumTryVal 7 10 2 [5, 5, 7, 9] 7 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56966 : enumTryVal 7 10 2 [5, 6, 9, 6] 3 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55558 : enumTryVal 7 10 2 [5, 5, 5, 5] 12 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55859 : enumTryVal 7 10 2 [5, 5, 8, 5] 8 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56967 : enumTryVal 7 10 2 [5, 6, 9, 6] 3 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56665 : enumTryVal 7 10 2 [5, 6, 6, 6] 9 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_5588 : enumTryVal 7 10 3 [5, 5, 8] 4 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_56976 : enumTryVal 7 10 2 [5, 6, 9, 7] 3 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56895 : enumTryVal 7 10 2 [5, 6, 8, 9] 4 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56965 : enumTryVal 7 10 2 [5, 6, 9, 6] 3 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55559 : enumTryVal 7 10 2 [5, 5, 5, 5] 12 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56879 : enumTryVal 7 10 2 [5, 6, 8, 7] 4 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57689 : enumTryVal 7 10 2 [5, 7, 6, 8] 5 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55855 : enumTryVal 7 10 2 [5, 5, 8, 5] 8 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56979 : enumTryVal 7 10 2 [5, 6, 9, 7] 3 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel

end H9D07
