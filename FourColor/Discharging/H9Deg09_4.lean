import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_555665 : enumTryVal 9 30 3 [5, 5, 5, 6, 6] 16 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555675 : enumTryVal 9 30 3 [5, 5, 5, 6, 7] 14 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556657 : enumTryVal 9 30 3 [5, 5, 6, 6, 5] 15 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555667 : enumTryVal 9 30 3 [5, 5, 5, 6, 6] 16 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_55755 : enumTryVal 9 30 4 [5, 5, 7, 5] 10 5 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_558 : enumTryVal 9 30 6 [5, 5] 0 8 (enumDegDPAux 9 outR inBClq embReqs 30 6) = true := by decide +kernel
theorem ok_557656 : enumTryVal 9 30 3 [5, 5, 7, 6, 5] 12 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_56667 : enumTryVal 9 30 4 [5, 6, 6, 6] 9 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_556659 : enumTryVal 9 30 3 [5, 5, 6, 6, 5] 15 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_565757 : enumTryVal 9 30 3 [5, 6, 5, 7, 5] 15 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556558 : enumTryVal 9 30 3 [5, 5, 6, 5, 5] 16 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556669 : enumTryVal 9 30 3 [5, 5, 6, 6, 6] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_557568 : enumTryVal 9 30 3 [5, 5, 7, 5, 6] 13 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555559 : enumTryVal 9 30 3 [5, 5, 5, 5, 5] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556598 : enumTryVal 9 30 3 [5, 5, 6, 5, 9] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_6 : enumTryVal 9 30 8 [] 0 6 (enumDegDPAux 9 outR inBClq embReqs 30 8) = true := by decide +kernel

end H9D09
