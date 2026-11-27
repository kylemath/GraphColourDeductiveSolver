import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_555566 : enumTryVal 9 30 3 [5, 5, 5, 5, 6] 17 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556656 : enumTryVal 9 30 3 [5, 5, 6, 6, 5] 15 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556666 : enumTryVal 9 30 3 [5, 5, 6, 6, 6] 14 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_566566 : enumTryVal 9 30 3 [5, 6, 6, 5, 6] 14 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555659 : enumTryVal 9 30 3 [5, 5, 5, 6, 5] 17 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_5667 : enumTryVal 9 30 5 [5, 6, 6] 5 7 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := by decide +kernel
theorem ok_556765 : enumTryVal 9 30 3 [5, 5, 6, 7, 6] 12 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_566567 : enumTryVal 9 30 3 [5, 6, 6, 5, 6] 14 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_557567 : enumTryVal 9 30 3 [5, 5, 7, 5, 6] 13 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555577 : enumTryVal 9 30 3 [5, 5, 5, 5, 7] 16 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556579 : enumTryVal 9 30 3 [5, 5, 6, 5, 7] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555679 : enumTryVal 9 30 3 [5, 5, 5, 6, 7] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_55767 : enumTryVal 9 30 4 [5, 5, 7, 6] 9 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_555578 : enumTryVal 9 30 3 [5, 5, 5, 5, 7] 16 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556599 : enumTryVal 9 30 3 [5, 5, 6, 5, 9] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555768 : enumTryVal 9 30 3 [5, 5, 5, 7, 6] 15 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel

end H9D09
