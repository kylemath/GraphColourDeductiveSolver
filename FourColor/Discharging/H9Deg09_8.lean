import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_556556 : enumTryVal 9 30 3 [5, 5, 6, 5, 5] 16 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555657 : enumTryVal 9 30 3 [5, 5, 5, 6, 5] 17 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556675 : enumTryVal 9 30 3 [5, 5, 6, 6, 7] 12 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555658 : enumTryVal 9 30 3 [5, 5, 5, 6, 5] 17 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556755 : enumTryVal 9 30 3 [5, 5, 6, 7, 5] 13 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_565675 : enumTryVal 9 30 3 [5, 6, 5, 6, 7] 13 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_56576 : enumTryVal 9 30 4 [5, 6, 5, 7] 9 6 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_556595 : enumTryVal 9 30 3 [5, 5, 6, 5, 9] 14 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_55677 : enumTryVal 9 30 4 [5, 5, 6, 7] 8 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_555758 : enumTryVal 9 30 3 [5, 5, 5, 7, 5] 16 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_566667 : enumTryVal 9 30 3 [5, 6, 6, 6, 6] 13 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556767 : enumTryVal 9 30 3 [5, 5, 6, 7, 6] 12 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_55578 : enumTryVal 9 30 4 [5, 5, 5, 7] 10 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_565668 : enumTryVal 9 30 3 [5, 6, 5, 6, 6] 15 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_565658 : enumTryVal 9 30 3 [5, 6, 5, 6, 5] 16 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_5559 : enumTryVal 9 30 5 [5, 5, 5] 6 9 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := by decide +kernel

end H9D09
