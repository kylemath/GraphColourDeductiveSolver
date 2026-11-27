import H9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D10
open DampedB2Core H9CircularDP

theorem ok_555555 : enumTryVal 10 40 4 [5, 5, 5, 5, 5] 18 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_556565 : enumTryVal 10 40 4 [5, 5, 6, 5, 6] 15 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_556575 : enumTryVal 10 40 4 [5, 5, 6, 5, 7] 14 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_5567 : enumTryVal 10 40 6 [5, 5, 6] 5 7 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := by decide +kernel
theorem ok_555756 : enumTryVal 10 40 4 [5, 5, 5, 7, 5] 16 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_55576 : enumTryVal 10 40 5 [5, 5, 5, 7] 10 6 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by decide +kernel
theorem ok_555658 : enumTryVal 10 40 4 [5, 5, 5, 6, 5] 17 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_5665 : enumTryVal 10 40 6 [5, 6, 6] 5 5 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := by decide +kernel
theorem ok_5657 : enumTryVal 10 40 6 [5, 6, 5] 6 7 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := by decide +kernel
theorem ok_556658 : enumTryVal 10 40 4 [5, 5, 6, 6, 5] 15 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_556577 : enumTryVal 10 40 4 [5, 5, 6, 5, 7] 14 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_555577 : enumTryVal 10 40 4 [5, 5, 5, 5, 7] 16 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_55569 : enumTryVal 10 40 5 [5, 5, 5, 6] 11 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by decide +kernel
theorem ok_556569 : enumTryVal 10 40 4 [5, 5, 6, 5, 6] 15 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel

end H9D10
