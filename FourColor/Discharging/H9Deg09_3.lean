import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_555656 : enumTryVal 9 30 3 [5, 5, 5, 6, 5] 17 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556665 : enumTryVal 9 30 3 [5, 5, 6, 6, 6] 14 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556585 : enumTryVal 9 30 3 [5, 5, 6, 5, 8] 14 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_557565 : enumTryVal 9 30 3 [5, 5, 7, 5, 6] 13 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_55568 : enumTryVal 9 30 4 [5, 5, 5, 6] 11 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_556667 : enumTryVal 9 30 3 [5, 5, 6, 6, 6] 14 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_557575 : enumTryVal 9 30 3 [5, 5, 7, 5, 7] 12 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_565667 : enumTryVal 9 30 3 [5, 6, 5, 6, 6] 15 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555856 : enumTryVal 9 30 3 [5, 5, 5, 8, 5] 14 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_5577 : enumTryVal 9 30 5 [5, 5, 7] 4 7 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := by decide +kernel
theorem ok_557657 : enumTryVal 9 30 3 [5, 5, 7, 6, 5] 12 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555678 : enumTryVal 9 30 3 [5, 5, 5, 6, 7] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_557658 : enumTryVal 9 30 3 [5, 5, 7, 6, 5] 12 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_5658 : enumTryVal 9 30 5 [5, 6, 5] 6 8 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := by decide +kernel
theorem ok_56658 : enumTryVal 9 30 4 [5, 6, 6, 5] 10 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_565759 : enumTryVal 9 30 3 [5, 6, 5, 7, 5] 15 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel

end H9D09
