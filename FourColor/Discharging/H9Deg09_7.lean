import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_556565 : enumTryVal 9 30 3 [5, 5, 6, 5, 6] 15 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555575 : enumTryVal 9 30 3 [5, 5, 5, 5, 7] 16 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555756 : enumTryVal 9 30 3 [5, 5, 5, 7, 5] 16 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555765 : enumTryVal 9 30 3 [5, 5, 5, 7, 6] 15 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_5568 : enumTryVal 9 30 5 [5, 5, 6] 5 8 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := by decide +kernel
theorem ok_55766 : enumTryVal 9 30 4 [5, 5, 7, 6] 9 6 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_565756 : enumTryVal 9 30 3 [5, 6, 5, 7, 5] 15 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555569 : enumTryVal 9 30 3 [5, 5, 5, 5, 6] 17 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_55669 : enumTryVal 9 30 4 [5, 5, 6, 6] 10 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_555669 : enumTryVal 9 30 3 [5, 5, 5, 6, 6] 16 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_565676 : enumTryVal 9 30 3 [5, 6, 5, 6, 7] 13 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555767 : enumTryVal 9 30 3 [5, 5, 5, 7, 6] 15 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_55559 : enumTryVal 9 30 4 [5, 5, 5, 5] 12 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_55759 : enumTryVal 9 30 4 [5, 5, 7, 5] 10 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_55679 : enumTryVal 9 30 4 [5, 5, 6, 7] 8 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_555858 : enumTryVal 9 30 3 [5, 5, 5, 8, 5] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel

end H9D09
