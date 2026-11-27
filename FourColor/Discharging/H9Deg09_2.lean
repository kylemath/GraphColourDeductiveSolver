import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_555655 : enumTryVal 9 30 3 [5, 5, 5, 6, 5] 17 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555755 : enumTryVal 9 30 3 [5, 5, 5, 7, 5] 16 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_565665 : enumTryVal 9 30 3 [5, 6, 5, 6, 6] 15 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556655 : enumTryVal 9 30 3 [5, 5, 6, 6, 5] 15 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_557566 : enumTryVal 9 30 3 [5, 5, 7, 5, 6] 13 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555676 : enumTryVal 9 30 3 [5, 5, 5, 6, 7] 14 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556757 : enumTryVal 9 30 3 [5, 5, 6, 7, 5] 13 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_55577 : enumTryVal 9 30 4 [5, 5, 5, 7] 10 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_555558 : enumTryVal 9 30 3 [5, 5, 5, 5, 5] 18 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_557576 : enumTryVal 9 30 3 [5, 5, 7, 5, 7] 12 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556758 : enumTryVal 9 30 3 [5, 5, 6, 7, 5] 13 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556677 : enumTryVal 9 30 3 [5, 5, 6, 6, 7] 12 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556759 : enumTryVal 9 30 3 [5, 5, 6, 7, 5] 13 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_56577 : enumTryVal 9 30 4 [5, 6, 5, 7] 9 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_566569 : enumTryVal 9 30 3 [5, 6, 6, 5, 6] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_557659 : enumTryVal 9 30 3 [5, 5, 7, 6, 5] 12 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel

end H9D09
