import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

theorem ok_555556 : enumTryVal 8 20 2 [5, 5, 5, 5, 5] 18 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555565 : enumTryVal 8 20 2 [5, 5, 5, 5, 6] 17 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556567 : enumTryVal 8 20 2 [5, 5, 6, 5, 6] 15 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555665 : enumTryVal 8 20 2 [5, 5, 5, 6, 6] 16 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556585 : enumTryVal 8 20 2 [5, 5, 6, 5, 8] 14 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_565667 : enumTryVal 8 20 2 [5, 6, 5, 6, 6] 15 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556665 : enumTryVal 8 20 2 [5, 5, 6, 6, 6] 14 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556765 : enumTryVal 8 20 2 [5, 5, 6, 7, 6] 12 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_565665 : enumTryVal 8 20 2 [5, 6, 5, 6, 6] 15 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555755 : enumTryVal 8 20 2 [5, 5, 5, 7, 5] 16 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55696 : enumTryVal 8 20 3 [5, 5, 6, 9] 8 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_56577 : enumTryVal 8 20 3 [5, 6, 5, 7] 9 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_5559 : enumTryVal 8 20 4 [5, 5, 5] 6 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by decide +kernel
theorem ok_557666 : enumTryVal 8 20 2 [5, 5, 7, 6, 6] 11 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555685 : enumTryVal 8 20 2 [5, 5, 5, 6, 8] 14 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555578 : enumTryVal 8 20 2 [5, 5, 5, 5, 7] 16 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566575 : enumTryVal 8 20 2 [5, 6, 6, 5, 7] 13 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555855 : enumTryVal 8 20 2 [5, 5, 5, 8, 5] 14 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556655 : enumTryVal 8 20 2 [5, 5, 6, 6, 5] 15 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_5578 : enumTryVal 8 20 4 [5, 5, 7] 4 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by decide +kernel
theorem ok_555776 : enumTryVal 8 20 2 [5, 5, 5, 7, 7] 13 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556589 : enumTryVal 8 20 2 [5, 5, 6, 5, 8] 14 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_56686 : enumTryVal 8 20 3 [5, 6, 6, 8] 7 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_566758 : enumTryVal 8 20 2 [5, 6, 6, 7, 5] 12 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55699 : enumTryVal 8 20 3 [5, 5, 6, 9] 8 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_565759 : enumTryVal 8 20 2 [5, 6, 5, 7, 5] 15 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555697 : enumTryVal 8 20 2 [5, 5, 5, 6, 9] 14 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557658 : enumTryVal 8 20 2 [5, 5, 7, 6, 5] 12 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_5679 : enumTryVal 8 20 4 [5, 6, 7] 3 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by decide +kernel
theorem ok_566678 : enumTryVal 8 20 2 [5, 6, 6, 6, 7] 11 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557578 : enumTryVal 8 20 2 [5, 5, 7, 5, 7] 12 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557589 : enumTryVal 8 20 2 [5, 5, 7, 5, 8] 12 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_56698 : enumTryVal 8 20 3 [5, 6, 6, 9] 7 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_55778 : enumTryVal 8 20 3 [5, 5, 7, 7] 7 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_566769 : enumTryVal 8 20 2 [5, 6, 6, 7, 6] 11 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_56659 : enumTryVal 8 20 3 [5, 6, 6, 5] 10 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel

end H9D08
