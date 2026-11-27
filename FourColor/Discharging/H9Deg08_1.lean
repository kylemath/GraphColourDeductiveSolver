import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

theorem ok_55856 : enumTryVal 8 20 3 [5, 5, 8, 5] 8 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_555659 : enumTryVal 8 20 2 [5, 5, 5, 6, 5] 17 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_56568 : enumTryVal 8 20 3 [5, 6, 5, 6] 10 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_556576 : enumTryVal 8 20 2 [5, 5, 6, 5, 7] 14 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_565666 : enumTryVal 8 20 2 [5, 6, 5, 6, 6] 15 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555676 : enumTryVal 8 20 2 [5, 5, 5, 6, 7] 14 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566567 : enumTryVal 8 20 2 [5, 6, 6, 5, 6] 14 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555569 : enumTryVal 8 20 2 [5, 5, 5, 5, 6] 17 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566656 : enumTryVal 8 20 2 [5, 6, 6, 6, 5] 14 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555759 : enumTryVal 8 20 2 [5, 5, 5, 7, 5] 16 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_565657 : enumTryVal 8 20 2 [5, 6, 5, 6, 5] 16 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555576 : enumTryVal 8 20 2 [5, 5, 5, 5, 7] 16 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556676 : enumTryVal 8 20 2 [5, 5, 6, 6, 7] 12 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_565676 : enumTryVal 8 20 2 [5, 6, 5, 6, 7] 13 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55678 : enumTryVal 8 20 3 [5, 5, 6, 7] 8 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_555695 : enumTryVal 8 20 2 [5, 5, 5, 6, 9] 14 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556586 : enumTryVal 8 20 2 [5, 5, 6, 5, 8] 14 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566676 : enumTryVal 8 20 2 [5, 6, 6, 6, 7] 11 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556695 : enumTryVal 8 20 2 [5, 5, 6, 6, 9] 12 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_565658 : enumTryVal 8 20 2 [5, 6, 5, 6, 5] 16 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55579 : enumTryVal 8 20 3 [5, 5, 5, 7] 10 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_556599 : enumTryVal 8 20 2 [5, 5, 6, 5, 9] 14 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555696 : enumTryVal 8 20 2 [5, 5, 5, 6, 9] 14 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557667 : enumTryVal 8 20 2 [5, 5, 7, 6, 6] 11 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_56695 : enumTryVal 8 20 3 [5, 6, 6, 9] 7 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_566759 : enumTryVal 8 20 2 [5, 6, 6, 7, 5] 12 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555769 : enumTryVal 8 20 2 [5, 5, 5, 7, 6] 15 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_5586 : enumTryVal 8 20 4 [5, 5, 8] 4 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by decide +kernel
theorem ok_555698 : enumTryVal 8 20 2 [5, 5, 5, 6, 9] 14 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556699 : enumTryVal 8 20 2 [5, 5, 6, 6, 9] 12 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_567577 : enumTryVal 8 20 2 [5, 6, 7, 5, 7] 10 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55855 : enumTryVal 8 20 3 [5, 5, 8, 5] 8 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_567578 : enumTryVal 8 20 2 [5, 6, 7, 5, 7] 10 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_565768 : enumTryVal 8 20 2 [5, 6, 5, 7, 6] 14 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555778 : enumTryVal 8 20 2 [5, 5, 5, 7, 7] 13 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55588 : enumTryVal 8 20 3 [5, 5, 5, 8] 10 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_56768 : enumTryVal 8 20 3 [5, 6, 7, 6] 7 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel

end H9D08
