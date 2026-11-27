import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

theorem ok_55677 : enumTryVal 8 20 3 [5, 5, 6, 7] 8 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_555657 : enumTryVal 8 20 2 [5, 5, 5, 6, 5] 17 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556577 : enumTryVal 8 20 2 [5, 5, 6, 5, 7] 14 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555669 : enumTryVal 8 20 2 [5, 5, 5, 6, 6] 16 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556659 : enumTryVal 8 20 2 [5, 5, 6, 6, 5] 15 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_576 : enumTryVal 8 20 5 [5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true := by decide +kernel
theorem ok_555568 : enumTryVal 8 20 2 [5, 5, 5, 5, 6] 17 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55759 : enumTryVal 8 20 3 [5, 5, 7, 5] 10 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_56669 : enumTryVal 8 20 3 [5, 6, 6, 6] 9 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_556595 : enumTryVal 8 20 2 [5, 5, 6, 5, 9] 14 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_565756 : enumTryVal 8 20 2 [5, 6, 5, 7, 5] 15 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555766 : enumTryVal 8 20 2 [5, 5, 5, 7, 6] 15 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557575 : enumTryVal 8 20 2 [5, 5, 7, 5, 7] 12 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566576 : enumTryVal 8 20 2 [5, 6, 6, 5, 7] 13 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566667 : enumTryVal 8 20 2 [5, 6, 6, 6, 6] 13 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556579 : enumTryVal 8 20 2 [5, 5, 6, 5, 7] 14 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556668 : enumTryVal 8 20 2 [5, 5, 6, 6, 6] 14 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_56767 : enumTryVal 8 20 3 [5, 6, 7, 6] 7 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_556759 : enumTryVal 8 20 2 [5, 5, 6, 7, 5] 13 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_567576 : enumTryVal 8 20 2 [5, 6, 7, 5, 7] 10 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556587 : enumTryVal 8 20 2 [5, 5, 6, 5, 8] 14 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557577 : enumTryVal 8 20 2 [5, 5, 7, 5, 7] 12 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556678 : enumTryVal 8 20 2 [5, 5, 6, 6, 7] 12 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_565767 : enumTryVal 8 20 2 [5, 6, 5, 7, 6] 14 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555687 : enumTryVal 8 20 2 [5, 5, 5, 6, 8] 14 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_559 : enumTryVal 8 20 5 [5, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true := by decide +kernel
theorem ok_56679 : enumTryVal 8 20 3 [5, 6, 6, 7] 7 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_566767 : enumTryVal 8 20 2 [5, 6, 6, 7, 6] 11 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556559 : enumTryVal 8 20 2 [5, 5, 6, 5, 5] 16 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55768 : enumTryVal 8 20 3 [5, 5, 7, 6] 9 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_556697 : enumTryVal 8 20 2 [5, 5, 6, 6, 9] 12 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557586 : enumTryVal 8 20 2 [5, 5, 7, 5, 8] 12 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555777 : enumTryVal 8 20 2 [5, 5, 5, 7, 7] 13 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555859 : enumTryVal 8 20 2 [5, 5, 5, 8, 5] 14 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_56578 : enumTryVal 8 20 3 [5, 6, 5, 7] 9 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_55859 : enumTryVal 8 20 3 [5, 5, 8, 5] 8 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_577 : enumTryVal 8 20 5 [5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true := by decide +kernel

end H9D08
