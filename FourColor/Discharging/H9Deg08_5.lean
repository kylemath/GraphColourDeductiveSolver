import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

theorem ok_55695 : enumTryVal 8 20 3 [5, 5, 6, 9] 8 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_555655 : enumTryVal 8 20 2 [5, 5, 5, 6, 5] 17 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556568 : enumTryVal 8 20 2 [5, 5, 6, 5, 6] 15 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555666 : enumTryVal 8 20 2 [5, 5, 5, 6, 6] 16 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556656 : enumTryVal 8 20 2 [5, 5, 6, 6, 5] 15 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_56569 : enumTryVal 8 20 3 [5, 6, 5, 6] 10 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_556756 : enumTryVal 8 20 2 [5, 5, 6, 7, 5] 13 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_56765 : enumTryVal 8 20 3 [5, 6, 7, 6] 7 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_555555 : enumTryVal 8 20 2 [5, 5, 5, 5, 5] 18 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555756 : enumTryVal 8 20 2 [5, 5, 5, 7, 5] 16 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557557 : enumTryVal 8 20 2 [5, 5, 7, 5, 5] 14 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566657 : enumTryVal 8 20 2 [5, 6, 6, 6, 5] 14 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557585 : enumTryVal 8 20 2 [5, 5, 7, 5, 8] 12 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_567575 : enumTryVal 8 20 2 [5, 6, 7, 5, 7] 10 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_57575 : enumTryVal 8 20 3 [5, 7, 5, 7] 8 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_55776 : enumTryVal 8 20 3 [5, 5, 7, 7] 7 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_557665 : enumTryVal 8 20 2 [5, 5, 7, 6, 6] 11 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555678 : enumTryVal 8 20 2 [5, 5, 5, 6, 7] 14 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555857 : enumTryVal 8 20 2 [5, 5, 5, 8, 5] 14 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55697 : enumTryVal 8 20 3 [5, 5, 6, 9] 8 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_6 : enumTryVal 8 20 7 [] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 7) = true := by decide +kernel
theorem ok_56658 : enumTryVal 8 20 3 [5, 6, 6, 5] 10 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_556767 : enumTryVal 8 20 2 [5, 5, 6, 7, 6] 12 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566668 : enumTryVal 8 20 2 [5, 6, 6, 6, 6] 13 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55689 : enumTryVal 8 20 3 [5, 5, 6, 8] 8 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_565679 : enumTryVal 8 20 2 [5, 6, 5, 6, 7] 13 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555688 : enumTryVal 8 20 2 [5, 5, 5, 6, 8] 14 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556686 : enumTryVal 8 20 2 [5, 5, 6, 6, 8] 12 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_56697 : enumTryVal 8 20 3 [5, 6, 6, 9] 7 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_55858 : enumTryVal 8 20 3 [5, 5, 8, 5] 8 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_556768 : enumTryVal 8 20 2 [5, 5, 6, 7, 6] 12 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55587 : enumTryVal 8 20 3 [5, 5, 5, 8] 10 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_56688 : enumTryVal 8 20 3 [5, 6, 6, 8] 7 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_557668 : enumTryVal 8 20 2 [5, 5, 7, 6, 6] 11 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566658 : enumTryVal 8 20 2 [5, 6, 6, 6, 5] 14 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566578 : enumTryVal 8 20 2 [5, 6, 6, 5, 7] 13 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel

end H9D08
