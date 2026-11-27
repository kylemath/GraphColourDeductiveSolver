import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

theorem ok_5658 : enumTryVal 8 20 4 [5, 6, 5] 6 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by decide +kernel
theorem ok_555656 : enumTryVal 8 20 2 [5, 5, 5, 6, 5] 17 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556569 : enumTryVal 8 20 2 [5, 5, 6, 5, 6] 15 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555667 : enumTryVal 8 20 2 [5, 5, 5, 6, 6] 16 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556657 : enumTryVal 8 20 2 [5, 5, 6, 6, 5] 15 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566566 : enumTryVal 8 20 2 [5, 6, 6, 5, 6] 14 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556757 : enumTryVal 8 20 2 [5, 5, 6, 7, 5] 13 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_568 : enumTryVal 8 20 5 [5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true := by decide +kernel
theorem ok_555557 : enumTryVal 8 20 2 [5, 5, 5, 5, 5] 18 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555757 : enumTryVal 8 20 2 [5, 5, 5, 7, 5] 16 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557566 : enumTryVal 8 20 2 [5, 5, 7, 5, 6] 13 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566675 : enumTryVal 8 20 2 [5, 6, 6, 6, 7] 11 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557656 : enumTryVal 8 20 2 [5, 5, 7, 6, 5] 12 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_56766 : enumTryVal 8 20 3 [5, 6, 7, 6] 7 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_57576 : enumTryVal 8 20 3 [5, 7, 5, 7] 8 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_565765 : enumTryVal 8 20 2 [5, 6, 5, 7, 6] 14 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_565668 : enumTryVal 8 20 2 [5, 6, 5, 6, 6] 15 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555679 : enumTryVal 8 20 2 [5, 5, 5, 6, 7] 14 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556558 : enumTryVal 8 20 2 [5, 5, 6, 5, 5] 16 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557558 : enumTryVal 8 20 2 [5, 5, 7, 5, 5] 14 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555686 : enumTryVal 8 20 2 [5, 5, 5, 6, 8] 14 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556588 : enumTryVal 8 20 2 [5, 5, 6, 5, 8] 14 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566665 : enumTryVal 8 20 2 [5, 6, 6, 6, 6] 13 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566669 : enumTryVal 8 20 2 [5, 6, 6, 6, 6] 13 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55698 : enumTryVal 8 20 3 [5, 5, 6, 9] 8 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_565758 : enumTryVal 8 20 2 [5, 6, 5, 7, 5] 15 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555689 : enumTryVal 8 20 2 [5, 5, 5, 6, 8] 14 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556696 : enumTryVal 8 20 2 [5, 5, 6, 6, 9] 12 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_5678 : enumTryVal 8 20 4 [5, 6, 7] 3 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by decide +kernel
theorem ok_565659 : enumTryVal 8 20 2 [5, 6, 5, 6, 5] 16 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556769 : enumTryVal 8 20 2 [5, 5, 6, 7, 6] 12 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557588 : enumTryVal 8 20 2 [5, 5, 7, 5, 8] 12 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_56689 : enumTryVal 8 20 3 [5, 6, 6, 8] 7 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_557669 : enumTryVal 8 20 2 [5, 5, 7, 6, 6] 11 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566768 : enumTryVal 8 20 2 [5, 6, 6, 7, 6] 11 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566579 : enumTryVal 8 20 2 [5, 6, 6, 5, 7] 13 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel

end H9D08
