import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

theorem ok_55775 : enumTryVal 8 20 3 [5, 5, 7, 7] 7 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_555658 : enumTryVal 8 20 2 [5, 5, 5, 6, 5] 17 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_565656 : enumTryVal 8 20 2 [5, 6, 5, 6, 5] 16 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556565 : enumTryVal 8 20 2 [5, 5, 6, 5, 6] 15 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556666 : enumTryVal 8 20 2 [5, 5, 6, 6, 6] 14 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555567 : enumTryVal 8 20 2 [5, 5, 5, 5, 6] 17 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556675 : enumTryVal 8 20 2 [5, 5, 6, 6, 7] 12 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55857 : enumTryVal 8 20 3 [5, 5, 8, 5] 8 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_5677 : enumTryVal 8 20 4 [5, 6, 7] 3 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by decide +kernel
theorem ok_556755 : enumTryVal 8 20 2 [5, 5, 6, 7, 5] 13 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_565757 : enumTryVal 8 20 2 [5, 6, 5, 7, 5] 15 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555767 : enumTryVal 8 20 2 [5, 5, 5, 7, 6] 15 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557576 : enumTryVal 8 20 2 [5, 5, 7, 5, 7] 12 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_56677 : enumTryVal 8 20 3 [5, 6, 6, 7] 7 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_566757 : enumTryVal 8 20 2 [5, 6, 6, 7, 5] 12 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557565 : enumTryVal 8 20 2 [5, 5, 7, 5, 6] 13 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556669 : enumTryVal 8 20 2 [5, 5, 6, 6, 6] 14 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555558 : enumTryVal 8 20 2 [5, 5, 5, 5, 5] 18 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555856 : enumTryVal 8 20 2 [5, 5, 5, 8, 5] 14 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55687 : enumTryVal 8 20 3 [5, 5, 6, 8] 8 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_56759 : enumTryVal 8 20 3 [5, 6, 7, 5] 8 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_566568 : enumTryVal 8 20 2 [5, 6, 6, 5, 6] 14 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556679 : enumTryVal 8 20 2 [5, 5, 6, 6, 7] 12 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566569 : enumTryVal 8 20 2 [5, 6, 6, 5, 6] 14 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55688 : enumTryVal 8 20 3 [5, 5, 6, 8] 8 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_565678 : enumTryVal 8 20 2 [5, 6, 5, 6, 7] 13 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_5758 : enumTryVal 8 20 4 [5, 7, 5] 6 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by decide +kernel
theorem ok_56687 : enumTryVal 8 20 3 [5, 6, 6, 8] 7 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_556688 : enumTryVal 8 20 2 [5, 5, 6, 6, 8] 12 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55769 : enumTryVal 8 20 3 [5, 5, 7, 6] 9 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_556698 : enumTryVal 8 20 2 [5, 5, 6, 6, 9] 12 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_5659 : enumTryVal 8 20 4 [5, 6, 5] 6 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by decide +kernel
theorem ok_555858 : enumTryVal 8 20 2 [5, 5, 5, 8, 5] 14 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557587 : enumTryVal 8 20 2 [5, 5, 7, 5, 8] 12 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_56579 : enumTryVal 8 20 3 [5, 6, 5, 7] 9 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_5587 : enumTryVal 8 20 4 [5, 5, 8] 4 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by decide +kernel
theorem ok_58 : enumTryVal 8 20 6 [5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 6) = true := by decide +kernel

end H9D08
