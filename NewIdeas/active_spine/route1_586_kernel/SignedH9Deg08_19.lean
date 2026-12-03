import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555667 : enumTryValSigned 8 40 1 [5, 5, 5, 5, 6, 6] 46 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575776 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 7] 34 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5576668 : enumTryValSigned 8 40 1 [5, 5, 7, 6, 6, 6] 36 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_566569 : enumTryValSigned 8 40 2 [5, 6, 6, 5, 6] 32 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5665767 : enumTryValSigned 8 40 1 [5, 6, 6, 5, 7, 6] 42 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_567567 : enumTryValSigned 8 40 2 [5, 6, 7, 5, 6] 26 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5676667 : enumTryValSigned 8 40 1 [5, 6, 7, 6, 6, 6] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_57576668 : enumTryValSigned 8 40 0 [5, 7, 5, 7, 6, 6, 6] 46 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_57669 : enumTryValSigned 8 40 3 [5, 7, 6, 6] 18 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_6669 : enumTryValSigned 8 40 4 [6, 6, 6] 10 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel

end SignedH9D08
