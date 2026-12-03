import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555576 : enumTryValSigned 8 40 2 [5, 5, 5, 5, 7] 32 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556777 : enumTryValSigned 8 40 2 [5, 5, 6, 7, 7] 26 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55686 : enumTryValSigned 8 40 3 [5, 5, 6, 8] 18 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5575669 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 6, 6] 40 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5665759 : enumTryValSigned 8 40 1 [5, 6, 6, 5, 7, 5] 44 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56675757 : enumTryValSigned 8 40 0 [5, 6, 6, 7, 5, 7, 5] 48 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_56768 : enumTryValSigned 8 40 3 [5, 6, 7, 6] 18 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_57576669 : enumTryValSigned 8 40 0 [5, 7, 5, 7, 6, 6, 6] 46 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5757667 : enumTryValSigned 8 40 1 [5, 7, 5, 7, 6, 6] 36 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5759 : enumTryValSigned 8 40 4 [5, 7, 5] 14 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel

end SignedH9D08
