import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55689 : enumTryValSigned 8 40 3 [5, 5, 6, 8] 18 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5575778 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 7] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5658 : enumTryValSigned 8 40 4 [5, 6, 5] 14 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_566568 : enumTryValSigned 8 40 2 [5, 6, 6, 5, 6] 32 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5665757 : enumTryValSigned 8 40 1 [5, 6, 6, 5, 7, 5] 44 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5665765 : enumTryValSigned 8 40 1 [5, 6, 6, 5, 7, 6] 42 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5666668 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 6, 6] 42 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5666769 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 7, 6] 38 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56677 : enumTryValSigned 8 40 3 [5, 6, 6, 7] 18 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_567575 : enumTryValSigned 8 40 2 [5, 6, 7, 5, 7] 24 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel

end SignedH9D08
