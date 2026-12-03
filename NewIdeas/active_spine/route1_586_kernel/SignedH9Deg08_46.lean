import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555669 : enumTryValSigned 8 40 2 [5, 5, 5, 6, 6] 34 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556569 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 6] 32 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5565767 : enumTryValSigned 8 40 1 [5, 5, 6, 5, 7, 6] 42 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5566669 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 6, 6] 42 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5566758 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 7, 5] 40 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56577 : enumTryValSigned 8 40 3 [5, 6, 5, 7] 20 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5659 : enumTryValSigned 8 40 4 [5, 6, 5] 14 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_5666757 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 7, 5] 40 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56667669 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 7, 6, 6] 44 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel

end SignedH9D08
