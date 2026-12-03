import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555669 : enumTryValSigned 8 40 1 [5, 5, 5, 5, 6, 6] 46 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_555575 : enumTryValSigned 8 40 2 [5, 5, 5, 5, 7] 32 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_555766 : enumTryValSigned 8 40 2 [5, 5, 5, 7, 6] 32 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_555858 : enumTryValSigned 8 40 2 [5, 5, 5, 8, 5] 28 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5567565 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 6] 36 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575859 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 8, 5] 34 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56667658 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 7, 6, 5] 46 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_56778 : enumTryValSigned 8 40 3 [5, 6, 7, 7] 16 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_575769 : enumTryValSigned 8 40 2 [5, 7, 5, 7, 6] 30 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_6667 : enumTryValSigned 8 40 4 [6, 6, 6] 10 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel

end SignedH9D08
