import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55559 : enumTryValSigned 9 60 4 [5, 5, 5, 5] 24 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_55655668 : enumTryValSigned 9 60 1 [5, 5, 6, 5, 5, 6, 6] 52 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55665767 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 7, 6] 46 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5575577 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 5, 7] 36 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_565657 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 5] 32 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5656665 : enumTryValSigned 9 60 2 [5, 6, 5, 6, 6, 6] 38 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_565757 : enumTryValSigned 9 60 3 [5, 6, 5, 7, 5] 30 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5665667 : enumTryValSigned 9 60 2 [5, 6, 6, 5, 6, 6] 38 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_566567 : enumTryValSigned 9 60 3 [5, 6, 6, 5, 6] 28 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_566568 : enumTryValSigned 9 60 3 [5, 6, 6, 5, 6] 28 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel

end SignedH9D09
