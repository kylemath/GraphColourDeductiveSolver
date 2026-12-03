import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5567568 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 6] 36 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5567665 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 6, 6] 34 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575768 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 6] 38 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_557677 : enumTryValSigned 8 40 2 [5, 5, 7, 6, 7] 22 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_565667 : enumTryValSigned 8 40 2 [5, 6, 5, 6, 6] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_566669 : enumTryValSigned 8 40 2 [5, 6, 6, 6, 6] 32 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5676679 : enumTryValSigned 8 40 1 [5, 6, 7, 6, 6, 7] 30 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_57575758 : enumTryValSigned 8 40 0 [5, 7, 5, 7, 5, 7, 5] 50 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_575758 : enumTryValSigned 8 40 2 [5, 7, 5, 7, 5] 32 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_6666669 : enumTryValSigned 8 40 1 [6, 6, 6, 6, 6, 6] 40 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel

end SignedH9D08
