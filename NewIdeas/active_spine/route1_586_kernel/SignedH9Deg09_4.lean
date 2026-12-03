import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555665 : enumTryValSigned 9 60 3 [5, 5, 5, 6, 6] 32 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_555666668 : enumTryValSigned 9 60 0 [5, 5, 5, 6, 6, 6, 6, 6] 56 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_5565755 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 7, 5] 40 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55659 : enumTryValSigned 9 60 4 [5, 5, 6, 5] 22 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_55665765 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 7, 6] 46 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_556758 : enumTryValSigned 9 60 3 [5, 5, 6, 7, 5] 26 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5575756 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 7, 5] 36 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_565666659 : enumTryValSigned 9 60 0 [5, 6, 5, 6, 6, 6, 6, 5] 56 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_565666666 : enumTryValSigned 9 60 0 [5, 6, 5, 6, 6, 6, 6, 6] 54 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_565759 : enumTryValSigned 9 60 3 [5, 6, 5, 7, 5] 30 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_566566669 : enumTryValSigned 9 60 0 [5, 6, 6, 5, 6, 6, 6, 6] 54 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel

end SignedH9D09
