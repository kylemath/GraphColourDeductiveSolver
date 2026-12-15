import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5556667 : enumTryValSigned 8 40 1 [5, 5, 5, 6, 6, 6] 44 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_556569 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 6] 32 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5566667 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 6, 6] 42 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5566677 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 6, 7] 38 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_557587 : enumTryValSigned 8 40 2 [5, 5, 7, 5, 8] 26 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_565668 : enumTryValSigned 8 40 2 [5, 6, 5, 6, 6] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56666666 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 6, 6, 6] 52 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_56666668 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 6, 6, 6] 52 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_56775 : enumTryValSigned 8 40 3 [5, 6, 7, 7] 16 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_57575758 : enumTryValSigned 8 40 0 [5, 7, 5, 7, 5, 7, 5] 50 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_575768 : enumTryValSigned 8 40 2 [5, 7, 5, 7, 6] 30 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_666669 : enumTryValSigned 8 40 2 [6, 6, 6, 6, 6] 30 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel

end SignedH9D08_583
