import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555676 : enumTryValSigned 8 40 2 [5, 5, 5, 6, 7] 30 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_555767 : enumTryValSigned 8 40 2 [5, 5, 5, 7, 6] 32 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5566665 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 6, 6] 42 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5566769 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 7, 6] 38 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5576666 : enumTryValSigned 8 40 1 [5, 5, 7, 6, 6, 6] 36 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_565669 : enumTryValSigned 8 40 2 [5, 6, 5, 6, 6] 34 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56666669 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 6, 6, 6] 52 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_566767 : enumTryValSigned 8 40 2 [5, 6, 6, 7, 6] 28 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5757577 : enumTryValSigned 8 40 1 [5, 7, 5, 7, 5, 7] 36 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_575759 : enumTryValSigned 8 40 2 [5, 7, 5, 7, 5] 32 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5757667 : enumTryValSigned 8 40 1 [5, 7, 5, 7, 6, 6] 36 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_575769 : enumTryValSigned 8 40 2 [5, 7, 5, 7, 6] 30 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_6668 : enumTryValSigned 8 40 4 [6, 6, 6] 10 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel

end SignedH9D08_583
