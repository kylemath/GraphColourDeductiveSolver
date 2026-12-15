import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555669 : enumTryValSigned 8 40 2 [5, 5, 5, 6, 6] 34 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556567 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 6] 32 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5565769 : enumTryValSigned 8 40 1 [5, 5, 6, 5, 7, 6] 42 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5566759 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 7, 5] 40 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575776 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 7] 34 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_565666 : enumTryValSigned 8 40 2 [5, 6, 5, 6, 6] 34 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5665766 : enumTryValSigned 8 40 1 [5, 6, 6, 5, 7, 6] 42 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5666669 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 6, 6] 42 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_566756 : enumTryValSigned 8 40 2 [5, 6, 6, 7, 5] 30 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5667578 : enumTryValSigned 8 40 1 [5, 6, 6, 7, 5, 7] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56768 : enumTryValSigned 8 40 3 [5, 6, 7, 6] 18 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_666668 : enumTryValSigned 8 40 2 [6, 6, 6, 6, 6] 30 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel

end SignedH9D08_583
