import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555569 : enumTryValSigned 8 40 2 [5, 5, 5, 5, 6] 34 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556588 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 8] 30 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5566757 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 7, 5] 40 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56577 : enumTryValSigned 8 40 3 [5, 6, 5, 7] 20 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_56666667 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 6, 6, 6] 52 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_566769 : enumTryValSigned 8 40 2 [5, 6, 6, 7, 6] 28 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5675767 : enumTryValSigned 8 40 1 [5, 6, 7, 5, 7, 6] 36 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5757668 : enumTryValSigned 8 40 1 [5, 7, 5, 7, 6, 6] 36 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_575767 : enumTryValSigned 8 40 2 [5, 7, 5, 7, 6] 30 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_66666669 : enumTryValSigned 8 40 0 [6, 6, 6, 6, 6, 6, 6] 50 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_66667 : enumTryValSigned 8 40 3 [6, 6, 6, 6] 20 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel

end SignedH9D08_583
