import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555769 : enumTryValSigned 8 40 2 [5, 5, 5, 7, 6] 32 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5567577 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 7] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55679 : enumTryValSigned 8 40 3 [5, 5, 6, 7] 18 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5579 : enumTryValSigned 8 40 4 [5, 5, 7] 8 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_5666679 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 6, 7] 38 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_566669 : enumTryValSigned 8 40 2 [5, 6, 6, 6, 6] 32 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5666757 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 7, 5] 40 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_566765 : enumTryValSigned 8 40 2 [5, 6, 6, 7, 6] 28 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_57575759 : enumTryValSigned 8 40 0 [5, 7, 5, 7, 5, 7, 5] 50 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_57576667 : enumTryValSigned 8 40 0 [5, 7, 5, 7, 6, 6, 6] 46 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5759 : enumTryValSigned 8 40 4 [5, 7, 5] 14 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_5767 : enumTryValSigned 8 40 4 [5, 7, 6] 12 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel

end SignedH9D08_583
