import SignedH9Deg09_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555555 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 5] 36 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5555568 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 5, 6] 46 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5556575 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 5, 7] 40 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5556576 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 5, 7] 40 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5556577 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 5, 7] 40 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_555759 : enumTryValSigned 9 60 3 [5, 5, 5, 7, 5] 32 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5566556 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 5] 40 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5566659 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 6, 5] 38 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556756 : enumTryValSigned 9 60 3 [5, 5, 6, 7, 5] 26 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5568 : enumTryValSigned 9 60 5 [5, 5, 6] 10 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_55755758 : enumTryValSigned 9 60 1 [5, 5, 7, 5, 5, 7, 5] 48 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_56566667 : enumTryValSigned 9 60 1 [5, 6, 5, 6, 6, 6, 6] 46 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_56566669 : enumTryValSigned 9 60 1 [5, 6, 5, 6, 6, 6, 6] 46 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_56569 : enumTryValSigned 9 60 4 [5, 6, 5, 6] 20 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5666665 : enumTryValSigned 9 60 2 [5, 6, 6, 6, 6, 6] 34 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel

end SignedH9D09_583
