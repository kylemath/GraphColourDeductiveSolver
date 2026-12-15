import SignedH9Deg09_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5555569 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 5, 6] 46 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55555766 : enumTryValSigned 9 60 1 [5, 5, 5, 5, 5, 7, 6] 54 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_555569 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 6] 34 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_555578 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 7] 32 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_555757 : enumTryValSigned 9 60 3 [5, 5, 5, 7, 5] 32 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5565567 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 5, 6] 42 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55665668 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 6, 6] 48 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55666659 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 6, 6, 5] 46 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_556667 : enumTryValSigned 9 60 3 [5, 5, 6, 6, 6] 28 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55677 : enumTryValSigned 9 60 4 [5, 5, 6, 7] 16 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_55755759 : enumTryValSigned 9 60 1 [5, 5, 7, 5, 5, 7, 5] 48 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_557565 : enumTryValSigned 9 60 3 [5, 5, 7, 5, 6] 26 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5575667 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 6, 6] 36 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_566568 : enumTryValSigned 9 60 3 [5, 6, 6, 5, 6] 28 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_567 : enumTryValSigned 9 60 6 [5, 6] 0 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 6) = true := by decide +kernel

end SignedH9D09_583
