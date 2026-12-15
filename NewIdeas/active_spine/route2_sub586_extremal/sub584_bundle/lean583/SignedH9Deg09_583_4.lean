import SignedH9Deg09_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5555566 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 5, 6] 46 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55555768 : enumTryValSigned 9 60 1 [5, 5, 5, 5, 5, 7, 6] 54 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_555566 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 6] 34 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_555666667 : enumTryValSigned 9 60 0 [5, 5, 5, 6, 6, 6, 6, 6] 56 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_5565565 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 5, 6] 42 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556559 : enumTryValSigned 9 60 3 [5, 5, 6, 5, 5] 32 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5565669 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 6, 6] 40 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55659 : enumTryValSigned 9 60 4 [5, 5, 6, 5] 22 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_55666658 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 6, 6, 5] 46 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55666667 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 6, 6, 6] 44 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55666668 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 6, 6, 6] 44 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55755757 : enumTryValSigned 9 60 1 [5, 5, 7, 5, 5, 7, 5] 48 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_565656 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 5] 32 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_56566666 : enumTryValSigned 9 60 1 [5, 6, 5, 6, 6, 6, 6] 46 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5665668 : enumTryValSigned 9 60 2 [5, 6, 6, 5, 6, 6] 38 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_566567 : enumTryValSigned 9 60 3 [5, 6, 6, 5, 6] 28 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel

end SignedH9D09_583
