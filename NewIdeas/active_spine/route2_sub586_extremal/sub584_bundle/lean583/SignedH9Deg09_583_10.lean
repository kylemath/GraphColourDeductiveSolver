import SignedH9Deg09_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55559 : enumTryValSigned 9 60 4 [5, 5, 5, 5] 24 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_555655 : enumTryValSigned 9 60 3 [5, 5, 5, 6, 5] 34 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_555658 : enumTryValSigned 9 60 3 [5, 5, 5, 6, 5] 34 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55569 : enumTryValSigned 9 60 4 [5, 5, 5, 6] 22 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_55576 : enumTryValSigned 9 60 4 [5, 5, 5, 7] 20 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_55577 : enumTryValSigned 9 60 4 [5, 5, 5, 7] 20 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_556579 : enumTryValSigned 9 60 3 [5, 5, 6, 5, 7] 28 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55658 : enumTryValSigned 9 60 4 [5, 5, 6, 5] 22 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_55666666 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 6, 6, 6] 44 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_56566668 : enumTryValSigned 9 60 1 [5, 6, 5, 6, 6, 6, 6] 46 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_565668 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 6] 30 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_56576 : enumTryValSigned 9 60 4 [5, 6, 5, 7] 18 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_566656 : enumTryValSigned 9 60 3 [5, 6, 6, 6, 5] 28 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_566667 : enumTryValSigned 9 60 3 [5, 6, 6, 6, 6] 26 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel

end SignedH9D09_583
