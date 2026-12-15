import SignedH9Deg10_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55555668 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 6, 6] 56 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5555568 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 6] 46 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5555575659 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 7, 5, 6, 5] 74 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_55556668 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 6, 6, 6] 52 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55565757 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 7, 5] 52 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5556657 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 6, 5] 42 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5556668 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 6, 6] 40 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55577 : enumTryValSigned 10 80 5 [5, 5, 5, 7] 20 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_556556657 : enumTryValSigned 10 80 1 [5, 5, 6, 5, 5, 6, 6, 5] 62 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5565658 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 6, 5] 42 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_556576 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 7] 28 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_556577 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 7] 28 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_556578 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 7] 28 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55658 : enumTryValSigned 10 80 5 [5, 5, 6, 5] 22 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_565656656 : enumTryValSigned 10 80 1 [5, 6, 5, 6, 5, 6, 6, 5] 60 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5656567 : enumTryValSigned 10 80 3 [5, 6, 5, 6, 5, 6] 40 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_565658 : enumTryValSigned 10 80 4 [5, 6, 5, 6, 5] 32 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_5656657 : enumTryValSigned 10 80 3 [5, 6, 5, 6, 6, 5] 40 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_565666 : enumTryValSigned 10 80 4 [5, 6, 5, 6, 6] 30 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel

end SignedH9D10_583
