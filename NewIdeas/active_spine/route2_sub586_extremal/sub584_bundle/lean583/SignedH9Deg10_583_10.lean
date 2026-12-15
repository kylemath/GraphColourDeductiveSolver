import SignedH9Deg10_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5555656 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 6, 5] 46 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5555667 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 6, 6] 44 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555568 : enumTryValSigned 10 80 4 [5, 5, 5, 5, 6] 34 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_555569 : enumTryValSigned 10 80 4 [5, 5, 5, 5, 6] 34 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_5555758 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 7, 5] 44 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555577 : enumTryValSigned 10 80 4 [5, 5, 5, 5, 7] 32 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55565557 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 5] 56 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555655668 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 5, 6, 6] 64 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555656566 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 6, 5, 6] 62 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5556666 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 6, 6] 40 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5557555 : enumTryValSigned 10 80 3 [5, 5, 5, 7, 5, 5] 40 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5565656566 : enumTryValSigned 10 80 0 [5, 5, 6, 5, 6, 5, 6, 5, 6] 70 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_5565656569 : enumTryValSigned 10 80 0 [5, 5, 6, 5, 6, 5, 6, 5, 6] 70 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_5565668 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 6, 6] 40 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55665657 : enumTryValSigned 10 80 2 [5, 5, 6, 6, 5, 6, 5] 50 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_556656658 : enumTryValSigned 10 80 1 [5, 5, 6, 6, 5, 6, 6, 5] 58 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5656658 : enumTryValSigned 10 80 3 [5, 6, 5, 6, 6, 5] 40 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5657 : enumTryValSigned 10 80 6 [5, 6, 5] 12 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel

end SignedH9D10_583
