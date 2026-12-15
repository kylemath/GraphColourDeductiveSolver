import SignedH9Deg10_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55555669 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 6, 6] 56 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5555575657 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 7, 5, 6, 5] 74 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_5555655 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 6, 5] 46 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55565569 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 6] 54 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55565756 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 7, 5] 52 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555658 : enumTryValSigned 10 80 4 [5, 5, 5, 6, 5] 34 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_555665665 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 6, 5, 6, 6] 60 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55566658 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 6, 6, 5] 50 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5557557 : enumTryValSigned 10 80 3 [5, 5, 5, 7, 5, 5] 40 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5557558 : enumTryValSigned 10 80 3 [5, 5, 5, 7, 5, 5] 40 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_556558 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 5] 32 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_556565655 : enumTryValSigned 10 80 1 [5, 5, 6, 5, 6, 5, 6, 5] 62 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55656569 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 6, 5, 6] 50 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55656666 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 6, 6, 6] 48 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55656667 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 6, 6, 6] 48 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55656668 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 6, 6, 6] 48 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_556656657 : enumTryValSigned 10 80 1 [5, 5, 6, 6, 5, 6, 6, 5] 58 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_556658 : enumTryValSigned 10 80 4 [5, 5, 6, 6, 5] 30 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel

end SignedH9D10_583
