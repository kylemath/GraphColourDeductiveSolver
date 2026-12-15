import SignedH9Deg10_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555555755 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 5, 7, 5] 68 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555555757 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 5, 7, 5] 68 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555555759 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 5, 7, 5] 68 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5555567 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 6] 46 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5555665 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 6, 6] 44 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5555669 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 6, 6] 44 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55565565 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 6] 54 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555655665 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 5, 6, 6] 64 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55565567 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 6] 54 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555656569 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 6, 5, 6] 62 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55565657 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 6, 5] 54 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55565758 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 7, 5] 52 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5556578 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 5, 7] 40 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5556655567 : enumTryValSigned 10 80 0 [5, 5, 5, 6, 6, 5, 5, 5, 6] 74 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_556565658 : enumTryValSigned 10 80 1 [5, 5, 6, 5, 6, 5, 6, 5] 62 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5565665 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 6, 6] 40 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5565667 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 6, 6] 40 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5565758 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 7, 5] 40 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55665656 : enumTryValSigned 10 80 2 [5, 5, 6, 6, 5, 6, 5] 50 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel

end SignedH9D10_583
