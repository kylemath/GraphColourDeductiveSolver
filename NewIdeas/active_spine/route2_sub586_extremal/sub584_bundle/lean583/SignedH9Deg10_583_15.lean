import SignedH9Deg10_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55555565 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 5, 6] 58 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555555665 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 5, 6, 6] 68 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5555556668 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 5, 6, 6, 6] 76 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_55555576 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 5, 7] 56 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5556555669 : enumTryValSigned 10 80 0 [5, 5, 5, 6, 5, 5, 5, 6, 6] 76 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_555655759 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 5, 7, 5] 64 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555665567 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 6, 5, 5, 6] 62 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555665655 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 6, 5, 6, 5] 62 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555665666 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 6, 5, 6, 6] 60 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5556658 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 6, 5] 42 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55568 : enumTryValSigned 10 80 5 [5, 5, 5, 6] 22 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_556655 : enumTryValSigned 10 80 4 [5, 5, 6, 6, 5] 30 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_556657 : enumTryValSigned 10 80 4 [5, 5, 6, 6, 5] 30 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_556665 : enumTryValSigned 10 80 4 [5, 5, 6, 6, 6] 28 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55667 : enumTryValSigned 10 80 5 [5, 5, 6, 6] 20 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_5568 : enumTryValSigned 10 80 6 [5, 5, 6] 10 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel
theorem ok_56565666 : enumTryValSigned 10 80 2 [5, 6, 5, 6, 5, 6, 6] 50 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_565657 : enumTryValSigned 10 80 4 [5, 6, 5, 6, 5] 32 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel

end SignedH9D10_583
