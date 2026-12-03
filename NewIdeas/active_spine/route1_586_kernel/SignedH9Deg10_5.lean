import SignedH9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555555 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 5] 48 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55555565 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 5, 6] 58 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555555669 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 5, 6, 6] 68 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5555658 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 6, 5] 46 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5555668 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 6, 6] 44 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555655668 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 5, 6, 6] 64 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55565657 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 6, 5] 54 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5565657 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 6, 5] 42 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5565665 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 6, 6] 40 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_556657 : enumTryValSigned 10 80 4 [5, 5, 6, 6, 5] 30 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55666 : enumTryValSigned 10 80 5 [5, 5, 6, 6] 20 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_5656658 : enumTryValSigned 10 80 3 [5, 6, 5, 6, 6, 5] 40 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel

end SignedH9D10
