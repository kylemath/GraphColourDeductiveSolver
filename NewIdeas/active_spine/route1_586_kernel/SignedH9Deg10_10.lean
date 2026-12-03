import SignedH9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55555569 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 5, 6] 58 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555555758 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 5, 7, 5] 68 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55555577 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 5, 7] 56 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5555565 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 6] 46 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555556667 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 6, 6, 6] 64 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55555669 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 6, 6] 56 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55555755 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 7, 5] 56 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555757 : enumTryValSigned 10 80 4 [5, 5, 5, 7, 5] 32 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_556557 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 5] 32 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_5565756 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 7, 5] 40 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5565757 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 7, 5] 40 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_558 : enumTryValSigned 10 80 7 [5, 5] 0 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 7) = true := by decide +kernel
theorem ok_5656656 : enumTryValSigned 10 80 3 [5, 6, 5, 6, 6, 5] 40 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5657 : enumTryValSigned 10 80 6 [5, 6, 5] 12 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel

end SignedH9D10
