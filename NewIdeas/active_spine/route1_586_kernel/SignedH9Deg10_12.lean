import SignedH9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55555568 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 5, 6] 58 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5555566669 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 6, 6, 6, 6] 72 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_5555569 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 6] 46 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55556665 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 6, 6, 6] 52 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555577 : enumTryValSigned 10 80 4 [5, 5, 5, 5, 7] 32 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55565658 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 6, 5] 54 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55565755 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 7, 5] 52 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5556578 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 5, 7] 40 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5556659 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 6, 5] 42 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555667 : enumTryValSigned 10 80 4 [5, 5, 5, 6, 6] 32 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_556565656 : enumTryValSigned 10 80 1 [5, 5, 6, 5, 6, 5, 6, 5] 62 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_556655 : enumTryValSigned 10 80 4 [5, 5, 6, 6, 5] 30 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_5656657 : enumTryValSigned 10 80 3 [5, 6, 5, 6, 6, 5] 40 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel

end SignedH9D10
