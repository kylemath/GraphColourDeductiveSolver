import SignedH9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555665 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 6, 6] 44 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5556559 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 5, 5] 44 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55565655 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 6, 5] 54 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55567 : enumTryValSigned 10 80 5 [5, 5, 5, 6] 22 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55655665 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 5, 6, 6] 52 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5565567 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 5, 6] 42 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5565569 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 5, 6] 42 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5565659 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 6, 5] 42 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_556569 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 6] 30 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55658 : enumTryValSigned 10 80 5 [5, 5, 6, 5] 22 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_557 : enumTryValSigned 10 80 7 [5, 5] 0 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 7) = true := by decide +kernel
theorem ok_5656565 : enumTryValSigned 10 80 3 [5, 6, 5, 6, 5, 6] 40 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel

end SignedH9D10
