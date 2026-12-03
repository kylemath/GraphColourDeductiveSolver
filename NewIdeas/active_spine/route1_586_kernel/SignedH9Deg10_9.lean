import SignedH9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555556668 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 5, 6, 6, 6] 76 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_5555568 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 6] 46 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5555656 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 6, 5] 46 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5555657 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 6, 5] 46 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55565558 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 5] 56 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55565567 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 6] 54 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5556567 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 5, 6] 42 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5556569 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 5, 6] 42 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5556658 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 6, 5] 42 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555669 : enumTryValSigned 10 80 4 [5, 5, 5, 6, 6] 32 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55665665 : enumTryValSigned 10 80 2 [5, 5, 6, 6, 5, 6, 6] 48 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_56565667 : enumTryValSigned 10 80 2 [5, 6, 5, 6, 5, 6, 6] 50 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5666 : enumTryValSigned 10 80 6 [5, 6, 6] 10 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel

end SignedH9D10
