import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555759 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 7, 5] 44 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55565667 : enumTryValSigned 9 60 1 [5, 5, 5, 6, 5, 6, 6] 52 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55565769 : enumTryValSigned 9 60 1 [5, 5, 5, 6, 5, 7, 6] 50 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5556579 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 5, 7] 40 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_555659 : enumTryValSigned 9 60 3 [5, 5, 5, 6, 5] 34 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_557567 : enumTryValSigned 9 60 3 [5, 5, 7, 5, 6] 26 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_565666657 : enumTryValSigned 9 60 0 [5, 6, 5, 6, 6, 6, 6, 5] 56 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_5658 : enumTryValSigned 9 60 5 [5, 6, 5] 12 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_566566667 : enumTryValSigned 9 60 0 [5, 6, 6, 5, 6, 6, 6, 6] 54 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_56657 : enumTryValSigned 9 60 4 [5, 6, 6, 5] 20 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_56665668 : enumTryValSigned 9 60 1 [5, 6, 6, 6, 5, 6, 6] 46 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel

end SignedH9D09
