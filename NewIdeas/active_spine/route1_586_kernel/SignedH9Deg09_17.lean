import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555579 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 5, 7] 44 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5556565 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 5, 6] 42 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55565767 : enumTryValSigned 9 60 1 [5, 5, 5, 6, 5, 7, 6] 50 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_555658 : enumTryValSigned 9 60 3 [5, 5, 5, 6, 5] 34 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55577 : enumTryValSigned 9 60 4 [5, 5, 5, 7] 20 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_55676 : enumTryValSigned 9 60 4 [5, 5, 6, 7] 16 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_55759 : enumTryValSigned 9 60 4 [5, 5, 7, 5] 20 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_565675 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 7] 26 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_56576 : enumTryValSigned 9 60 4 [5, 6, 5, 7] 18 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_566566668 : enumTryValSigned 9 60 0 [5, 6, 6, 5, 6, 6, 6, 6] 54 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_5665668 : enumTryValSigned 9 60 2 [5, 6, 6, 5, 6, 6] 38 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel

end SignedH9D09
