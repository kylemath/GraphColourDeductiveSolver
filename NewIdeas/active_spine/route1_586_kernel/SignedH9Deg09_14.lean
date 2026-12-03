import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555565 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 5, 6] 46 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5555577 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 5, 7] 44 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_555565 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 6] 34 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55565666 : enumTryValSigned 9 60 1 [5, 5, 5, 6, 5, 6, 6] 52 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5565567 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 5, 6] 42 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565757 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 7, 5] 40 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565767 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 7, 6] 38 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55665569 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 5, 6] 50 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55665668 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 6, 6] 48 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5566669 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 6, 6] 36 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_557576 : enumTryValSigned 9 60 3 [5, 5, 7, 5, 7] 24 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel

end SignedH9D09
