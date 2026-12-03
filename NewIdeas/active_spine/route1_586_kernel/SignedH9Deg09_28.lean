import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555566 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 5, 6] 46 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5555669 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 6, 6] 44 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556656667 : enumTryValSigned 9 60 0 [5, 5, 6, 6, 5, 6, 6, 6] 56 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_556666558 : enumTryValSigned 9 60 0 [5, 5, 6, 6, 6, 6, 5, 5] 56 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_556667 : enumTryValSigned 9 60 3 [5, 5, 6, 6, 6] 28 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_556756 : enumTryValSigned 9 60 3 [5, 5, 6, 7, 5] 26 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_557557558 : enumTryValSigned 9 60 0 [5, 5, 7, 5, 5, 7, 5, 5] 56 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_55755758 : enumTryValSigned 9 60 1 [5, 5, 7, 5, 5, 7, 5] 48 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55767 : enumTryValSigned 9 60 4 [5, 5, 7, 6] 18 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_565666668 : enumTryValSigned 9 60 0 [5, 6, 5, 6, 6, 6, 6, 6] 54 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_56566669 : enumTryValSigned 9 60 1 [5, 6, 5, 6, 6, 6, 6] 46 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel

end SignedH9D09
