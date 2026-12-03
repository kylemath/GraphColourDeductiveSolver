import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555676 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 6, 7] 40 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_555569 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 6] 34 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5555756 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 7, 5] 44 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_555669 : enumTryValSigned 9 60 3 [5, 5, 5, 6, 6] 32 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_555679 : enumTryValSigned 9 60 3 [5, 5, 5, 6, 7] 28 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5557569 : enumTryValSigned 9 60 2 [5, 5, 5, 7, 5, 6] 38 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5558 : enumTryValSigned 9 60 5 [5, 5, 5] 12 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_556666666 : enumTryValSigned 9 60 0 [5, 5, 6, 6, 6, 6, 6, 6] 52 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_56566667 : enumTryValSigned 9 60 1 [5, 6, 5, 6, 6, 6, 6] 46 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_56568 : enumTryValSigned 9 60 4 [5, 6, 5, 6] 20 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_56668 : enumTryValSigned 9 60 4 [5, 6, 6, 6] 18 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel

end SignedH9D09
