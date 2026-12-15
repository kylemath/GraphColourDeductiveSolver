import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55575 : enumTryValSigned 8 40 3 [5, 5, 5, 7] 20 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5566668 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 6, 6] 42 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5566758 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 7, 5] 40 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5566768 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 7, 6] 38 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5567557 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 5] 38 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5567667 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 6, 6] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575755 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 5] 40 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_557589 : enumTryValSigned 8 40 2 [5, 5, 7, 5, 8] 26 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56677 : enumTryValSigned 8 40 3 [5, 6, 6, 7] 18 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_56777 : enumTryValSigned 8 40 3 [5, 6, 7, 7] 16 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5679 : enumTryValSigned 8 40 4 [5, 6, 7] 8 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_5769 : enumTryValSigned 8 40 4 [5, 7, 6] 12 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel

end SignedH9D08_583
