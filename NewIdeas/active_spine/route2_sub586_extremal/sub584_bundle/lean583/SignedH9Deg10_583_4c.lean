import SignedH9Deg10_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55755 : enumTryValSigned 10 80 5 [5, 5, 7, 5] 20 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55756 : enumTryValSigned 10 80 5 [5, 5, 7, 5] 20 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55757 : enumTryValSigned 10 80 5 [5, 5, 7, 5] 20 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55758 : enumTryValSigned 10 80 5 [5, 5, 7, 5] 20 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55759 : enumTryValSigned 10 80 5 [5, 5, 7, 5] 20 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55765 : enumTryValSigned 10 80 5 [5, 5, 7, 6] 18 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55766 : enumTryValSigned 10 80 5 [5, 5, 7, 6] 18 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55767 : enumTryValSigned 10 80 5 [5, 5, 7, 6] 18 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55768 : enumTryValSigned 10 80 5 [5, 5, 7, 6] 18 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55769 : enumTryValSigned 10 80 5 [5, 5, 7, 6] 18 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel

end SignedH9D10_583
