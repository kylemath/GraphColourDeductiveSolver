import SignedH9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D07
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55765 : enumTryValSigned 7 20 2 [5, 5, 7, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_56699 : enumTryValSigned 7 20 2 [5, 6, 6, 9] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_56756 : enumTryValSigned 7 20 2 [5, 6, 7, 5] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_5676759 : enumTryValSigned 7 20 0 [5, 6, 7, 6, 7, 5] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_567676 : enumTryValSigned 7 20 1 [5, 6, 7, 6, 7] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_567756 : enumTryValSigned 7 20 1 [5, 6, 7, 7, 5] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_56786 : enumTryValSigned 7 20 2 [5, 6, 7, 8] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_69 : enumTryValSigned 7 20 5 [6] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 5) = true := by decide +kernel
theorem ok_7 : enumTryValSigned 7 20 6 [] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 6) = true := by decide +kernel

end SignedH9D07
