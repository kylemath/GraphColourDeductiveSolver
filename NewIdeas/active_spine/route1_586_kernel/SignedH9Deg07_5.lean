import SignedH9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D07
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55758 : enumTryValSigned 7 20 2 [5, 5, 7, 5] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_55777 : enumTryValSigned 7 20 2 [5, 5, 7, 7] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_5676758 : enumTryValSigned 7 20 0 [5, 6, 7, 6, 7, 5] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_575758 : enumTryValSigned 7 20 1 [5, 7, 5, 7, 5] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_5757758 : enumTryValSigned 7 20 0 [5, 7, 5, 7, 7, 5] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_577666 : enumTryValSigned 7 20 1 [5, 7, 7, 6, 6] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_577668 : enumTryValSigned 7 20 1 [5, 7, 7, 6, 6] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_6667668 : enumTryValSigned 7 20 0 [6, 6, 6, 7, 6, 6] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_8 : enumTryValSigned 7 20 6 [] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 6) = true := by decide +kernel

end SignedH9D07
