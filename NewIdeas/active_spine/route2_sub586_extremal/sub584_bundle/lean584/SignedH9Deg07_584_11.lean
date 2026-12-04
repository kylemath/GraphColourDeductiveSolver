import SignedH9Deg07_584Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D07_584
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub584

theorem ok_566666 : enumTryValSigned 7 20 1 [5, 6, 6, 6, 6] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_56669 : enumTryValSigned 7 20 2 [5, 6, 6, 6] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_56699 : enumTryValSigned 7 20 2 [5, 6, 6, 9] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_57678 : enumTryValSigned 7 20 2 [5, 7, 6, 7] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_5776677 : enumTryValSigned 7 20 0 [5, 7, 7, 6, 6, 7] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_5776679 : enumTryValSigned 7 20 0 [5, 7, 7, 6, 6, 7] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_578 : enumTryValSigned 7 20 4 [5, 7] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 4) = true := by decide +kernel
theorem ok_6676679 : enumTryValSigned 7 20 0 [6, 6, 7, 6, 6, 7] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_667679 : enumTryValSigned 7 20 1 [6, 6, 7, 6, 7] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel

end SignedH9D07_584
