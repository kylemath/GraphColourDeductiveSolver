import SignedH9Deg07_584Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D07_584
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub584

theorem ok_566676 : enumTryValSigned 7 20 1 [5, 6, 6, 6, 7] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_56765 : enumTryValSigned 7 20 2 [5, 6, 7, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_567668 : enumTryValSigned 7 20 1 [5, 6, 7, 6, 6] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_567769 : enumTryValSigned 7 20 1 [5, 6, 7, 7, 6] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_5766669 : enumTryValSigned 7 20 0 [5, 7, 6, 6, 6, 6] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_6666666 : enumTryValSigned 7 20 0 [6, 6, 6, 6, 6, 6] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_666669 : enumTryValSigned 7 20 1 [6, 6, 6, 6, 6] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_666768 : enumTryValSigned 7 20 1 [6, 6, 6, 7, 6] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_6676677 : enumTryValSigned 7 20 0 [6, 6, 7, 6, 6, 7] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel

end SignedH9D07_584
