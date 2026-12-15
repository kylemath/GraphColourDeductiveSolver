import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55555 : enumTryValSigned 8 40 3 [5, 5, 5, 5] 24 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5556669 : enumTryValSigned 8 40 1 [5, 5, 5, 6, 6, 6] 44 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55577 : enumTryValSigned 8 40 3 [5, 5, 5, 7] 20 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5567665 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 6, 6] 34 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5576667 : enumTryValSigned 8 40 1 [5, 5, 7, 6, 6, 6] 36 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5576668 : enumTryValSigned 8 40 1 [5, 5, 7, 6, 6, 6] 36 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5666676 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 6, 7] 38 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_569 : enumTryValSigned 8 40 5 [5, 6] 0 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5) = true := by decide +kernel
theorem ok_66666666 : enumTryValSigned 8 40 0 [6, 6, 6, 6, 6, 6, 6] 50 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_66666668 : enumTryValSigned 8 40 0 [6, 6, 6, 6, 6, 6, 6] 50 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_66668 : enumTryValSigned 8 40 3 [6, 6, 6, 6] 20 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_667 : enumTryValSigned 8 40 5 [6, 6] 0 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5) = true := by decide +kernel

end SignedH9D08_583
