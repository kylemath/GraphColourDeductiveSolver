import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_556657 : enumTryValSigned 8 40 2 [5, 5, 6, 6, 5] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5566675 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 6, 7] 38 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55677 : enumTryValSigned 8 40 3 [5, 5, 6, 7] 18 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5575759 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 5] 40 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_566567 : enumTryValSigned 8 40 2 [5, 6, 6, 5, 6] 32 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_566668 : enumTryValSigned 8 40 2 [5, 6, 6, 6, 6] 32 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56667669 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 7, 6, 6] 44 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_566679 : enumTryValSigned 8 40 2 [5, 6, 6, 6, 7] 28 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5675769 : enumTryValSigned 8 40 1 [5, 6, 7, 5, 7, 6] 36 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5676679 : enumTryValSigned 8 40 1 [5, 6, 7, 6, 6, 7] 30 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_66666667 : enumTryValSigned 8 40 0 [6, 6, 6, 6, 6, 6, 6] 50 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_666667 : enumTryValSigned 8 40 2 [6, 6, 6, 6, 6] 30 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel

end SignedH9D08_583
