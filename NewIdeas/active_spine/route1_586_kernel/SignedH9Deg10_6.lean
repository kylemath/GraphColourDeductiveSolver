import SignedH9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55555665 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 6, 6] 56 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555569 : enumTryValSigned 10 80 4 [5, 5, 5, 5, 6] 34 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_555655669 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 5, 6, 6] 64 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55565569 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 6] 54 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5556557 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 5, 5] 44 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5556558 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 5, 5] 44 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5556566 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 5, 6] 42 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_556565655 : enumTryValSigned 10 80 1 [5, 5, 6, 5, 6, 5, 6, 5] 62 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5565755 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 7, 5] 40 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5565758 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 7, 5] 40 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_556576 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 7] 28 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55667 : enumTryValSigned 10 80 5 [5, 5, 6, 6] 20 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel

end SignedH9D10
