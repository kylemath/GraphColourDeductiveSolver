import SignedH9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55555578 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 5, 7] 56 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555556668 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 6, 6, 6] 64 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555567 : enumTryValSigned 10 80 4 [5, 5, 5, 5, 6] 34 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55558 : enumTryValSigned 10 80 5 [5, 5, 5, 5] 24 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55565556 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 5] 56 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555658 : enumTryValSigned 10 80 4 [5, 5, 5, 6, 5] 34 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_5556667 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 6, 6] 40 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555755 : enumTryValSigned 10 80 4 [5, 5, 5, 7, 5] 32 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55577 : enumTryValSigned 10 80 5 [5, 5, 5, 7] 20 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_556558 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 5] 32 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55656566 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 6, 5, 6] 50 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5565667 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 6, 6] 40 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_556568 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 6] 30 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel

end SignedH9D10
