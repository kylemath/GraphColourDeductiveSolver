import SignedH9Deg11Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D11
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555555657 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 5, 5, 6, 5] 82 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_5555556559 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 5, 6, 5, 5] 80 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_555555658 : enumTryValSigned 11 100 2 [5, 5, 5, 5, 5, 5, 6, 5] 70 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2) = true := by decide +kernel
theorem ok_555556556 : enumTryValSigned 11 100 2 [5, 5, 5, 5, 5, 6, 5, 5] 68 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2) = true := by decide +kernel
theorem ok_5555656 : enumTryValSigned 11 100 4 [5, 5, 5, 5, 6, 5] 46 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_5555658 : enumTryValSigned 11 100 4 [5, 5, 5, 5, 6, 5] 46 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_555568 : enumTryValSigned 11 100 5 [5, 5, 5, 5, 6] 34 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5) = true := by decide +kernel
theorem ok_55558 : enumTryValSigned 11 100 6 [5, 5, 5, 5] 24 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6) = true := by decide +kernel
theorem ok_5556556 : enumTryValSigned 11 100 4 [5, 5, 5, 6, 5, 5] 44 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_55658 : enumTryValSigned 11 100 6 [5, 5, 6, 5] 22 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6) = true := by decide +kernel
theorem ok_56 : enumTryValSigned 11 100 9 [5] 0 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 9) = true := by decide +kernel

end SignedH9D11
