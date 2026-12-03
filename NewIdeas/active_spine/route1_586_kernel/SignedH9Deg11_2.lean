import SignedH9Deg11Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D11
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555555656 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 5, 5, 6, 5] 82 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_555555566 : enumTryValSigned 11 100 2 [5, 5, 5, 5, 5, 5, 5, 6] 70 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2) = true := by decide +kernel
theorem ok_55555558 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 5, 5, 5] 60 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_555555657 : enumTryValSigned 11 100 2 [5, 5, 5, 5, 5, 5, 6, 5] 70 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2) = true := by decide +kernel
theorem ok_55555568 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 5, 5, 6] 58 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_5555565557 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 6, 5, 5, 5] 80 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_55555657 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 5, 6, 5] 58 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_555557 : enumTryValSigned 11 100 5 [5, 5, 5, 5, 5] 36 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5) = true := by decide +kernel
theorem ok_55657 : enumTryValSigned 11 100 6 [5, 5, 6, 5] 22 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6) = true := by decide +kernel

end SignedH9D11
