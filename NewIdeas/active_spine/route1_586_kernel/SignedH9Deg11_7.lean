import SignedH9Deg11Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D11
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555556567 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 5, 6, 5, 6] 78 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_5555565559 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 6, 5, 5, 5] 80 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_55555656 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 5, 6, 5] 58 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_55556558 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 6, 5, 5] 56 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_555566 : enumTryValSigned 11 100 5 [5, 5, 5, 5, 6] 34 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5) = true := by decide +kernel
theorem ok_555657 : enumTryValSigned 11 100 5 [5, 5, 5, 6, 5] 34 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5) = true := by decide +kernel
theorem ok_55566 : enumTryValSigned 11 100 6 [5, 5, 5, 6] 22 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6) = true := by decide +kernel
theorem ok_55567 : enumTryValSigned 11 100 6 [5, 5, 5, 6] 22 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6) = true := by decide +kernel
theorem ok_5557 : enumTryValSigned 11 100 7 [5, 5, 5] 12 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 7) = true := by decide +kernel

end SignedH9D11
