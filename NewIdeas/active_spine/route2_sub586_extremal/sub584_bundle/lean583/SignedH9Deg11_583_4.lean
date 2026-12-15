import SignedH9Deg11_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D11_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5555558 : enumTryValSigned 11 100 4 [5, 5, 5, 5, 5, 5] 48 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_55555655557 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 6, 5, 5, 5, 5] 92 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_5555565557 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 6, 5, 5, 5] 80 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_555556558 : enumTryValSigned 11 100 2 [5, 5, 5, 5, 5, 6, 5, 5] 68 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2) = true := by decide +kernel
theorem ok_555556559 : enumTryValSigned 11 100 2 [5, 5, 5, 5, 5, 6, 5, 5] 68 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2) = true := by decide +kernel
theorem ok_55555657 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 5, 6, 5] 58 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_555566 : enumTryValSigned 11 100 5 [5, 5, 5, 5, 6] 34 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5) = true := by decide +kernel
theorem ok_555567 : enumTryValSigned 11 100 5 [5, 5, 5, 5, 6] 34 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5) = true := by decide +kernel
theorem ok_5556556 : enumTryValSigned 11 100 4 [5, 5, 5, 6, 5, 5] 44 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_5556565 : enumTryValSigned 11 100 4 [5, 5, 5, 6, 5, 6] 42 5 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_557 : enumTryValSigned 11 100 8 [5, 5] 0 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 8) = true := by decide +kernel

end SignedH9D11_583
