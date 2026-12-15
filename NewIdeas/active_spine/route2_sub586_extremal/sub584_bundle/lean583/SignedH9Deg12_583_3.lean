import SignedH9Deg12_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D12_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55555555558 : enumTryValSigned 12 120 1 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5] 96 8 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 1) = true := by decide +kernel
theorem ok_55555555559 : enumTryValSigned 12 120 1 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5] 96 9 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 1) = true := by decide +kernel
theorem ok_5555555558 : enumTryValSigned 12 120 2 [5, 5, 5, 5, 5, 5, 5, 5, 5] 84 8 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 2) = true := by decide +kernel
theorem ok_5555555559 : enumTryValSigned 12 120 2 [5, 5, 5, 5, 5, 5, 5, 5, 5] 84 9 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 2) = true := by decide +kernel
theorem ok_555555556 : enumTryValSigned 12 120 3 [5, 5, 5, 5, 5, 5, 5, 5] 72 6 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 3) = true := by decide +kernel
theorem ok_555555557 : enumTryValSigned 12 120 3 [5, 5, 5, 5, 5, 5, 5, 5] 72 7 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 3) = true := by decide +kernel
theorem ok_555555558 : enumTryValSigned 12 120 3 [5, 5, 5, 5, 5, 5, 5, 5] 72 8 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 3) = true := by decide +kernel
theorem ok_555555559 : enumTryValSigned 12 120 3 [5, 5, 5, 5, 5, 5, 5, 5] 72 9 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 3) = true := by decide +kernel
theorem ok_55555556 : enumTryValSigned 12 120 4 [5, 5, 5, 5, 5, 5, 5] 60 6 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 4) = true := by decide +kernel
theorem ok_55555558 : enumTryValSigned 12 120 4 [5, 5, 5, 5, 5, 5, 5] 60 8 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 4) = true := by decide +kernel
theorem ok_55555559 : enumTryValSigned 12 120 4 [5, 5, 5, 5, 5, 5, 5] 60 9 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 4) = true := by decide +kernel
theorem ok_5555556 : enumTryValSigned 12 120 5 [5, 5, 5, 5, 5, 5] 48 6 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 5) = true := by decide +kernel
theorem ok_5555557 : enumTryValSigned 12 120 5 [5, 5, 5, 5, 5, 5] 48 7 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 5) = true := by decide +kernel
theorem ok_5555558 : enumTryValSigned 12 120 5 [5, 5, 5, 5, 5, 5] 48 8 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 5) = true := by decide +kernel
theorem ok_5555559 : enumTryValSigned 12 120 5 [5, 5, 5, 5, 5, 5] 48 9 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 5) = true := by decide +kernel
theorem ok_555557 : enumTryValSigned 12 120 6 [5, 5, 5, 5, 5] 36 7 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 6) = true := by decide +kernel
theorem ok_555558 : enumTryValSigned 12 120 6 [5, 5, 5, 5, 5] 36 8 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 6) = true := by decide +kernel
theorem ok_555559 : enumTryValSigned 12 120 6 [5, 5, 5, 5, 5] 36 9 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 6) = true := by decide +kernel
theorem ok_55558 : enumTryValSigned 12 120 7 [5, 5, 5, 5] 24 8 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 7) = true := by decide +kernel
theorem ok_55559 : enumTryValSigned 12 120 7 [5, 5, 5, 5] 24 9 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 7) = true := by decide +kernel
theorem ok_5557 : enumTryValSigned 12 120 8 [5, 5, 5] 12 7 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 8) = true := by decide +kernel
theorem ok_5558 : enumTryValSigned 12 120 8 [5, 5, 5] 12 8 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 8) = true := by decide +kernel
theorem ok_5559 : enumTryValSigned 12 120 8 [5, 5, 5] 12 9 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 8) = true := by decide +kernel
theorem ok_556 : enumTryValSigned 12 120 9 [5, 5] 0 6 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 9) = true := by decide +kernel
theorem ok_557 : enumTryValSigned 12 120 9 [5, 5] 0 7 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 9) = true := by decide +kernel
theorem ok_558 : enumTryValSigned 12 120 9 [5, 5] 0 8 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 9) = true := by decide +kernel
theorem ok_559 : enumTryValSigned 12 120 9 [5, 5] 0 9 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 9) = true := by decide +kernel
theorem ok_56 : enumTryValSigned 12 120 10 [5] 0 6 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 10) = true := by decide +kernel
theorem ok_57 : enumTryValSigned 12 120 10 [5] 0 7 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 10) = true := by decide +kernel
theorem ok_58 : enumTryValSigned 12 120 10 [5] 0 8 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 10) = true := by decide +kernel
theorem ok_59 : enumTryValSigned 12 120 10 [5] 0 9 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 10) = true := by decide +kernel

end SignedH9D12_583
