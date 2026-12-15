import SignedH9Deg09_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5555577 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 5, 7] 44 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_555577 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 7] 32 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5556578 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 5, 7] 40 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55566665 : enumTryValSigned 9 60 1 [5, 5, 5, 6, 6, 6, 6] 48 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55566668 : enumTryValSigned 9 60 1 [5, 5, 5, 6, 6, 6, 6] 48 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55656665 : enumTryValSigned 9 60 1 [5, 5, 6, 5, 6, 6, 6] 48 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_556566666 : enumTryValSigned 9 60 0 [5, 5, 6, 5, 6, 6, 6, 6] 56 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_5565756 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 7, 5] 40 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556577 : enumTryValSigned 9 60 3 [5, 5, 6, 5, 7] 28 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55665667 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 6, 6] 48 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5566578 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 7] 36 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55666656 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 6, 6, 5] 46 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_556669 : enumTryValSigned 9 60 3 [5, 5, 6, 6, 6] 28 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55669 : enumTryValSigned 9 60 4 [5, 5, 6, 6] 20 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5575668 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 6, 6] 36 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5575669 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 6, 6] 36 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel

end SignedH9D09_583
