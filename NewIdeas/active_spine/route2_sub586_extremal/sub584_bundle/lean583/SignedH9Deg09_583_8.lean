import SignedH9Deg09_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5555579 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 5, 7] 44 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5556669 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 6, 6] 40 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_555669 : enumTryValSigned 9 60 3 [5, 5, 5, 6, 6] 32 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5557566 : enumTryValSigned 9 60 2 [5, 5, 5, 7, 5, 6] 38 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55656669 : enumTryValSigned 9 60 1 [5, 5, 6, 5, 6, 6, 6] 48 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5566579 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 7] 36 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5566658 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 6, 5] 38 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55666655 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 6, 6, 5] 46 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55755756 : enumTryValSigned 9 60 1 [5, 5, 7, 5, 5, 7, 5] 48 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55757 : enumTryValSigned 9 60 4 [5, 5, 7, 5] 20 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5577 : enumTryValSigned 9 60 5 [5, 5, 7] 8 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_5656665 : enumTryValSigned 9 60 2 [5, 6, 5, 6, 6, 6] 38 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_56658 : enumTryValSigned 9 60 4 [5, 6, 6, 5] 20 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5667 : enumTryValSigned 9 60 5 [5, 6, 6] 10 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_6 : enumTryValSigned 9 60 8 [] 0 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 8) = true := by decide +kernel

end SignedH9D09_583
