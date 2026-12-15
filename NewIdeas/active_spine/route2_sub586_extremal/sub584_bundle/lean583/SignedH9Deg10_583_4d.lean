import SignedH9Deg10_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55775 : enumTryValSigned 10 80 5 [5, 5, 7, 7] 14 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55776 : enumTryValSigned 10 80 5 [5, 5, 7, 7] 14 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55777 : enumTryValSigned 10 80 5 [5, 5, 7, 7] 14 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55778 : enumTryValSigned 10 80 5 [5, 5, 7, 7] 14 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55779 : enumTryValSigned 10 80 5 [5, 5, 7, 7] 14 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55785 : enumTryValSigned 10 80 5 [5, 5, 7, 8] 12 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55786 : enumTryValSigned 10 80 5 [5, 5, 7, 8] 12 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55787 : enumTryValSigned 10 80 5 [5, 5, 7, 8] 12 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55788 : enumTryValSigned 10 80 5 [5, 5, 7, 8] 12 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55789 : enumTryValSigned 10 80 5 [5, 5, 7, 8] 12 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55795 : enumTryValSigned 10 80 5 [5, 5, 7, 9] 12 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55796 : enumTryValSigned 10 80 5 [5, 5, 7, 9] 12 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55797 : enumTryValSigned 10 80 5 [5, 5, 7, 9] 12 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55798 : enumTryValSigned 10 80 5 [5, 5, 7, 9] 12 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55799 : enumTryValSigned 10 80 5 [5, 5, 7, 9] 12 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel

end SignedH9D10_583
