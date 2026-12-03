import SignedH9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D07
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55577 : enumTryValSigned 7 20 2 [5, 5, 5, 7] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_556769 : enumTryValSigned 7 20 1 [5, 5, 6, 7, 6] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_566665 : enumTryValSigned 7 20 1 [5, 6, 6, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_566768 : enumTryValSigned 7 20 1 [5, 6, 6, 7, 6] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_567578 : enumTryValSigned 7 20 1 [5, 6, 7, 5, 7] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_56759 : enumTryValSigned 7 20 2 [5, 6, 7, 5] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_5676668 : enumTryValSigned 7 20 0 [5, 6, 7, 6, 6, 6] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_5676677 : enumTryValSigned 7 20 0 [5, 6, 7, 6, 6, 7] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_567767 : enumTryValSigned 7 20 1 [5, 6, 7, 7, 6] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_577586 : enumTryValSigned 7 20 1 [5, 7, 7, 5, 8] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_577587 : enumTryValSigned 7 20 1 [5, 7, 7, 5, 8] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_577588 : enumTryValSigned 7 20 1 [5, 7, 7, 5, 8] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel

end SignedH9D07
