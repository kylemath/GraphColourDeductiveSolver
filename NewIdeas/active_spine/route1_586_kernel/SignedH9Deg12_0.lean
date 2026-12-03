import SignedH9Deg12Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D12
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

private theorem pruned_ok :
    enumTryValSigned 12 120 11 [] 0 6 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 11) = true ∧
    enumTryValSigned 12 120 11 [] 0 7 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 11) = true ∧
    enumTryValSigned 12 120 11 [] 0 8 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 11) = true ∧
    enumTryValSigned 12 120 11 [] 0 9 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 11) = true := by decide +kernel

theorem ok_6 : enumTryValSigned 12 120 11 [] 0 6 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 11) = true := pruned_ok.1
theorem ok_7 : enumTryValSigned 12 120 11 [] 0 7 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 11) = true := pruned_ok.2.1
theorem ok_8 : enumTryValSigned 12 120 11 [] 0 8 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 11) = true := pruned_ok.2.2.1
theorem ok_9 : enumTryValSigned 12 120 11 [] 0 9 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 11) = true := pruned_ok.2.2.2

theorem ok_555555555555 : enumTryValSigned 12 120 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] 108 5 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 0) = true := by decide +kernel

end SignedH9D12
