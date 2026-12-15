import Active583Data
import SignedH9Deg05
import SignedH9Deg06

/-! # SignedH9DegWrappers583: Pure-Kernel `isActive583` Embedding Verification for `d ∈ {5, 6}` -/

set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000

namespace SignedH9D05_583
open DampedB2Core H9CircularDP SignedH9DP586 Route2Sub583
private theorem all_583 : SignedH9D05.embs.all (fun e => isActive583 e.1 && !Nat.beq e.1 633) = true := by decide +kernel
theorem ok_embs : checkEmbsActive583 5 SignedH9D05.embs = true :=
  checkEmbsActive583_of_586 SignedH9D05.ok_embs all_583
theorem ok_dp : checkDegSignedDP 5 SignedH9D05.outPos SignedH9D05.outNegClq SignedH9D05.posTbl SignedH9D05.negTbl SignedH9D05.embs = true :=
  SignedH9D05.ok_dp
end SignedH9D05_583

namespace SignedH9D06_583
open DampedB2Core H9CircularDP SignedH9DP586 Route2Sub583
private theorem all_583 : SignedH9D06.embs.all (fun e => isActive583 e.1 && !Nat.beq e.1 633) = true := by decide +kernel
theorem ok_embs : checkEmbsActive583 6 SignedH9D06.embs = true :=
  checkEmbsActive583_of_586 SignedH9D06.ok_embs all_583
theorem ok_dp : checkDegSignedDP 6 SignedH9D06.outPos SignedH9D06.outNegClq SignedH9D06.posTbl SignedH9D06.negTbl SignedH9D06.embs = true :=
  SignedH9D06.ok_dp
end SignedH9D06_583
