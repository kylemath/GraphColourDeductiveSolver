import Active584Data
import SignedH9Deg05
import SignedH9Deg06
import SignedH9Deg08
import SignedH9Deg09
import SignedH9Deg10
import SignedH9Deg11
import SignedH9Deg12
import SignedH9Deg13
import SignedH9Deg14

/-!
# SignedH9DegWrappers584: Pure-Kernel `isActive584` Embedding Verification for `d ∈ {5, 6, 8..14}`

Confirms via `decide +kernel` that BOTH `cid = 299` AND `cid = 315` appear `0` times in
`SignedH9D05, 06, 08..14.embs`, upgrading `SignedH9DXX.ok_embs` (`checkEmbsActive586`) to
`checkEmbsActive584` in `< 1s` total without recompiling a single `d != 7` shard.
-/

set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000

namespace SignedH9D05_584
open DampedB2Core H9CircularDP SignedH9DP586 Route2Sub584
private theorem all_584 : SignedH9D05.embs.all (fun e => isActive584 e.1) = true := by decide +kernel
theorem ok_embs : checkEmbsActive584 5 SignedH9D05.embs = true :=
  checkEmbsActive584_of_586 SignedH9D05.ok_embs all_584
theorem ok_dp : checkDegSignedDP 5 SignedH9D05.outPos SignedH9D05.outNegClq SignedH9D05.posTbl SignedH9D05.negTbl SignedH9D05.embs = true :=
  SignedH9D05.ok_dp
end SignedH9D05_584

namespace SignedH9D06_584
open DampedB2Core H9CircularDP SignedH9DP586 Route2Sub584
private theorem all_584 : SignedH9D06.embs.all (fun e => isActive584 e.1) = true := by decide +kernel
theorem ok_embs : checkEmbsActive584 6 SignedH9D06.embs = true :=
  checkEmbsActive584_of_586 SignedH9D06.ok_embs all_584
theorem ok_dp : checkDegSignedDP 6 SignedH9D06.outPos SignedH9D06.outNegClq SignedH9D06.posTbl SignedH9D06.negTbl SignedH9D06.embs = true :=
  SignedH9D06.ok_dp
end SignedH9D06_584

namespace SignedH9D08_584
open DampedB2Core H9CircularDP SignedH9DP586 Route2Sub584
private theorem all_584 : SignedH9D08.embs.all (fun e => isActive584 e.1) = true := by decide +kernel
theorem ok_embs : checkEmbsActive584 8 SignedH9D08.embs = true :=
  checkEmbsActive584_of_586 SignedH9D08.ok_embs all_584
theorem ok_dp : checkDegSignedDP 8 SignedH9D08.outPos SignedH9D08.outNegClq SignedH9D08.posTbl SignedH9D08.negTbl SignedH9D08.embs = true :=
  SignedH9D08.ok_dp
end SignedH9D08_584

namespace SignedH9D09_584
open DampedB2Core H9CircularDP SignedH9DP586 Route2Sub584
private theorem all_584 : SignedH9D09.embs.all (fun e => isActive584 e.1) = true := by decide +kernel
theorem ok_embs : checkEmbsActive584 9 SignedH9D09.embs = true :=
  checkEmbsActive584_of_586 SignedH9D09.ok_embs all_584
theorem ok_dp : checkDegSignedDP 9 SignedH9D09.outPos SignedH9D09.outNegClq SignedH9D09.posTbl SignedH9D09.negTbl SignedH9D09.embs = true :=
  SignedH9D09.ok_dp
end SignedH9D09_584

namespace SignedH9D10_584
open DampedB2Core H9CircularDP SignedH9DP586 Route2Sub584
private theorem all_584 : SignedH9D10.embs.all (fun e => isActive584 e.1) = true := by decide +kernel
theorem ok_embs : checkEmbsActive584 10 SignedH9D10.embs = true :=
  checkEmbsActive584_of_586 SignedH9D10.ok_embs all_584
theorem ok_dp : checkDegSignedDP 10 SignedH9D10.outPos SignedH9D10.outNegClq SignedH9D10.posTbl SignedH9D10.negTbl SignedH9D10.embs = true :=
  SignedH9D10.ok_dp
end SignedH9D10_584

namespace SignedH9D11_584
open DampedB2Core H9CircularDP SignedH9DP586 Route2Sub584
private theorem all_584 : SignedH9D11.embs.all (fun e => isActive584 e.1) = true := by decide +kernel
theorem ok_embs : checkEmbsActive584 11 SignedH9D11.embs = true :=
  checkEmbsActive584_of_586 SignedH9D11.ok_embs all_584
theorem ok_dp : checkDegSignedDP 11 SignedH9D11.outPos SignedH9D11.outNegClq SignedH9D11.posTbl SignedH9D11.negTbl SignedH9D11.embs = true :=
  SignedH9D11.ok_dp
end SignedH9D11_584

namespace SignedH9D12_584
open DampedB2Core H9CircularDP SignedH9DP586 Route2Sub584
private theorem all_584 : SignedH9D12.embs.all (fun e => isActive584 e.1) = true := by decide +kernel
theorem ok_embs : checkEmbsActive584 12 SignedH9D12.embs = true :=
  checkEmbsActive584_of_586 SignedH9D12.ok_embs all_584
theorem ok_dp : checkDegSignedDP 12 SignedH9D12.outPos SignedH9D12.outNegClq SignedH9D12.posTbl SignedH9D12.negTbl SignedH9D12.embs = true :=
  SignedH9D12.ok_dp
end SignedH9D12_584

namespace SignedH9D13_584
open DampedB2Core H9CircularDP SignedH9DP586 Route2Sub584
private theorem all_584 : SignedH9D13.embs.all (fun e => isActive584 e.1) = true := by decide +kernel
theorem ok_embs : checkEmbsActive584 13 SignedH9D13.embs = true :=
  checkEmbsActive584_of_586 SignedH9D13.ok_embs all_584
theorem ok_dp : checkDegSignedDP 13 SignedH9D13.outPos SignedH9D13.outNegClq SignedH9D13.posTbl SignedH9D13.negTbl SignedH9D13.embs = true :=
  SignedH9D13.ok_dp
end SignedH9D13_584

namespace SignedH9D14_584
open DampedB2Core H9CircularDP SignedH9DP586 Route2Sub584
private theorem all_584 : SignedH9D14.embs.all (fun e => isActive584 e.1) = true := by decide +kernel
theorem ok_embs : checkEmbsActive584 14 SignedH9D14.embs = true :=
  checkEmbsActive584_of_586 SignedH9D14.ok_embs all_584
theorem ok_dp : checkDegSignedDP 14 SignedH9D14.outPos SignedH9D14.outNegClq SignedH9D14.posTbl SignedH9D14.negTbl SignedH9D14.embs = true :=
  SignedH9D14.ok_dp
end SignedH9D14_584
