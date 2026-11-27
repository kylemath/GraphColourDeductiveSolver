import H9CircularDP

/-!
# H9Deg05: Witness-Free Circular FST DP Discharging Proof for Degree `5`

Computes `outR` and `inB` directly in-kernel from `DischargingExec.rules66` (zero hardcoded rule
tables) and verifies all canonical positive-charge link words in a single `decide +kernel` theorem.
-/

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D05
open DampedB2Core H9CircularDP

def outR : List OutRule := compileOutRules 5 DischargingExec.rules66.toList
def inB : List SecBuckets := compileInBuckets 5 DischargingExec.rules66.toList
def inBClq : List SecClqBuckets := preCliqueInB inB

def topoEmbs : List EmbWildItem := [
  (0, [0, 1, 2, 3], true, [4, 1, 1, 1], [(0, 5, 5), (1, 5, 5), (2, 5, 5)], []),
  (1, [3, 2, 0, 4], false, [3, 3, 1, 0], [(1, 5, 5), (2, 6, 6), (3, 5, 5)], [])
]

def embs : List EmbWildItem := expandTopoEmbs 5 topoEmbs

def embReqs : List EmbEntry := embs.map entryOfEmbItem

theorem outR_ok : (compileOutRules 5 DischargingExec.rules66.toList == outR) = true := by simp [outR]
theorem inB_ok : (compileInBuckets 5 DischargingExec.rules66.toList == inB) = true := by simp [inB]

theorem ok_embs : checkEmbListTrie 5 cfgTrie10 embs = true := by decide +kernel

theorem ok_dp : checkDegDP 5 outR inB embs = true := by decide +kernel

end H9D05
