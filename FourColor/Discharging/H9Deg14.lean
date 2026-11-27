import H9CircularDP

/-!
# H9Deg14: Witness-Free Circular FST DP Discharging Proof for Degree `14`

Computes `outR` and `inB` directly in-kernel from `DischargingExec.rules66` (zero hardcoded rule
tables) and verifies all canonical positive-charge link words in a single `decide +kernel` theorem.
-/

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D14
open DampedB2Core H9CircularDP

def outR : List OutRule := compileOutRules 14 DischargingExec.rules66.toList
def inB : List SecBuckets := compileInBuckets 14 DischargingExec.rules66.toList
def inBClq : List SecClqBuckets := preCliqueInB inB

def topoEmbs : List EmbWildItem := [
  (0, [15, 1, 2, 16], false, [3, 2, 1, 2], [(0, 5, 5), (1, 5, 5)], [(14, 5, 5), (15, 5, 5)])
]

def embs : List EmbWildItem := expandTopoEmbs 14 topoEmbs

def embReqs : List EmbEntry := embs.map entryOfEmbItem

theorem outR_ok : (compileOutRules 14 DischargingExec.rules66.toList == outR) = true := by simp [outR]
theorem inB_ok : (compileInBuckets 14 DischargingExec.rules66.toList == inB) = true := by simp [inB]

theorem ok_embs : checkEmbListTrie 14 cfgTrie10 embs = true := by decide +kernel

theorem ok_dp : checkDegDP 14 outR inB embs = true := by decide +kernel

end H9D14
