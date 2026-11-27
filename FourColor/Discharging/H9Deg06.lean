import H9CircularDP

/-!
# H9Deg06: Witness-Free Circular FST DP Discharging Proof for Degree `6`

Computes `outR` and `inB` directly in-kernel from `DischargingExec.rules66` (zero hardcoded rule
tables) and verifies all canonical positive-charge link words in a single `decide +kernel` theorem.
-/

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D06
open DampedB2Core H9CircularDP

def outR : List OutRule := compileOutRules 6 DischargingExec.rules66.toList
def inB : List SecBuckets := compileInBuckets 6 DischargingExec.rules66.toList
def inBClq : List SecClqBuckets := preCliqueInB inB

def topoEmbs : List EmbWildItem := [
  (3, [0, 2, 3, 4], true, [5, 1, 1, 1], [(1, 5, 5), (2, 6, 6), (3, 5, 5)], []),
  (1, [0, 1, 2, 3], true, [4, 1, 1, 1], [(0, 5, 5), (1, 5, 5), (2, 5, 5)], []),
  (6, [3, 2, 0, 4, 9], false, [2, 3, 1, 0, 1], [(1, 5, 5), (2, 6, 6), (3, 6, 6)], [(8, 5, 5)]),
  (13, [3, 2, 0, 4, 9, 19], false, [0, 2, 0, 5, 0, 4], [(1, 5, 5), (2, 6, 6), (3, 6, 6)], [(8, 6, 6), (18, 5, 5)]),
  (18, [2, 7, 1, 0, 3, 8, 16], false, [1, 3, 2, 5, 5, 0, 2], [(0, 5, 5), (1, 6, 6), (2, 6, 6)], [(6, 5, 5), (7, 6, 6), (15, 6, 6)]),
  (4, [2, 1, 0, 3, 8], false, [0, 2, 5, 5, 0], [(0, 5, 5), (1, 5, 5), (2, 6, 6)], [(7, 5, 5)]),
  (7, [2, 7, 1, 0, 3, 8], false, [1, 3, 2, 5, 5, 3], [(0, 5, 5), (1, 5, 5), (2, 6, 6)], [(6, 5, 5), (7, 6, 6)]),
  (18, [4, 22, 9, 3, 0, 5, 10], false, [2, 3, 4, 3, 1, 5, 3], [(2, 6, 6), (3, 6, 6), (4, 6, 6)], [(8, 5, 5), (9, 6, 6), (21, 5, 5)]),
  (20, [4, 9, 3, 0, 5, 10, 22], false, [1, 3, 3, 1, 5, 0, 2], [(2, 6, 6), (3, 6, 6), (4, 6, 6)], [(8, 5, 5), (9, 6, 6), (21, 6, 6)]),
  (7, [1, 12, 7, 2, 0, 6], true, [3, 4, 4, 3, 2, 4], [(0, 5, 5), (1, 6, 6), (5, 6, 6)], [(6, 5, 5), (11, 5, 5)]),
  (11, [1, 12, 7, 2, 0, 6], true, [3, 4, 4, 3, 2, 4], [(0, 5, 5), (1, 6, 6), (5, 6, 6)], [(6, 6, 6), (11, 5, 5)])
]

def embs : List EmbWildItem := expandTopoEmbs 6 topoEmbs

def embReqs : List EmbEntry := embs.map entryOfEmbItem

theorem outR_ok : (compileOutRules 6 DischargingExec.rules66.toList == outR) = true := by simp [outR]
theorem inB_ok : (compileInBuckets 6 DischargingExec.rules66.toList == inB) = true := by simp [inB]

theorem ok_embs : checkEmbListTrie 6 cfgTrie10 embs = true := by decide +kernel

theorem ok_dp : checkDegDP 6 outR inB embs = true := by decide +kernel

end H9D06
