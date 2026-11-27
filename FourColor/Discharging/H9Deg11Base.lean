import H9CircularDP

/-!
# H9Deg11Base: In-Kernel Compiled Rules & Topological Embeddings for Degree `11`
-/

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D11
open DampedB2Core H9CircularDP

def outR : List OutRule := compileOutRules 11 DischargingExec.rules66.toList
def inB : List SecBuckets := compileInBuckets 11 DischargingExec.rules66.toList
def inBClq : List SecClqBuckets := preCliqueInB inB

def topoEmbs : List EmbWildItem := [
  (632, [0, 1, 2, 3, 4, 5, 6, 7, 8], true, [9, 1, 1, 1, 1, 1, 1, 1, 1], [(0, 5, 5), (1, 5, 5), (2, 5, 5), (3, 5, 5), (4, 5, 5), (5, 5, 5), (6, 5, 5), (7, 5, 5)], []),
  (0, [12, 1, 2, 13], false, [3, 2, 1, 2], [(0, 5, 5), (1, 5, 5)], [(11, 5, 5), (12, 5, 5)]),
  (1, [10, 9, 20, 50], true, [5, 0, 2, 2], [(8, 5, 5), (9, 6, 6)], [(19, 5, 5), (49, 5, 5)]),
  (2, [9, 8, 19, 20, 10, 18, 21], true, [2, 1, 0, 4, 0, 1, 3], [(7, 5, 5), (8, 6, 6), (9, 5, 5)], [(17, 5, 5), (18, 5, 5), (19, 5, 5), (20, 5, 5)]),
  (5, [8, 19, 9, 7, 18, 20, 17], true, [5, 4, 0, 1, 5, 3, 1], [(6, 5, 5), (7, 6, 6), (8, 5, 5)], [(16, 5, 5), (17, 6, 6), (18, 5, 5), (19, 5, 5)]),
  (3, [11, 1, 22, 53], false, [1, 0, 1, 0], [(0, 5, 5), (10, 6, 6)], [(21, 6, 6), (52, 5, 5)]),
  (8, [11, 10, 21, 22, 1, 20, 12], true, [2, 1, 5, 4, 0, 1, 3], [(0, 5, 5), (9, 5, 5), (10, 6, 6)], [(11, 5, 5), (19, 5, 5), (20, 6, 6), (21, 6, 6)]),
  (21, [11, 1, 22, 53, 21, 10, 50, 20], false, [4, 4, 0, 5, 5, 0, 0, 0], [(0, 5, 5), (9, 6, 6), (10, 6, 6)], [(19, 5, 5), (20, 6, 6), (21, 6, 6), (49, 6, 6), (52, 6, 6)])
]

def embs : List EmbWildItem := expandTopoEmbs 11 topoEmbs

def embReqs : List EmbEntry := embs.map entryOfEmbItem

theorem outR_ok : (compileOutRules 11 DischargingExec.rules66.toList == outR) = true := by simp [outR]
theorem inB_ok : (compileInBuckets 11 DischargingExec.rules66.toList == inB) = true := by simp [inB]

theorem ok_embs : checkEmbListTrie 11 cfgTrie10 embs = true := by decide +kernel

end H9D11
