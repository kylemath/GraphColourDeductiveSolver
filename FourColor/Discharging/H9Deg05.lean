import H9CircularDP

/-!
# H9Deg05: Witness-Free Circular FST DP Discharging Shard for Degree `5`

Stores `2` topological embedding pattern(s) (`expandTopoEmbs` -> `2` concrete),
verified across all `377` canonical link words (`0` B&B nodes) by `H9CircularDP.checkDegDP`
via `by decide +kernel`. Zero `B2Node` trees, zero gauges, zero `native_decide`, zero `sorry`.
-/

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D05
open DampedB2Core H9CircularDP

def outR : List OutRule := [
  (1, [(0, 6, 9), (3, 5, 5), (4, 5, 6)]),
  (1, [(0, 5, 6), (1, 6, 9), (4, 5, 5)]),
  (1, [(0, 5, 5), (1, 5, 6), (2, 6, 9)]),
  (1, [(1, 5, 5), (2, 5, 6), (3, 6, 9)]),
  (1, [(2, 5, 5), (3, 5, 6), (4, 6, 9)]),
  (1, [(0, 6, 9), (1, 5, 6), (2, 5, 5)]),
  (1, [(1, 6, 9), (2, 5, 6), (3, 5, 5)]),
  (1, [(2, 6, 9), (3, 5, 6), (4, 5, 5)]),
  (1, [(0, 5, 5), (3, 6, 9), (4, 5, 6)]),
  (1, [(0, 5, 6), (1, 5, 5), (4, 6, 9)]),
  (1, [(0, 7, 9), (4, 5, 5)]),
  (1, [(0, 5, 5), (1, 7, 9)]),
  (1, [(1, 5, 5), (2, 7, 9)]),
  (1, [(2, 5, 5), (3, 7, 9)]),
  (1, [(3, 5, 5), (4, 7, 9)]),
  (1, [(0, 7, 9), (1, 5, 5)]),
  (1, [(1, 7, 9), (2, 5, 5)]),
  (1, [(2, 7, 9), (3, 5, 5)]),
  (1, [(3, 7, 9), (4, 5, 5)]),
  (1, [(0, 5, 5), (4, 7, 9)]),
  (2, [(0, 6, 9)]),
  (2, [(1, 6, 9)]),
  (2, [(2, 6, 9)]),
  (2, [(3, 6, 9)]),
  (2, [(4, 6, 9)])
]

def inB : List SecBuckets := [
  ([],
   [],
   [],
   []),
  ([],
   [],
   [],
   []),
  ([],
   [],
   [],
   []),
  ([],
   [],
   [],
   []),
  ([],
   [],
   [],
   [])
]

def inBClq : List SecClqBuckets := preCliqueInB inB

def topoEmbs : List EmbWildItem := [
  (0, [0, 1, 2, 3], true, [4, 1, 1, 1], [(0, 5, 5), (1, 5, 5), (2, 5, 5)], []),
  (1, [3, 2, 0, 4], false, [3, 3, 1, 0], [(1, 5, 5), (2, 6, 6), (3, 5, 5)], [])
]

def embs : List EmbWildItem := expandTopoEmbs 5 topoEmbs

def embReqs : List EmbEntry := embs.map entryOfEmbItem

theorem outR_ok : (compileOutRules 5 DischargingExec.rules66.toList == outR) = true := by decide +kernel
theorem inB_ok : (compileInBuckets 5 DischargingExec.rules66.toList == inB) = true := by decide +kernel
theorem ok_embs : checkEmbListTrie 5 cfgTrie10 embs = true := by decide +kernel

theorem ok_dp : checkDegDP 5 outR inB embs = true := by decide +kernel

end H9D05
