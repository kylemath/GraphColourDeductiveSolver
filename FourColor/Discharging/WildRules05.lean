import WildcardCore

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

/-! Degree-5 wildcard certificate rules, 2-ball embeddings, and literal tries. -/

namespace WildD05
open WildcardCore

def outR : List OutRule := [(1, [(0, 6, 9), (3, 5, 5), (4, 5, 6)]),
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
 (2, [(4, 6, 9)])]

def inB : List SecBuckets := [([], [], [], []), ([], [], [], []), ([], [], [], []), ([], [], [], []), ([], [], [], [])]

def embs : List EmbWildItem := [
  (0, [0, 1, 2, 3], true, [4, 1, 1, 1], [(0, 5, 5), (1, 5, 5), (2, 5, 5)], []),
  (1, [3, 2, 0, 4], false, [3, 3, 1, 0], [(1, 5, 5), (2, 6, 6), (3, 5, 5)], []),
]

def embT : BinTrie (List CondIv) := (.node (.leaf [(0, 5, 5), (1, 5, 5), (2, 5, 5)]) (.leaf [(1, 5, 5), (2, 6, 6), (3, 5, 5)]))

theorem outR_ok : (compileOutRules 5 DischargingExec.rules66.toList == outR) = true := by decide +kernel
theorem inB_ok : (compileInBuckets 5 DischargingExec.rules66.toList == inB) = true := by decide +kernel
theorem embT_ok : embTrieMatches embT (halvesOf 1) embs = true := by decide +kernel
theorem embs_len : embs.length ≤ 2 ^ 1 := by decide +kernel

def hbCheck : List Iv × B2Tree → Bool := fun p =>
  checkHyperbracelet 5 embs.length (halvesOf 1) (List.replicate (4 * 5) (5, 9)) outR inB embT p.1 p.2

end WildD05
