import DampedRules14
import DampedEmb14_0
import DampedGauge14_0

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace DampedD14
open DampedB2Core

def allGauges : List (List Iv × B2Node) := gaugeFile0
theorem allGauges_ok : allGauges.all gaugeCheck = true := gaugeFile0_ok

def gaugeT : BinTrie (List Iv) := (.node (.leaf [(5, 5), (5, 5), (5, 5), (5, 5), (5, 5), (5, 9), (5, 6), (5, 5), (5, 5), (5, 5), (5, 5), (5, 5), (5, 5), (5, 5)]) (.leaf []))

def rootNode : B2Node := (.S 0 5 (.S 1 5 (.S 2 5 (.S 3 5 (.S 4 5 (.S 5 5 (.S 6 5 (.S 7 5 (.S 8 5 (.S 9 5 (.S 10 5 (.S 11 5 (.S 12 5 (.G 0 4 true) (.S 12 6 (.G 0 4 true) .Z)) (.S 11 6 (.S 12 5 (.S 13 5 (.C 9 true) .Z) .Z) .Z)) (.S 10 6 (.S 11 5 (.S 12 5 (.S 13 5 (.C 7 true) .Z) .Z) .Z) .Z)) (.S 9 6 (.S 10 5 (.S 11 5 (.S 12 5 (.S 13 5 (.C 5 true) .Z) .Z) .Z) .Z) .Z)) (.S 8 6 (.S 9 5 (.S 10 5 (.S 11 5 (.S 12 5 (.S 13 5 (.C 3 true) .Z) .Z) .Z) .Z) .Z) .Z)) (.S 7 6 (.S 8 5 (.S 9 5 (.S 10 5 (.S 11 5 (.S 12 5 (.S 13 5 (.C 1 true) .Z) .Z) .Z) .Z) .Z) .Z) .Z)) (.S 6 6 (.S 7 5 (.S 8 5 (.S 9 5 (.S 10 5 (.S 11 5 (.S 12 5 (.S 13 5 (.C 0 true) .Z) .Z) .Z) .Z) .Z) .Z) .Z) .Z)) (.S 5 6 (.S 6 5 (.S 7 5 (.S 8 5 (.S 9 5 (.S 10 5 (.S 11 5 (.C 6 false) .Z) .Z) .Z) .Z) .Z) .Z) .Z)) (.S 4 6 (.S 5 5 (.S 6 5 (.S 7 5 (.S 8 5 (.S 9 5 (.C 5 false) .Z) .Z) .Z) .Z) .Z) .Z)) (.S 3 6 (.S 4 5 (.S 5 5 (.S 6 5 (.S 7 5 (.C 4 false) .Z) .Z) .Z) .Z) .Z)) (.S 2 6 (.S 3 5 (.S 4 5 (.S 5 5 (.C 3 false) .Z) .Z) .Z) .Z)) (.S 1 6 (.S 2 5 (.S 3 5 (.C 2 false) .Z) .Z) .Z)) (.S 0 6 (.S 1 5 (.C 1 false) .Z) .Z))

theorem gaugeT_ok : gaugeTrieMatches gaugeT (halvesOf 1) allGauges = true := by decide +kernel
theorem ok_root : checkRootB2 14 embs.length allGauges.length (halvesOf 2) embT (halvesOf 1) gaugeT (List.replicate 14 (5, 9)) (List.replicate (4 * 14) (5, 9)) outR inB rootNode = true := by decide +kernel

theorem ok_embs : checkEmbListTrie 14 cfgTrie10 embs = true := embs_file_0_ok

end DampedD14
