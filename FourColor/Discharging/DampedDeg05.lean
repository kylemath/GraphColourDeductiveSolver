import DampedRules05
import DampedEmb05_0
import DampedGauge05_0

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace DampedD05
open DampedB2Core

def allGauges : List (List Iv × B2Node) := gaugeFile0
theorem allGauges_ok : allGauges.all gaugeCheck = true := gaugeFile0_ok

def gaugeT : BinTrie (List Iv) := (.node (.node (.node (.leaf [(5, 5), (5, 5), (5, 5), (5, 9), (5, 9)]) (.leaf [(5, 9), (5, 5), (6, 6), (5, 5), (5, 9)])) (.node (.leaf [(5, 9), (5, 9), (6, 9), (6, 9), (6, 6)]) (.leaf [(5, 9), (5, 9), (6, 9), (6, 9), (7, 9)]))) (.node (.node (.leaf [(5, 9), (5, 9), (7, 9), (5, 5), (7, 9)]) (.leaf [])) (.node (.leaf []) (.leaf []))))

def rootNode : B2Node := (.S 0 5 (.S 1 5 (.S 2 5 (.G 0 0 false) (.S 2 6 (.S 3 5 (.G 1 0 false) (.S 4 5 (.C 1 true) (.G 2 1 true))) (.S 2 7 (.S 3 5 (.S 4 5 (.C 0 true) (.S 4 6 (.C 1 true) .Z)) (.S 3 6 (.S 4 5 (.C 0 true) (.G 3 1 true)) (.S 4 5 (.C 1 true) (.G 3 1 true)))) (.S 2 8 (.S 3 5 (.S 4 5 (.C 0 true) (.S 4 6 (.C 1 true) .Z)) (.S 3 6 (.S 4 5 (.C 0 true) (.G 3 1 true)) (.S 3 7 (.S 4 5 (.C 0 true) (.G 3 1 true)) (.S 4 5 (.C 1 true) (.G 3 1 true))))) (.S 3 5 (.S 4 5 (.C 0 true) (.S 4 6 (.C 1 true) .Z)) (.S 3 6 (.S 4 5 (.C 0 true) (.G 3 1 true)) (.S 3 7 (.S 4 5 (.C 0 true) (.G 3 1 true)) (.S 3 8 (.S 4 5 (.C 0 true) (.G 3 1 true)) (.S 4 5 (.C 1 true) (.G 3 1 true)))))))))) (.S 1 6 (.S 2 5 (.G 1 3 true) (.S 2 6 (.S 3 5 (.S 4 5 (.C 0 true) (.S 4 6 (.C 0 true) .Z)) (.G 2 0 true)) (.S 3 5 (.S 4 5 (.C 0 true) (.S 4 6 (.C 0 true) .Z)) (.G 2 0 true)))) (.S 1 7 (.S 2 5 (.S 3 5 (.C 2 false) (.S 3 6 (.C 2 false) (.G 4 0 true))) (.S 2 6 (.S 3 5 (.C 3 true) (.G 3 0 true)) (.S 3 5 (.S 4 5 (.C 0 true) (.S 4 6 (.C 0 true) .Z)) (.G 3 0 true)))) (.S 1 8 (.S 2 5 (.S 3 5 (.C 2 false) (.S 3 6 (.C 2 false) (.G 4 0 true))) (.S 2 6 (.S 3 5 (.C 3 true) (.G 3 0 true)) (.S 2 7 (.S 3 5 (.C 3 true) (.G 3 0 true)) (.S 3 5 (.S 4 5 (.C 0 true) (.S 4 6 (.C 0 true) .Z)) (.G 3 0 true))))) (.S 2 5 (.S 3 5 (.C 2 false) (.S 3 6 (.C 2 false) (.G 4 0 true))) (.S 2 6 (.S 3 5 (.C 3 true) (.G 3 0 true)) (.S 2 7 (.S 3 5 (.C 3 true) (.G 3 0 true)) (.S 2 8 (.S 3 5 (.C 3 true) (.G 3 0 true)) (.S 3 5 (.S 4 5 (.C 0 true) (.S 4 6 (.C 0 true) .Z)) (.G 3 0 true)))))))))) (.S 0 6 (.S 1 5 (.C 1 false) (.S 2 5 (.C 2 false) (.S 3 5 (.C 3 false) (.S 4 5 (.C 4 false) .Z)))) (.S 0 7 (.S 1 6 (.C 1 false) (.S 2 6 (.C 2 false) (.S 3 6 (.C 3 false) (.S 4 6 (.C 4 false) .Z)))) (.S 0 8 (.S 1 7 (.C 1 false) (.S 2 7 (.C 2 false) (.S 3 7 (.C 3 false) (.S 4 7 (.C 4 false) .Z)))) (.S 1 8 (.C 1 false) (.S 2 8 (.C 2 false) (.S 3 8 (.C 3 false) (.S 4 8 (.C 4 false) .Z))))))))

theorem gaugeT_ok : gaugeTrieMatches gaugeT (halvesOf 3) allGauges = true := by decide +kernel
theorem ok_root : checkRootB2 5 embs.length allGauges.length (halvesOf 1) embT (halvesOf 3) gaugeT (List.replicate 5 (5, 9)) (List.replicate (4 * 5) (5, 9)) outR inB rootNode = true := by decide +kernel

theorem ok_embs : checkEmbListTrie 5 cfgTrie10 embs = true := embs_file_0_ok

end DampedD05
