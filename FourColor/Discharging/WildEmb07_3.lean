import WildRules07

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace WildD07
open WildcardCore

theorem embs_ok_9 : checkEmbListTrie 7 cfgTrie10 ((embs.drop 1350).take 150) = true := by decide +kernel
theorem embs_ok_10 : checkEmbListTrie 7 cfgTrie10 (embs.drop 1500) = true := by decide +kernel

end WildD07
