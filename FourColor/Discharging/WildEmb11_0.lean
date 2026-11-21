import WildRules11

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace WildD11
open WildcardCore

theorem embs_ok_0 : checkEmbListTrie 11 cfgTrie10 ((embs.drop 0).take 150) = true := by decide +kernel
theorem embs_ok_1 : checkEmbListTrie 11 cfgTrie10 (embs.drop 150) = true := by decide +kernel

end WildD11
