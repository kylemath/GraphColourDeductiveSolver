import WildRules13

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace WildD13
open WildcardCore

theorem embs_ok_0 : checkEmbListTrie 13 cfgTrie10 (embs.drop 0) = true := by decide +kernel

end WildD13
