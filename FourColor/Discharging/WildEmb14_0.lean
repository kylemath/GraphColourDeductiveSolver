import WildRules14

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace WildD14
open WildcardCore

theorem embs_ok_0 : checkEmbListTrie 14 cfgTrie10 (embs.drop 0) = true := by decide +kernel

end WildD14
