import WildRules08

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace WildD08
open WildcardCore

theorem embs_ok_9 : checkEmbListTrie 8 cfgTrie10 (embs.drop 1350) = true := by decide +kernel

end WildD08
