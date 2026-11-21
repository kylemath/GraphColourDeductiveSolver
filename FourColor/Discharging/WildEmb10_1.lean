import WildRules10

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace WildD10
open WildcardCore

theorem embs_ok_3 : checkEmbListTrie 10 cfgTrie10 (embs.drop 450) = true := by decide +kernel

end WildD10
