import WildRules09

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace WildD09
open WildcardCore

theorem embs_ok_6 : checkEmbListTrie 9 cfgTrie10 (embs.drop 900) = true := by decide +kernel

end WildD09
