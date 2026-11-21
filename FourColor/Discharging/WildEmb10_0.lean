import WildRules10

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace WildD10
open WildcardCore

theorem embs_ok_0 : checkEmbListTrie 10 cfgTrie10 ((embs.drop 0).take 150) = true := by decide +kernel
theorem embs_ok_1 : checkEmbListTrie 10 cfgTrie10 ((embs.drop 150).take 150) = true := by decide +kernel
theorem embs_ok_2 : checkEmbListTrie 10 cfgTrie10 ((embs.drop 300).take 150) = true := by decide +kernel

end WildD10
