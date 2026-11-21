import WildRules07

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace WildD07
open WildcardCore

theorem embs_ok_6 : checkEmbListTrie 7 cfgTrie10 ((embs.drop 900).take 150) = true := by decide +kernel
theorem embs_ok_7 : checkEmbListTrie 7 cfgTrie10 ((embs.drop 1050).take 150) = true := by decide +kernel
theorem embs_ok_8 : checkEmbListTrie 7 cfgTrie10 ((embs.drop 1200).take 150) = true := by decide +kernel

end WildD07
