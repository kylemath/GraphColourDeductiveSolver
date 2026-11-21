import WildRules09

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace WildD09
open WildcardCore

theorem embs_ok_3 : checkEmbListTrie 9 cfgTrie10 ((embs.drop 450).take 150) = true := by decide +kernel
theorem embs_ok_4 : checkEmbListTrie 9 cfgTrie10 ((embs.drop 600).take 150) = true := by decide +kernel
theorem embs_ok_5 : checkEmbListTrie 9 cfgTrie10 ((embs.drop 750).take 150) = true := by decide +kernel

end WildD09
