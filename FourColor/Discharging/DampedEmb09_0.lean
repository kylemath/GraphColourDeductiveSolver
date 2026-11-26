import DampedRules09
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
namespace DampedD09
open DampedB2Core
private theorem embs_b_0_0 : checkEmbListTrie 9 cfgTrie10 ((embs.drop 0).take 111) = true := by decide +kernel
theorem embs_file_0_ok : checkEmbListTrie 9 cfgTrie10 ((embs.drop 0).take 111) = true := embs_b_0_0
end DampedD09
