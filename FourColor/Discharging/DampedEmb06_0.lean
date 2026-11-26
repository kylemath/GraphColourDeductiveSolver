import DampedRules06
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
namespace DampedD06
open DampedB2Core
private theorem embs_b_0_0 : checkEmbListTrie 6 cfgTrie10 ((embs.drop 0).take 11) = true := by decide +kernel
theorem embs_file_0_ok : checkEmbListTrie 6 cfgTrie10 ((embs.drop 0).take 11) = true := embs_b_0_0
end DampedD06
