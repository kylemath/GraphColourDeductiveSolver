import DampedRules14
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
namespace DampedD14
open DampedB2Core
theorem embs_file_0_ok : checkEmbListTrie 14 cfgTrie10 (embs.drop 0) = true := by decide +kernel
end DampedD14
