import Q484.Checker.Tools
import Q484.SingleCrystal.DyadicStreamLetterExpansion
import Q484.SingleCrystal.DyadicStreamPriced
import Q484.SingleCrystal.DyadicStreamUnified
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.DyadicStreamLetterExpansion
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.DyadicStreamPriced
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.DyadicStreamUnified
