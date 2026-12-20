import Q484.Checker.Tools
import Q484.SingleCrystal.ChainHalfInput
import Q484.SingleCrystal.ChainHalfJet
import Q484.SingleCrystal.ChainHalfLocal
import Q484.SingleCrystal.ChainHalfPriced
import Q484.SingleCrystal.ChainHalfRaw
import Q484.SingleCrystal.ChainPairedBounds
import Q484.SingleCrystal.ChainVariablePriced
import Q484.SingleCrystal.ChainVariableRaw
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainHalfInput
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainHalfJet
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainHalfLocal
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainHalfPriced
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainHalfRaw
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainPairedBounds
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainVariablePriced
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainVariableRaw
