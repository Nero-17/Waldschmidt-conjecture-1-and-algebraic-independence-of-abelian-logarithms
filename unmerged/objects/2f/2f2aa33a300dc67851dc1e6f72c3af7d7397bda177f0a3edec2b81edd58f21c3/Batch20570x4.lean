import Q484.Checker.Tools
import Q484.SignedFull.SingleLetterSum83
import Q484.SignedFull.SingleLocalBad
import Q484.SignedFull.SingleLocalModel83
import Q484.SignedFull.SingleMaskedBudgetOrbit28
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.SignedFull.SingleLetterSum83
run_cmd Q484.Checker.auditModule `Q484.SignedFull.SingleLocalBad
run_cmd Q484.Checker.auditModule `Q484.SignedFull.SingleLocalModel83
run_cmd Q484.Checker.auditModule `Q484.SignedFull.SingleMaskedBudgetOrbit28
