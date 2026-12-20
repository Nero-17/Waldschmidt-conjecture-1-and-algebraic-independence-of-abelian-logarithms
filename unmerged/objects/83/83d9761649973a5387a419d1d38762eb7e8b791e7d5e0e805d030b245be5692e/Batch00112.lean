import Q484.Checker.Tools
import Q484.Unnumbered.SixOutside
import Q484.Unnumbered.SixSpanReduction
import Q484.Unnumbered.SixSym
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Q484.Checker.auditModule `Q484.Unnumbered.SixOutside
run_cmd Q484.Checker.auditModule `Q484.Unnumbered.SixSpanReduction
run_cmd Q484.Checker.auditModule `Q484.Unnumbered.SixSym
