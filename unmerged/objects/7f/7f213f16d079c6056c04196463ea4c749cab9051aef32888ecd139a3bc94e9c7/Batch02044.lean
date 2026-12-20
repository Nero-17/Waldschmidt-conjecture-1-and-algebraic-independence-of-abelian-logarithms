import Q484.Checker.Tools
import Q484.Unnumbered.JacImage
import Q484.Unnumbered.RectFive
import Q484.Unnumbered.RectNorms
import Q484.Unnumbered.RectPrice
import Q484.Unnumbered.RectReduction
import Q484.Unnumbered.RectSep
import Q484.Unnumbered.RectSubgroup
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Q484.Checker.auditModule `Q484.Unnumbered.JacImage
run_cmd Q484.Checker.auditModule `Q484.Unnumbered.RectFive
run_cmd Q484.Checker.auditModule `Q484.Unnumbered.RectNorms
run_cmd Q484.Checker.auditModule `Q484.Unnumbered.RectPrice
run_cmd Q484.Checker.auditModule `Q484.Unnumbered.RectReduction
run_cmd Q484.Checker.auditModule `Q484.Unnumbered.RectSep
run_cmd Q484.Checker.auditModule `Q484.Unnumbered.RectSubgroup
