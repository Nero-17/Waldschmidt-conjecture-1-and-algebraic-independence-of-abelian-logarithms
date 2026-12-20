import Q484.Checker.Tools
import Q484.Unnumbered20.ScaledRound
import Q484.Unnumbered20.SixMatrix
import Q484.Unnumbered20.SixSat
import Q484.Unnumbered20.SmallDistance
import Q484.Unnumbered20.SmallGrid
import Q484.Unnumbered20.SmallLimit
import Q484.Unnumbered20.SmallUse
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Q484.Checker.auditModule `Q484.Unnumbered20.ScaledRound
run_cmd Q484.Checker.auditModule `Q484.Unnumbered20.SixMatrix
run_cmd Q484.Checker.auditModule `Q484.Unnumbered20.SixSat
run_cmd Q484.Checker.auditModule `Q484.Unnumbered20.SmallDistance
run_cmd Q484.Checker.auditModule `Q484.Unnumbered20.SmallGrid
run_cmd Q484.Checker.auditModule `Q484.Unnumbered20.SmallLimit
run_cmd Q484.Checker.auditModule `Q484.Unnumbered20.SmallUse
