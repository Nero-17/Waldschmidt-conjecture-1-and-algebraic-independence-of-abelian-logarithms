import Q484.Checker.Tools
import Q484.SignedFull.SingleSharedChart
import Q484.Unnumbered20.NormalRegisterObstruction
import Q484.Unnumbered20.NormalRoundArray
import Q484.Unnumbered20.NormalRoundObstruction
import Q484.Unnumbered20.NormalStationEnd
import Q484.Unnumbered20.NormalStationTree
import Q484.Unnumbered20.SharedSaving
import Q484.Unnumbered20.WidePath
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Q484.Checker.auditModule `Q484.SignedFull.SingleSharedChart
run_cmd Q484.Checker.auditModule `Q484.Unnumbered20.NormalRegisterObstruction
run_cmd Q484.Checker.auditModule `Q484.Unnumbered20.NormalRoundArray
run_cmd Q484.Checker.auditModule `Q484.Unnumbered20.NormalRoundObstruction
run_cmd Q484.Checker.auditModule `Q484.Unnumbered20.NormalStationEnd
run_cmd Q484.Checker.auditModule `Q484.Unnumbered20.NormalStationTree
run_cmd Q484.Checker.auditModule `Q484.Unnumbered20.SharedSaving
run_cmd Q484.Checker.auditModule `Q484.Unnumbered20.WidePath
