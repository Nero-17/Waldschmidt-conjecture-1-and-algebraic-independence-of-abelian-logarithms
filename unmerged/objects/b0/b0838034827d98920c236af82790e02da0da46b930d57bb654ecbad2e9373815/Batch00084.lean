import Q484.Checker.Tools
import Q484.SignedFull.SinglePhysicalJets83
import Q484.SignedFull.SingleRetained83
import Q484.SignedFull.SingleSharedChart
import Q484.SignedFull.SingleStageDirection83
import Q484.Unnumbered20.NormalPackedObstruction
import Q484.Unnumbered20.NormalProfileObstruction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Q484.Checker.auditModule `Q484.SignedFull.SinglePhysicalJets83
run_cmd Q484.Checker.auditModule `Q484.SignedFull.SingleRetained83
run_cmd Q484.Checker.auditModule `Q484.SignedFull.SingleSharedChart
run_cmd Q484.Checker.auditModule `Q484.SignedFull.SingleStageDirection83
run_cmd Q484.Checker.auditModule `Q484.Unnumbered20.NormalPackedObstruction
run_cmd Q484.Checker.auditModule `Q484.Unnumbered20.NormalProfileObstruction
