import Q484.Checker.Tools
import Q484.SignedFull.SingleMaskedLocal23
import Q484.SignedFull.SingleMaskedLocalOrbit25
import Q484.SignedFull.SingleMaskedModels23
import Q484.SignedFull.SingleMaskedOrbit24
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.SignedFull.SingleMaskedLocal23
run_cmd Q484.Checker.auditModule `Q484.SignedFull.SingleMaskedLocalOrbit25
run_cmd Q484.Checker.auditModule `Q484.SignedFull.SingleMaskedModels23
run_cmd Q484.Checker.auditModule `Q484.SignedFull.SingleMaskedOrbit24
