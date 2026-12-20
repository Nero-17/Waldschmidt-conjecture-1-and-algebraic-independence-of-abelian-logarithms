import Q484.Checker.Tools
import Q484.SignedFull.SingleMaskedError23
import Q484.SignedFull.SingleMaskedFixedJoint34
import Q484.SignedFull.SingleMaskedGroup23
import Q484.SignedFull.SingleMaskedJoint22
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.SignedFull.SingleMaskedError23
run_cmd Q484.Checker.auditModule `Q484.SignedFull.SingleMaskedFixedJoint34
run_cmd Q484.Checker.auditModule `Q484.SignedFull.SingleMaskedGroup23
run_cmd Q484.Checker.auditModule `Q484.SignedFull.SingleMaskedJoint22
