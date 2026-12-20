import Q484.Checker.Signatures
import Q484.Tensor.WordEval
import Q484.Tensor.WordLifts
import Q484.Tensor.WordMap
import Q484.Tensor.WordNorm
import Q484.Tensor.WordScale
import Q484.Upper.Budget
import Q484.Upper.Count
import Q484.Upper.Dual
import Q484.Upper.Event
import Q484.Upper.Trace
import Q484.Upper.Vary
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.maxSteps 1000000
run_cmd Q484.Checker.signatures `Q484.Tensor.WordEval
run_cmd Q484.Checker.signatures `Q484.Tensor.WordLifts
run_cmd Q484.Checker.signatures `Q484.Tensor.WordMap
run_cmd Q484.Checker.signatures `Q484.Tensor.WordNorm
run_cmd Q484.Checker.signatures `Q484.Tensor.WordScale
run_cmd Q484.Checker.signatures `Q484.Upper.Budget
run_cmd Q484.Checker.signatures `Q484.Upper.Count
run_cmd Q484.Checker.signatures `Q484.Upper.Dual
run_cmd Q484.Checker.signatures `Q484.Upper.Event
run_cmd Q484.Checker.signatures `Q484.Upper.Trace
run_cmd Q484.Checker.signatures `Q484.Upper.Vary
