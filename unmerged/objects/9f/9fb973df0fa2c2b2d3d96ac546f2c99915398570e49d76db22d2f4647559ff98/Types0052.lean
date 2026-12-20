import Q484.Checker.Signatures
import Q484.Upper.Event
import Q484.Upper.Expansion
import Q484.Upper.First
import Q484.Upper.Models
import Q484.Upper.Orbit
import Q484.Upper.Paired
import Q484.Upper.PairedTrace
import Q484.Upper.PowerApprox
import Q484.Upper.PowerModels
import Q484.Upper.Rank
import Q484.Upper.RealPair
import Q484.Upper.Spectral
import Q484.Upper.Trace
import Q484.Upper.Vary
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option maxRecDepth 16384
set_option pp.maxSteps 10000000
run_cmd Q484.Checker.signatures `Q484.Upper.Event
run_cmd Q484.Checker.signatures `Q484.Upper.Expansion
run_cmd Q484.Checker.signatures `Q484.Upper.First
run_cmd Q484.Checker.signatures `Q484.Upper.Models
run_cmd Q484.Checker.signatures `Q484.Upper.Orbit
run_cmd Q484.Checker.signatures `Q484.Upper.Paired
run_cmd Q484.Checker.signatures `Q484.Upper.PairedTrace
run_cmd Q484.Checker.signatures `Q484.Upper.PowerApprox
run_cmd Q484.Checker.signatures `Q484.Upper.PowerModels
run_cmd Q484.Checker.signatures `Q484.Upper.Rank
run_cmd Q484.Checker.signatures `Q484.Upper.RealPair
run_cmd Q484.Checker.signatures `Q484.Upper.Spectral
run_cmd Q484.Checker.signatures `Q484.Upper.Trace
run_cmd Q484.Checker.signatures `Q484.Upper.Vary
