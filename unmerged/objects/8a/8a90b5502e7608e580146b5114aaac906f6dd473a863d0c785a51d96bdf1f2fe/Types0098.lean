import Q484.Checker.Signatures
import Q484.Quant.DiscHeightActual
import Q484.Quant.DiscHeightChain
import Q484.Quant.DiscHeightDescent
import Q484.Quant.DiscHeightGrid
import Q484.Quant.DiscHeightMixed
import Q484.Quant.DiscHeightSize
import Q484.Quant.DiscHeightStation
import Q484.Quant.DiscNodeCoeff
import Q484.Quant.DiscNodeHeight
import Q484.Quant.DiscOverhead
import Q484.Quant.DiscPlaces
import Q484.Quant.DiscTail
import Q484.Quant.DiscTolerance
import Q484.Quant.DiscWidth
import Q484.Quant.DivisionCost
import Q484.Quant.DivisionSequence
import Q484.Quant.Eval
import Q484.Quant.EventUpper
import Q484.Quant.Exclusion
import Q484.Quant.Failure
import Q484.Quant.FixedNode
import Q484.Quant.Fraction
import Q484.Quant.FunctionalHeight
import Q484.Quant.Galois
import Q484.Quant.GaloisGrid
import Q484.Quant.GaloisStable
import Q484.Quant.Grid
import Q484.Quant.GroupBudget
import Q484.Quant.Height
import Q484.Quant.Input
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option maxRecDepth 16384
set_option pp.maxSteps 10000000
run_cmd Q484.Checker.signatures `Q484.Quant.DiscHeightActual
run_cmd Q484.Checker.signatures `Q484.Quant.DiscHeightChain
run_cmd Q484.Checker.signatures `Q484.Quant.DiscHeightDescent
run_cmd Q484.Checker.signatures `Q484.Quant.DiscHeightGrid
run_cmd Q484.Checker.signatures `Q484.Quant.DiscHeightMixed
run_cmd Q484.Checker.signatures `Q484.Quant.DiscHeightSize
run_cmd Q484.Checker.signatures `Q484.Quant.DiscHeightStation
run_cmd Q484.Checker.signatures `Q484.Quant.DiscNodeCoeff
run_cmd Q484.Checker.signatures `Q484.Quant.DiscNodeHeight
run_cmd Q484.Checker.signatures `Q484.Quant.DiscOverhead
run_cmd Q484.Checker.signatures `Q484.Quant.DiscPlaces
run_cmd Q484.Checker.signatures `Q484.Quant.DiscTail
run_cmd Q484.Checker.signatures `Q484.Quant.DiscTolerance
run_cmd Q484.Checker.signatures `Q484.Quant.DiscWidth
run_cmd Q484.Checker.signatures `Q484.Quant.DivisionCost
run_cmd Q484.Checker.signatures `Q484.Quant.DivisionSequence
run_cmd Q484.Checker.signatures `Q484.Quant.Eval
run_cmd Q484.Checker.signatures `Q484.Quant.EventUpper
run_cmd Q484.Checker.signatures `Q484.Quant.Exclusion
run_cmd Q484.Checker.signatures `Q484.Quant.Failure
run_cmd Q484.Checker.signatures `Q484.Quant.FixedNode
run_cmd Q484.Checker.signatures `Q484.Quant.Fraction
run_cmd Q484.Checker.signatures `Q484.Quant.FunctionalHeight
run_cmd Q484.Checker.signatures `Q484.Quant.Galois
run_cmd Q484.Checker.signatures `Q484.Quant.GaloisGrid
run_cmd Q484.Checker.signatures `Q484.Quant.GaloisStable
run_cmd Q484.Checker.signatures `Q484.Quant.Grid
run_cmd Q484.Checker.signatures `Q484.Quant.GroupBudget
run_cmd Q484.Checker.signatures `Q484.Quant.Height
run_cmd Q484.Checker.signatures `Q484.Quant.Input
