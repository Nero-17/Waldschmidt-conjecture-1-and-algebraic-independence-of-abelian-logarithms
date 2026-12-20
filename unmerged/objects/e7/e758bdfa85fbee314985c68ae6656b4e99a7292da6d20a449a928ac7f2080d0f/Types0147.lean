import Q484.Checker.Signatures
import Q484.Spectral.PolynomialStepMass
import Q484.Spectral.PolynomialStepRound
import Q484.Spectral.PowerError
import Q484.Spectral.PowerPrecision
import Q484.Spectral.PowerTraceError
import Q484.Spectral.PowerTraceRound
import Q484.Spectral.RealProjectionError
import Q484.Spectral.ReindexGauge
import Q484.Spectral.RepeatedChainBound
import Q484.Spectral.RepeatedStepCost
import Q484.Spectral.RestrictedPlacement
import Q484.Spectral.RestrictionCost
import Q484.Spectral.SampleExclusion
import Q484.Spectral.SampleGaussian
import Q484.Spectral.SampleGlobal
import Q484.Spectral.SampleMass
import Q484.Spectral.SampleNetworkExclusion
import Q484.Spectral.SampleProjection
import Q484.Spectral.SampleTraceError
import Q484.Spectral.SampleTraceRound
import Q484.Spectral.ScalarCost
import Q484.Spectral.ScaleChange
import Q484.Spectral.Selector
import Q484.Spectral.SelectorChain
import Q484.Spectral.SharedHypergraph
import Q484.Spectral.SharedNonzero
import Q484.Spectral.ShiftedLaurent
import Q484.Spectral.SignGram
import Q484.Spectral.SignedAssignedBound
import Q484.Spectral.SignedRepeatedBound
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option maxRecDepth 16384
set_option pp.maxSteps 10000000
run_cmd Q484.Checker.signatures `Q484.Spectral.PolynomialStepMass
run_cmd Q484.Checker.signatures `Q484.Spectral.PolynomialStepRound
run_cmd Q484.Checker.signatures `Q484.Spectral.PowerError
run_cmd Q484.Checker.signatures `Q484.Spectral.PowerPrecision
run_cmd Q484.Checker.signatures `Q484.Spectral.PowerTraceError
run_cmd Q484.Checker.signatures `Q484.Spectral.PowerTraceRound
run_cmd Q484.Checker.signatures `Q484.Spectral.RealProjectionError
run_cmd Q484.Checker.signatures `Q484.Spectral.ReindexGauge
run_cmd Q484.Checker.signatures `Q484.Spectral.RepeatedChainBound
run_cmd Q484.Checker.signatures `Q484.Spectral.RepeatedStepCost
run_cmd Q484.Checker.signatures `Q484.Spectral.RestrictedPlacement
run_cmd Q484.Checker.signatures `Q484.Spectral.RestrictionCost
run_cmd Q484.Checker.signatures `Q484.Spectral.SampleExclusion
run_cmd Q484.Checker.signatures `Q484.Spectral.SampleGaussian
run_cmd Q484.Checker.signatures `Q484.Spectral.SampleGlobal
run_cmd Q484.Checker.signatures `Q484.Spectral.SampleMass
run_cmd Q484.Checker.signatures `Q484.Spectral.SampleNetworkExclusion
run_cmd Q484.Checker.signatures `Q484.Spectral.SampleProjection
run_cmd Q484.Checker.signatures `Q484.Spectral.SampleTraceError
run_cmd Q484.Checker.signatures `Q484.Spectral.SampleTraceRound
run_cmd Q484.Checker.signatures `Q484.Spectral.ScalarCost
run_cmd Q484.Checker.signatures `Q484.Spectral.ScaleChange
run_cmd Q484.Checker.signatures `Q484.Spectral.Selector
run_cmd Q484.Checker.signatures `Q484.Spectral.SelectorChain
run_cmd Q484.Checker.signatures `Q484.Spectral.SharedHypergraph
run_cmd Q484.Checker.signatures `Q484.Spectral.SharedNonzero
run_cmd Q484.Checker.signatures `Q484.Spectral.ShiftedLaurent
run_cmd Q484.Checker.signatures `Q484.Spectral.SignGram
run_cmd Q484.Checker.signatures `Q484.Spectral.SignedAssignedBound
run_cmd Q484.Checker.signatures `Q484.Spectral.SignedRepeatedBound
