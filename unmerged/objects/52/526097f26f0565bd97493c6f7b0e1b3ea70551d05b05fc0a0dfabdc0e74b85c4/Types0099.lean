import Q484.Checker.Signatures
import Q484.Quant.SmallPairedTrace
import Q484.Quant.SmallResidual
import Q484.Quant.SmallSelectedTrace
import Q484.Quant.Stability
import Q484.Quant.Stage
import Q484.Quant.StageEnvelope
import Q484.Quant.StageHeight
import Q484.Quant.StageLevel
import Q484.Quant.StageMonotone
import Q484.Quant.StagePaper
import Q484.Quant.StageRank
import Q484.Quant.StageRows
import Q484.Quant.StationCharge
import Q484.Quant.StationCoordinate
import Q484.Quant.StationDen
import Q484.Quant.StationGridBounded
import Q484.Quant.StationGridLabels
import Q484.Quant.StationMultiplier
import Q484.Quant.StationReceive
import Q484.Quant.StationSup
import Q484.Quant.SuppliedAvoidance
import Q484.Quant.Support
import Q484.Quant.SymmetricRank
import Q484.Quant.Trace
import Q484.Quant.Transfer
import Q484.Quant.Uniform
import Q484.Quant.UniformGrid
import Q484.Quant.UniformJoint
import Q484.Quant.WindowProduct
import Q484.Rank.AbelianRank
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option maxRecDepth 16384
set_option pp.maxSteps 10000000
run_cmd Q484.Checker.signatures `Q484.Quant.SmallPairedTrace
run_cmd Q484.Checker.signatures `Q484.Quant.SmallResidual
run_cmd Q484.Checker.signatures `Q484.Quant.SmallSelectedTrace
run_cmd Q484.Checker.signatures `Q484.Quant.Stability
run_cmd Q484.Checker.signatures `Q484.Quant.Stage
run_cmd Q484.Checker.signatures `Q484.Quant.StageEnvelope
run_cmd Q484.Checker.signatures `Q484.Quant.StageHeight
run_cmd Q484.Checker.signatures `Q484.Quant.StageLevel
run_cmd Q484.Checker.signatures `Q484.Quant.StageMonotone
run_cmd Q484.Checker.signatures `Q484.Quant.StagePaper
run_cmd Q484.Checker.signatures `Q484.Quant.StageRank
run_cmd Q484.Checker.signatures `Q484.Quant.StageRows
run_cmd Q484.Checker.signatures `Q484.Quant.StationCharge
run_cmd Q484.Checker.signatures `Q484.Quant.StationCoordinate
run_cmd Q484.Checker.signatures `Q484.Quant.StationDen
run_cmd Q484.Checker.signatures `Q484.Quant.StationGridBounded
run_cmd Q484.Checker.signatures `Q484.Quant.StationGridLabels
run_cmd Q484.Checker.signatures `Q484.Quant.StationMultiplier
run_cmd Q484.Checker.signatures `Q484.Quant.StationReceive
run_cmd Q484.Checker.signatures `Q484.Quant.StationSup
run_cmd Q484.Checker.signatures `Q484.Quant.SuppliedAvoidance
run_cmd Q484.Checker.signatures `Q484.Quant.Support
run_cmd Q484.Checker.signatures `Q484.Quant.SymmetricRank
run_cmd Q484.Checker.signatures `Q484.Quant.Trace
run_cmd Q484.Checker.signatures `Q484.Quant.Transfer
run_cmd Q484.Checker.signatures `Q484.Quant.Uniform
run_cmd Q484.Checker.signatures `Q484.Quant.UniformGrid
run_cmd Q484.Checker.signatures `Q484.Quant.UniformJoint
run_cmd Q484.Checker.signatures `Q484.Quant.WindowProduct
run_cmd Q484.Checker.signatures `Q484.Rank.AbelianRank
