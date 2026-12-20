import Q484.Checker.Signatures
import Q484.Corners.Fusion
import Q484.Corners.Global
import Q484.Corners.GlobalPhase
import Q484.Corners.GlobalShift
import Q484.Corners.Homogenize
import Q484.Corners.Joint
import Q484.Corners.LabelEquiv
import Q484.Corners.Lift
import Q484.Corners.Permutation
import Q484.Corners.Physical
import Q484.Corners.PhysicalCoupling
import Q484.Corners.PhysicalShift
import Q484.Corners.Readout
import Q484.Corners.Reorder
import Q484.Corners.Scalar
import Q484.Corners.Taylor
import Q484.Corners.Transport
import Q484.Corners.Weights
import Q484.Criterion.Absorb
import Q484.Criterion.ActualStationGoal
import Q484.Criterion.Adjugate
import Q484.Criterion.AlphabetGrid
import Q484.Criterion.ArithmeticGrid
import Q484.Criterion.Average
import Q484.Criterion.BoundedJet
import Q484.Criterion.BoundedJet30
import Q484.Criterion.BuildTrace
import Q484.Criterion.ChainJet
import Q484.Criterion.ChainModel
import Q484.Criterion.ClearAndSelect
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option maxRecDepth 16384
set_option pp.maxSteps 10000000
run_cmd Q484.Checker.signatures `Q484.Corners.Fusion
run_cmd Q484.Checker.signatures `Q484.Corners.Global
run_cmd Q484.Checker.signatures `Q484.Corners.GlobalPhase
run_cmd Q484.Checker.signatures `Q484.Corners.GlobalShift
run_cmd Q484.Checker.signatures `Q484.Corners.Homogenize
run_cmd Q484.Checker.signatures `Q484.Corners.Joint
run_cmd Q484.Checker.signatures `Q484.Corners.LabelEquiv
run_cmd Q484.Checker.signatures `Q484.Corners.Lift
run_cmd Q484.Checker.signatures `Q484.Corners.Permutation
run_cmd Q484.Checker.signatures `Q484.Corners.Physical
run_cmd Q484.Checker.signatures `Q484.Corners.PhysicalCoupling
run_cmd Q484.Checker.signatures `Q484.Corners.PhysicalShift
run_cmd Q484.Checker.signatures `Q484.Corners.Readout
run_cmd Q484.Checker.signatures `Q484.Corners.Reorder
run_cmd Q484.Checker.signatures `Q484.Corners.Scalar
run_cmd Q484.Checker.signatures `Q484.Corners.Taylor
run_cmd Q484.Checker.signatures `Q484.Corners.Transport
run_cmd Q484.Checker.signatures `Q484.Corners.Weights
run_cmd Q484.Checker.signatures `Q484.Criterion.Absorb
run_cmd Q484.Checker.signatures `Q484.Criterion.ActualStationGoal
run_cmd Q484.Checker.signatures `Q484.Criterion.Adjugate
run_cmd Q484.Checker.signatures `Q484.Criterion.AlphabetGrid
run_cmd Q484.Checker.signatures `Q484.Criterion.ArithmeticGrid
run_cmd Q484.Checker.signatures `Q484.Criterion.Average
run_cmd Q484.Checker.signatures `Q484.Criterion.BoundedJet
run_cmd Q484.Checker.signatures `Q484.Criterion.BoundedJet30
run_cmd Q484.Checker.signatures `Q484.Criterion.BuildTrace
run_cmd Q484.Checker.signatures `Q484.Criterion.ChainJet
run_cmd Q484.Checker.signatures `Q484.Criterion.ChainModel
run_cmd Q484.Checker.signatures `Q484.Criterion.ClearAndSelect
