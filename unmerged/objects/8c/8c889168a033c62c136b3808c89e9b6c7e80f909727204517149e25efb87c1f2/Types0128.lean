import Q484.Checker.Signatures
import Q484.Stopping.StageCorrection
import Q484.Stopping.Symmetry
import Q484.Stopping.TensorAction
import Q484.Stopping.Threshold
import Q484.Stopping.Uniform
import Q484.Stopping.VectorDetect
import Q484.TangentBase.Basis
import Q484.TangentBase.Chart
import Q484.TangentBase.Dual
import Q484.TangentBase.Good
import Q484.TangentBase.Group
import Q484.TangentBase.Lift
import Q484.TangentBase.Linear
import Q484.TangentBase.Points
import Q484.TangentBase.Scalar
import Q484.TangentBase.Stalk
import Q484.Tensor.ActualCost
import Q484.Tensor.ActualDegree
import Q484.Tensor.ActualGain
import Q484.Tensor.ActualGridIndex
import Q484.Tensor.ActualLabel
import Q484.Tensor.ActualModel
import Q484.Tensor.ActualRank
import Q484.Tensor.ActualSlice
import Q484.Tensor.AdaptiveHeight
import Q484.Tensor.AllResidual
import Q484.Tensor.ArchDense
import Q484.Tensor.AssignedBlocks
import Q484.Tensor.AssignedChain
import Q484.Tensor.AssignedDegree
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option maxRecDepth 16384
set_option pp.maxSteps 10000000
run_cmd Q484.Checker.signatures `Q484.Stopping.StageCorrection
run_cmd Q484.Checker.signatures `Q484.Stopping.Symmetry
run_cmd Q484.Checker.signatures `Q484.Stopping.TensorAction
run_cmd Q484.Checker.signatures `Q484.Stopping.Threshold
run_cmd Q484.Checker.signatures `Q484.Stopping.Uniform
run_cmd Q484.Checker.signatures `Q484.Stopping.VectorDetect
run_cmd Q484.Checker.signatures `Q484.TangentBase.Basis
run_cmd Q484.Checker.signatures `Q484.TangentBase.Chart
run_cmd Q484.Checker.signatures `Q484.TangentBase.Dual
run_cmd Q484.Checker.signatures `Q484.TangentBase.Good
run_cmd Q484.Checker.signatures `Q484.TangentBase.Group
run_cmd Q484.Checker.signatures `Q484.TangentBase.Lift
run_cmd Q484.Checker.signatures `Q484.TangentBase.Linear
run_cmd Q484.Checker.signatures `Q484.TangentBase.Points
run_cmd Q484.Checker.signatures `Q484.TangentBase.Scalar
run_cmd Q484.Checker.signatures `Q484.TangentBase.Stalk
run_cmd Q484.Checker.signatures `Q484.Tensor.ActualCost
run_cmd Q484.Checker.signatures `Q484.Tensor.ActualDegree
run_cmd Q484.Checker.signatures `Q484.Tensor.ActualGain
run_cmd Q484.Checker.signatures `Q484.Tensor.ActualGridIndex
run_cmd Q484.Checker.signatures `Q484.Tensor.ActualLabel
run_cmd Q484.Checker.signatures `Q484.Tensor.ActualModel
run_cmd Q484.Checker.signatures `Q484.Tensor.ActualRank
run_cmd Q484.Checker.signatures `Q484.Tensor.ActualSlice
run_cmd Q484.Checker.signatures `Q484.Tensor.AdaptiveHeight
run_cmd Q484.Checker.signatures `Q484.Tensor.AllResidual
run_cmd Q484.Checker.signatures `Q484.Tensor.ArchDense
run_cmd Q484.Checker.signatures `Q484.Tensor.AssignedBlocks
run_cmd Q484.Checker.signatures `Q484.Tensor.AssignedChain
run_cmd Q484.Checker.signatures `Q484.Tensor.AssignedDegree
