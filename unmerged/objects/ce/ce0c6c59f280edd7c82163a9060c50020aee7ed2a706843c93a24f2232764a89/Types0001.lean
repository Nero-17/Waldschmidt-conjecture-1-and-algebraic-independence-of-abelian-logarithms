import Q484.Checker.Signatures
import Q484.Arch.TraceBasis
import Q484.Arch.TraceChart
import Q484.Arch.TracePolynomial
import Q484.Arch.Translation
import Q484.Arch.Uniform
import Q484.Arch.UnitCircle
import Q484.Arch.Volume
import Q484.Compression.ActionMatrix
import Q484.Compression.AmbientCharacter
import Q484.Compression.Assembly
import Q484.Compression.BlockRank
import Q484.Compression.Blocks
import Q484.Compression.Boundary
import Q484.Compression.BoundedGrid
import Q484.Compression.BoundedJet
import Q484.Compression.BoundedMode
import Q484.Compression.BoundedRectangle
import Q484.Compression.BoundedSelection
import Q484.Compression.BoxAction
import Q484.Compression.BoxCount
import Q484.Compression.BoxLayer
import Q484.Compression.BoxRank
import Q484.Compression.ChainBudget
import Q484.Compression.ChainOutput
import Q484.Compression.CharacterCount
import Q484.Compression.CollapseBounds
import Q484.Compression.CollapseCorner
import Q484.Compression.CollapsedEquiv
import Q484.Compression.CollapsedEval
import Q484.Compression.CollapsedRank
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option maxRecDepth 16384
set_option pp.maxSteps 10000000
run_cmd Q484.Checker.signatures `Q484.Arch.TraceBasis
run_cmd Q484.Checker.signatures `Q484.Arch.TraceChart
run_cmd Q484.Checker.signatures `Q484.Arch.TracePolynomial
run_cmd Q484.Checker.signatures `Q484.Arch.Translation
run_cmd Q484.Checker.signatures `Q484.Arch.Uniform
run_cmd Q484.Checker.signatures `Q484.Arch.UnitCircle
run_cmd Q484.Checker.signatures `Q484.Arch.Volume
run_cmd Q484.Checker.signatures `Q484.Compression.ActionMatrix
run_cmd Q484.Checker.signatures `Q484.Compression.AmbientCharacter
run_cmd Q484.Checker.signatures `Q484.Compression.Assembly
run_cmd Q484.Checker.signatures `Q484.Compression.BlockRank
run_cmd Q484.Checker.signatures `Q484.Compression.Blocks
run_cmd Q484.Checker.signatures `Q484.Compression.Boundary
run_cmd Q484.Checker.signatures `Q484.Compression.BoundedGrid
run_cmd Q484.Checker.signatures `Q484.Compression.BoundedJet
run_cmd Q484.Checker.signatures `Q484.Compression.BoundedMode
run_cmd Q484.Checker.signatures `Q484.Compression.BoundedRectangle
run_cmd Q484.Checker.signatures `Q484.Compression.BoundedSelection
run_cmd Q484.Checker.signatures `Q484.Compression.BoxAction
run_cmd Q484.Checker.signatures `Q484.Compression.BoxCount
run_cmd Q484.Checker.signatures `Q484.Compression.BoxLayer
run_cmd Q484.Checker.signatures `Q484.Compression.BoxRank
run_cmd Q484.Checker.signatures `Q484.Compression.ChainBudget
run_cmd Q484.Checker.signatures `Q484.Compression.ChainOutput
run_cmd Q484.Checker.signatures `Q484.Compression.CharacterCount
run_cmd Q484.Checker.signatures `Q484.Compression.CollapseBounds
run_cmd Q484.Checker.signatures `Q484.Compression.CollapseCorner
run_cmd Q484.Checker.signatures `Q484.Compression.CollapsedEquiv
run_cmd Q484.Checker.signatures `Q484.Compression.CollapsedEval
run_cmd Q484.Checker.signatures `Q484.Compression.CollapsedRank
