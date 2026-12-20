import Q484.Checker.Signatures
import Q484.Compression.Trunc
import Q484.Compression.Vand
import Q484.Compression.VandBounds
import Q484.Compression.WeightedCoset
import Q484.Compression.WeightedCost
import Q484.Compression.WeightedEntry
import Q484.Compression.WeightedGrid
import Q484.Compression.WeightedGrowth
import Q484.Compression.WeightedLocal
import Q484.Compression.WeightedPaper
import Q484.Compression.WeightedPhase
import Q484.Compression.WeightedScale
import Q484.Compression.WeightedStream
import Q484.Compression.WeightedWidth
import Q484.Corners.Atoms
import Q484.Corners.BlockPhase
import Q484.Corners.BlockShift
import Q484.Corners.Coordinate
import Q484.Corners.Cross
import Q484.Corners.Finite
import Q484.Corners.Fusion
import Q484.Corners.Global
import Q484.Corners.GlobalShift
import Q484.Corners.Homogenize
import Q484.Corners.Joint
import Q484.Corners.LabelEquiv
import Q484.Corners.Lift
import Q484.Corners.Permutation
import Q484.Corners.Physical
import Q484.Corners.Readout
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option maxRecDepth 16384
set_option pp.maxSteps 10000000
run_cmd Q484.Checker.signatures `Q484.Compression.Trunc
run_cmd Q484.Checker.signatures `Q484.Compression.Vand
run_cmd Q484.Checker.signatures `Q484.Compression.VandBounds
run_cmd Q484.Checker.signatures `Q484.Compression.WeightedCoset
run_cmd Q484.Checker.signatures `Q484.Compression.WeightedCost
run_cmd Q484.Checker.signatures `Q484.Compression.WeightedEntry
run_cmd Q484.Checker.signatures `Q484.Compression.WeightedGrid
run_cmd Q484.Checker.signatures `Q484.Compression.WeightedGrowth
run_cmd Q484.Checker.signatures `Q484.Compression.WeightedLocal
run_cmd Q484.Checker.signatures `Q484.Compression.WeightedPaper
run_cmd Q484.Checker.signatures `Q484.Compression.WeightedPhase
run_cmd Q484.Checker.signatures `Q484.Compression.WeightedScale
run_cmd Q484.Checker.signatures `Q484.Compression.WeightedStream
run_cmd Q484.Checker.signatures `Q484.Compression.WeightedWidth
run_cmd Q484.Checker.signatures `Q484.Corners.Atoms
run_cmd Q484.Checker.signatures `Q484.Corners.BlockPhase
run_cmd Q484.Checker.signatures `Q484.Corners.BlockShift
run_cmd Q484.Checker.signatures `Q484.Corners.Coordinate
run_cmd Q484.Checker.signatures `Q484.Corners.Cross
run_cmd Q484.Checker.signatures `Q484.Corners.Finite
run_cmd Q484.Checker.signatures `Q484.Corners.Fusion
run_cmd Q484.Checker.signatures `Q484.Corners.Global
run_cmd Q484.Checker.signatures `Q484.Corners.GlobalShift
run_cmd Q484.Checker.signatures `Q484.Corners.Homogenize
run_cmd Q484.Checker.signatures `Q484.Corners.Joint
run_cmd Q484.Checker.signatures `Q484.Corners.LabelEquiv
run_cmd Q484.Checker.signatures `Q484.Corners.Lift
run_cmd Q484.Checker.signatures `Q484.Corners.Permutation
run_cmd Q484.Checker.signatures `Q484.Corners.Physical
run_cmd Q484.Checker.signatures `Q484.Corners.Readout
