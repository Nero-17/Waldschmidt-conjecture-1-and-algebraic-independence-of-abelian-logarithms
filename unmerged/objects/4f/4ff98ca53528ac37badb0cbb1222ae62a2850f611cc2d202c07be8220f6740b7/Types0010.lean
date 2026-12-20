import Q484.Checker.Signatures
import Q484.Compression.SplitCorner
import Q484.Compression.SplitPhase
import Q484.Compression.StationError
import Q484.Compression.Substitution
import Q484.Compression.SubstitutionInverse
import Q484.Compression.SubstitutionTruncated
import Q484.Compression.TangentTiles
import Q484.Compression.Taylor
import Q484.Compression.TaylorBounds
import Q484.Compression.TaylorProduct
import Q484.Compression.TaylorReindex
import Q484.Compression.Tile
import Q484.Compression.TileGrouping
import Q484.Compression.TileLabels
import Q484.Compression.TileResidue
import Q484.Compression.Transport
import Q484.Compression.Trunc
import Q484.Compression.Vand
import Q484.Compression.VandBounds
import Q484.Compression.WeightedGrid
import Q484.Criterion.Absorb
import Q484.Criterion.ActualStationGoal
import Q484.Criterion.Adjugate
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
run_cmd Q484.Checker.signatures `Q484.Compression.SplitCorner
run_cmd Q484.Checker.signatures `Q484.Compression.SplitPhase
run_cmd Q484.Checker.signatures `Q484.Compression.StationError
run_cmd Q484.Checker.signatures `Q484.Compression.Substitution
run_cmd Q484.Checker.signatures `Q484.Compression.SubstitutionInverse
run_cmd Q484.Checker.signatures `Q484.Compression.SubstitutionTruncated
run_cmd Q484.Checker.signatures `Q484.Compression.TangentTiles
run_cmd Q484.Checker.signatures `Q484.Compression.Taylor
run_cmd Q484.Checker.signatures `Q484.Compression.TaylorBounds
run_cmd Q484.Checker.signatures `Q484.Compression.TaylorProduct
run_cmd Q484.Checker.signatures `Q484.Compression.TaylorReindex
run_cmd Q484.Checker.signatures `Q484.Compression.Tile
run_cmd Q484.Checker.signatures `Q484.Compression.TileGrouping
run_cmd Q484.Checker.signatures `Q484.Compression.TileLabels
run_cmd Q484.Checker.signatures `Q484.Compression.TileResidue
run_cmd Q484.Checker.signatures `Q484.Compression.Transport
run_cmd Q484.Checker.signatures `Q484.Compression.Trunc
run_cmd Q484.Checker.signatures `Q484.Compression.Vand
run_cmd Q484.Checker.signatures `Q484.Compression.VandBounds
run_cmd Q484.Checker.signatures `Q484.Compression.WeightedGrid
run_cmd Q484.Checker.signatures `Q484.Criterion.Absorb
run_cmd Q484.Checker.signatures `Q484.Criterion.ActualStationGoal
run_cmd Q484.Checker.signatures `Q484.Criterion.Adjugate
run_cmd Q484.Checker.signatures `Q484.Criterion.Average
run_cmd Q484.Checker.signatures `Q484.Criterion.BoundedJet
run_cmd Q484.Checker.signatures `Q484.Criterion.BoundedJet30
run_cmd Q484.Checker.signatures `Q484.Criterion.BuildTrace
run_cmd Q484.Checker.signatures `Q484.Criterion.ChainJet
run_cmd Q484.Checker.signatures `Q484.Criterion.ChainModel
run_cmd Q484.Checker.signatures `Q484.Criterion.ClearAndSelect
