import Q484.Checker.Signatures
import Q484.Smooth.StationDen
import Q484.Smooth.StationSize
import Q484.Smooth.Tail
import Q484.Smooth.TailBudget
import Q484.Smooth.TensorColumn
import Q484.Smooth.TensorCorrection
import Q484.Smooth.TensorJet
import Q484.Smooth.TensorLayers
import Q484.Smooth.TensorShift
import Q484.Smooth.TensorWave
import Q484.Smooth.TestStation
import Q484.Smooth.Truncate
import Q484.Smooth.TruncateInv
import Q484.Smooth.WaveActive
import Q484.Smooth.WaveBasis
import Q484.Smooth.WaveExpand
import Q484.Smooth.WaveInactive
import Q484.Smooth.WaveLiftRank
import Q484.Smooth.WaveNorm
import Q484.Smooth.WaveRank
import Q484.Smooth.WaveTransfer
import Q484.Smooth.WeightRound
import Q484.Smooth.WeightedError
import Q484.Smooth.WeightedNorm
import Q484.Smooth.WeightedStation
import Q484.Smooth.WholeWord
import Q484.Smooth.WordDen
import Q484.Smooth.WordPhase
import Q484.Smooth.WordSplit
import Q484.Spectral.ATG
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option maxRecDepth 16384
set_option pp.maxSteps 10000000
run_cmd Q484.Checker.signatures `Q484.Smooth.StationDen
run_cmd Q484.Checker.signatures `Q484.Smooth.StationSize
run_cmd Q484.Checker.signatures `Q484.Smooth.Tail
run_cmd Q484.Checker.signatures `Q484.Smooth.TailBudget
run_cmd Q484.Checker.signatures `Q484.Smooth.TensorColumn
run_cmd Q484.Checker.signatures `Q484.Smooth.TensorCorrection
run_cmd Q484.Checker.signatures `Q484.Smooth.TensorJet
run_cmd Q484.Checker.signatures `Q484.Smooth.TensorLayers
run_cmd Q484.Checker.signatures `Q484.Smooth.TensorShift
run_cmd Q484.Checker.signatures `Q484.Smooth.TensorWave
run_cmd Q484.Checker.signatures `Q484.Smooth.TestStation
run_cmd Q484.Checker.signatures `Q484.Smooth.Truncate
run_cmd Q484.Checker.signatures `Q484.Smooth.TruncateInv
run_cmd Q484.Checker.signatures `Q484.Smooth.WaveActive
run_cmd Q484.Checker.signatures `Q484.Smooth.WaveBasis
run_cmd Q484.Checker.signatures `Q484.Smooth.WaveExpand
run_cmd Q484.Checker.signatures `Q484.Smooth.WaveInactive
run_cmd Q484.Checker.signatures `Q484.Smooth.WaveLiftRank
run_cmd Q484.Checker.signatures `Q484.Smooth.WaveNorm
run_cmd Q484.Checker.signatures `Q484.Smooth.WaveRank
run_cmd Q484.Checker.signatures `Q484.Smooth.WaveTransfer
run_cmd Q484.Checker.signatures `Q484.Smooth.WeightRound
run_cmd Q484.Checker.signatures `Q484.Smooth.WeightedError
run_cmd Q484.Checker.signatures `Q484.Smooth.WeightedNorm
run_cmd Q484.Checker.signatures `Q484.Smooth.WeightedStation
run_cmd Q484.Checker.signatures `Q484.Smooth.WholeWord
run_cmd Q484.Checker.signatures `Q484.Smooth.WordDen
run_cmd Q484.Checker.signatures `Q484.Smooth.WordPhase
run_cmd Q484.Checker.signatures `Q484.Smooth.WordSplit
run_cmd Q484.Checker.signatures `Q484.Spectral.ATG
