import Q484.Checker.Signatures
import Q484.Spectral.SweepThresholdRates
import Q484.Spectral.SweepTwoErrors
import Q484.Spectral.SweepUniformSum
import Q484.Spectral.SystemBounds
import Q484.Spectral.SystemIncidence
import Q484.Spectral.SystemZero
import Q484.Spectral.Tail
import Q484.Spectral.TailSelection
import Q484.Spectral.TensorError
import Q484.Spectral.Trace
import Q484.Spectral.TraceBridge
import Q484.Spectral.TraceExclusion
import Q484.Spectral.TransferFactors
import Q484.Spectral.TransferMatch
import Q484.Spectral.TransferOutput
import Q484.Spectral.TransferPath
import Q484.Spectral.TransferPower
import Q484.Spectral.WeightedChain
import Q484.Spectral.WeightedNetwork
import Q484.Spectral.WeightedSampleExclusion
import Q484.Spectral.WholePlane
import Q484.Spectral.WireCorrection
import Q484.Spectral.WireLaw
import Q484.Spectral.WireMain
import Q484.Spectral.WireStep
import Q484.Spectral.WiresOfDiagonal
import Q484.Spread.Abelian
import Q484.Spread.Affine
import Q484.Spread.AffineCommon
import Q484.Spread.AffineCover
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option maxRecDepth 16384
set_option pp.maxSteps 10000000
run_cmd Q484.Checker.signatures `Q484.Spectral.SweepThresholdRates
run_cmd Q484.Checker.signatures `Q484.Spectral.SweepTwoErrors
run_cmd Q484.Checker.signatures `Q484.Spectral.SweepUniformSum
run_cmd Q484.Checker.signatures `Q484.Spectral.SystemBounds
run_cmd Q484.Checker.signatures `Q484.Spectral.SystemIncidence
run_cmd Q484.Checker.signatures `Q484.Spectral.SystemZero
run_cmd Q484.Checker.signatures `Q484.Spectral.Tail
run_cmd Q484.Checker.signatures `Q484.Spectral.TailSelection
run_cmd Q484.Checker.signatures `Q484.Spectral.TensorError
run_cmd Q484.Checker.signatures `Q484.Spectral.Trace
run_cmd Q484.Checker.signatures `Q484.Spectral.TraceBridge
run_cmd Q484.Checker.signatures `Q484.Spectral.TraceExclusion
run_cmd Q484.Checker.signatures `Q484.Spectral.TransferFactors
run_cmd Q484.Checker.signatures `Q484.Spectral.TransferMatch
run_cmd Q484.Checker.signatures `Q484.Spectral.TransferOutput
run_cmd Q484.Checker.signatures `Q484.Spectral.TransferPath
run_cmd Q484.Checker.signatures `Q484.Spectral.TransferPower
run_cmd Q484.Checker.signatures `Q484.Spectral.WeightedChain
run_cmd Q484.Checker.signatures `Q484.Spectral.WeightedNetwork
run_cmd Q484.Checker.signatures `Q484.Spectral.WeightedSampleExclusion
run_cmd Q484.Checker.signatures `Q484.Spectral.WholePlane
run_cmd Q484.Checker.signatures `Q484.Spectral.WireCorrection
run_cmd Q484.Checker.signatures `Q484.Spectral.WireLaw
run_cmd Q484.Checker.signatures `Q484.Spectral.WireMain
run_cmd Q484.Checker.signatures `Q484.Spectral.WireStep
run_cmd Q484.Checker.signatures `Q484.Spectral.WiresOfDiagonal
run_cmd Q484.Checker.signatures `Q484.Spread.Abelian
run_cmd Q484.Checker.signatures `Q484.Spread.Affine
run_cmd Q484.Checker.signatures `Q484.Spread.AffineCommon
run_cmd Q484.Checker.signatures `Q484.Spread.AffineCover
