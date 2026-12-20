import Q484.Checker.Signatures
import Q484.HeightGrid.DiscSelection
import Q484.HeightGrid.JetGrid
import Q484.HeightGrid.JetLayer
import Q484.HeightGrid.JetMarkedLayer
import Q484.HeightGrid.JetSeries
import Q484.HeightGrid.JetTail
import Q484.HeightGrid.JetTransport
import Q484.HeightGrid.LocalData
import Q484.HeightGrid.MarkedJet
import Q484.HeightGrid.MatrixSelection
import Q484.HeightGrid.MatrixTrace
import Q484.HeightGrid.Multiplier
import Q484.HeightGrid.NetworkSelect
import Q484.HeightGrid.Nodes
import Q484.HeightGrid.NodesCost
import Q484.HeightGrid.NodesFull
import Q484.HeightGrid.NodesNorm
import Q484.HeightGrid.NodesStage
import Q484.HeightGrid.PairedSite
import Q484.HeightGrid.Paths
import Q484.HeightGrid.PostSelect
import Q484.HeightGrid.ReceivingPaths
import Q484.HeightGrid.Residual
import Q484.HeightGrid.Samples
import Q484.HeightGrid.SamplesBridge
import Q484.HeightGrid.SamplesCols
import Q484.HeightGrid.SamplesContract
import Q484.HeightGrid.SamplesMatrix
import Q484.HeightGrid.SamplesNormalized
import Q484.HeightGrid.SelectedPaths
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option maxRecDepth 16384
set_option pp.maxSteps 10000000
run_cmd Q484.Checker.signatures `Q484.HeightGrid.DiscSelection
run_cmd Q484.Checker.signatures `Q484.HeightGrid.JetGrid
run_cmd Q484.Checker.signatures `Q484.HeightGrid.JetLayer
run_cmd Q484.Checker.signatures `Q484.HeightGrid.JetMarkedLayer
run_cmd Q484.Checker.signatures `Q484.HeightGrid.JetSeries
run_cmd Q484.Checker.signatures `Q484.HeightGrid.JetTail
run_cmd Q484.Checker.signatures `Q484.HeightGrid.JetTransport
run_cmd Q484.Checker.signatures `Q484.HeightGrid.LocalData
run_cmd Q484.Checker.signatures `Q484.HeightGrid.MarkedJet
run_cmd Q484.Checker.signatures `Q484.HeightGrid.MatrixSelection
run_cmd Q484.Checker.signatures `Q484.HeightGrid.MatrixTrace
run_cmd Q484.Checker.signatures `Q484.HeightGrid.Multiplier
run_cmd Q484.Checker.signatures `Q484.HeightGrid.NetworkSelect
run_cmd Q484.Checker.signatures `Q484.HeightGrid.Nodes
run_cmd Q484.Checker.signatures `Q484.HeightGrid.NodesCost
run_cmd Q484.Checker.signatures `Q484.HeightGrid.NodesFull
run_cmd Q484.Checker.signatures `Q484.HeightGrid.NodesNorm
run_cmd Q484.Checker.signatures `Q484.HeightGrid.NodesStage
run_cmd Q484.Checker.signatures `Q484.HeightGrid.PairedSite
run_cmd Q484.Checker.signatures `Q484.HeightGrid.Paths
run_cmd Q484.Checker.signatures `Q484.HeightGrid.PostSelect
run_cmd Q484.Checker.signatures `Q484.HeightGrid.ReceivingPaths
run_cmd Q484.Checker.signatures `Q484.HeightGrid.Residual
run_cmd Q484.Checker.signatures `Q484.HeightGrid.Samples
run_cmd Q484.Checker.signatures `Q484.HeightGrid.SamplesBridge
run_cmd Q484.Checker.signatures `Q484.HeightGrid.SamplesCols
run_cmd Q484.Checker.signatures `Q484.HeightGrid.SamplesContract
run_cmd Q484.Checker.signatures `Q484.HeightGrid.SamplesMatrix
run_cmd Q484.Checker.signatures `Q484.HeightGrid.SamplesNormalized
run_cmd Q484.Checker.signatures `Q484.HeightGrid.SelectedPaths
