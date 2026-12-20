import Q484.Checker.Tools
import Q484.Spectral.TargetPullback
import Q484.Spectral.UnitTerminalFlux
import Q484.Spectral.WiresOfDiagonal
import Q484.Stopping.BoxNodeDirect
import Q484.Stopping.BoxProjectedNodeTolerance
import Q484.Stopping.BoxSelectedNodeBounds
import Q484.Stopping.BoxSelectedNodeCoset
import Q484.Stopping.CollapsedJetBudget
import Q484.Stopping.JetBudget
import Q484.Stopping.JetDimensions
import Q484.Stopping.LargeJetBudget
import Q484.Stopping.NodeCharts
import Q484.Stopping.NodeCoordinates
import Q484.Stopping.NodeDirect
import Q484.Stopping.NodeJetBudget
import Q484.Stopping.NodeWindow
import Q484.Stopping.PhysicalStation
import Q484.Stopping.PhysicalStationProbe
import Q484.Stopping.ProjectedNodeTolerance
import Q484.Stopping.SelectedNodeBounds
import Q484.Stopping.SelectedNodeBudget
import Q484.Stopping.SelectedNodeColumns
import Q484.Stopping.SelectedNodeCoset
import Q484.Stopping.SelectedShift
import Q484.Stopping.TargetPassive
import Q484.Stopping.TargetPassiveScale
import Q484.Stopping.TargetPhaseRank
import Q484.Stopping.TargetPhysicalScale
import Q484.Stopping.TargetPhysicalSplit
import Q484.Stopping.TargetRegisterDimensions
import Q484.Stopping.TargetRegisterSize
import Q484.Stopping.TargetShift
import Q484.Stopping.TargetShift19
import Q484.Stopping.TargetShiftRank
import Q484.Stopping.TargetTowerCard
import Q484.Stopping.TargetTowerCardNat
import Q484.TenBridge.D11AnyLog
import Q484.TenBridge.D11Effective
import Q484.TenBridge.D11Equations
import Q484.TenBridge.D11Matrix
import Q484.TenBridge.RationalGrid
import Q484.Tensor.ActualGridIndex
import Q484.Tensor.AssignedDegree
import Q484.Tensor.AssignedEndpoints
import Q484.Tensor.AssignedFactors
import Q484.Tensor.AssignedFactorsWide
import Q484.Tensor.AssignedNorm
import Q484.Tensor.AssignedOrbit
import Q484.Tensor.BoxProjectedNodeBounds
import Q484.Tensor.BoxSpectralTolerance
import Q484.Tensor.CompressedCost
import Q484.Tensor.CompressedFactors
import Q484.Tensor.CompressedMain
import Q484.Tensor.CompressedSample
import Q484.Tensor.CompressedSystems
import Q484.Tensor.LabelOrbit
import Q484.Tensor.OrbitCompression
import Q484.Tensor.OrbitCompressionBounded
import Q484.Tensor.OrbitSelection
import Q484.Tensor.PackedNode
import Q484.Tensor.PackedPaper
import Q484.Tensor.PackedSystems
import Q484.Tensor.PhysicalBudget
import Q484.Tensor.PhysicalDigits
import Q484.Tensor.PhysicalGauge
import Q484.Tensor.PhysicalGrid
import Q484.Tensor.PhysicalNormBudget
import Q484.Tensor.PhysicalRound
import Q484.Tensor.PhysicalSystems
import Q484.Tensor.ProbeCode
import Q484.Tensor.ProbeDiagonal
import Q484.Tensor.ProbeDiagonalCost
import Q484.Tensor.ProbeEnvelopeGrid
import Q484.Tensor.ProbeEveryNormal
import Q484.Tensor.ProbeFiniteExtension
import Q484.Tensor.ProbeFlatModel
import Q484.Tensor.ProbeGlobalLimit
import Q484.Tensor.ProbeImageSample
import Q484.Tensor.ProbeLimitNormal
import Q484.Tensor.ProbeLimitOrdinary
import Q484.Tensor.ProbeMergedNormal
import Q484.Tensor.ProbeNetworkLaw
import Q484.Tensor.ProbeNodeInputs
import Q484.Tensor.ProbeNormalRead
import Q484.Tensor.ProbeNormalSelector
import Q484.Tensor.ProbeNormalizedSample
import Q484.Tensor.ProbeOneDistance
import Q484.Tensor.ProbeOriginalData
import Q484.Tensor.ProbeOriginalGrid
import Q484.Tensor.ProbeOriginalGridOfMesh
import Q484.Tensor.ProbeOriginalMatrix
import Q484.Tensor.ProbeOriginalPlanar
import Q484.Tensor.ProbeOriginalWeight
import Q484.Tensor.ProbePlanarData
import Q484.Tensor.ProbePlanarOfData
import Q484.Tensor.ProbePlanarSamples
import Q484.Tensor.ProbePlaneSeed
import Q484.Tensor.ProbePortData
import Q484.Tensor.ProbeReadSample
import Q484.Tensor.ProbeSelectorRange
import Q484.Tensor.ProbeSingleNormal
import Q484.Tensor.ProbeSmallComparison
import Q484.Tensor.ProbeSmallPlanar
import Q484.Tensor.ProbeTargetData
import Q484.Tensor.ProbeTargetsLimit
import Q484.Tensor.ProbeTestedSample
import Q484.Tensor.ProbeTripleCost
import Q484.Tensor.ProbeTripleWeight
import Q484.Tensor.ProductComparison
import Q484.Tensor.ProductOfFull
import Q484.Tensor.ProjectedNode
import Q484.Tensor.ProjectedNodeBounds
import Q484.Tensor.ProjectionPlanar
import Q484.Tensor.SampledLoss
import Q484.Tensor.SampledScale
import Q484.Tensor.SampledWordScale
import Q484.Tensor.SampledWordVariable
import Q484.Tensor.SignedPhysical
import Q484.Tensor.SignedSystems
import Q484.Tensor.UniformCoordinates
import Q484.Tensor.UniformGlobal
import Q484.Tensor.UniformGlobalSelected
import Q484.Tensor.UniformLattice
import Q484.Tensor.UniformSampled
import Q484.Tensor.UniformSelected
import Q484.Tensor.UniformWeighted
import Q484.Tensor.UniformWeightedR
import Q484.Tensor.UpperBase
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.Spectral.TargetPullback
run_cmd Q484.Checker.auditModule `Q484.Spectral.UnitTerminalFlux
run_cmd Q484.Checker.auditModule `Q484.Spectral.WiresOfDiagonal
run_cmd Q484.Checker.auditModule `Q484.Stopping.BoxNodeDirect
run_cmd Q484.Checker.auditModule `Q484.Stopping.BoxProjectedNodeTolerance
run_cmd Q484.Checker.auditModule `Q484.Stopping.BoxSelectedNodeBounds
run_cmd Q484.Checker.auditModule `Q484.Stopping.BoxSelectedNodeCoset
run_cmd Q484.Checker.auditModule `Q484.Stopping.CollapsedJetBudget
run_cmd Q484.Checker.auditModule `Q484.Stopping.JetBudget
run_cmd Q484.Checker.auditModule `Q484.Stopping.JetDimensions
run_cmd Q484.Checker.auditModule `Q484.Stopping.LargeJetBudget
run_cmd Q484.Checker.auditModule `Q484.Stopping.NodeCharts
run_cmd Q484.Checker.auditModule `Q484.Stopping.NodeCoordinates
run_cmd Q484.Checker.auditModule `Q484.Stopping.NodeDirect
run_cmd Q484.Checker.auditModule `Q484.Stopping.NodeJetBudget
run_cmd Q484.Checker.auditModule `Q484.Stopping.NodeWindow
run_cmd Q484.Checker.auditModule `Q484.Stopping.PhysicalStation
run_cmd Q484.Checker.auditModule `Q484.Stopping.PhysicalStationProbe
run_cmd Q484.Checker.auditModule `Q484.Stopping.ProjectedNodeTolerance
run_cmd Q484.Checker.auditModule `Q484.Stopping.SelectedNodeBounds
run_cmd Q484.Checker.auditModule `Q484.Stopping.SelectedNodeBudget
run_cmd Q484.Checker.auditModule `Q484.Stopping.SelectedNodeColumns
run_cmd Q484.Checker.auditModule `Q484.Stopping.SelectedNodeCoset
run_cmd Q484.Checker.auditModule `Q484.Stopping.SelectedShift
run_cmd Q484.Checker.auditModule `Q484.Stopping.TargetPassive
run_cmd Q484.Checker.auditModule `Q484.Stopping.TargetPassiveScale
run_cmd Q484.Checker.auditModule `Q484.Stopping.TargetPhaseRank
run_cmd Q484.Checker.auditModule `Q484.Stopping.TargetPhysicalScale
run_cmd Q484.Checker.auditModule `Q484.Stopping.TargetPhysicalSplit
run_cmd Q484.Checker.auditModule `Q484.Stopping.TargetRegisterDimensions
run_cmd Q484.Checker.auditModule `Q484.Stopping.TargetRegisterSize
run_cmd Q484.Checker.auditModule `Q484.Stopping.TargetShift
run_cmd Q484.Checker.auditModule `Q484.Stopping.TargetShift19
run_cmd Q484.Checker.auditModule `Q484.Stopping.TargetShiftRank
run_cmd Q484.Checker.auditModule `Q484.Stopping.TargetTowerCard
run_cmd Q484.Checker.auditModule `Q484.Stopping.TargetTowerCardNat
run_cmd Q484.Checker.auditModule `Q484.TenBridge.D11AnyLog
run_cmd Q484.Checker.auditModule `Q484.TenBridge.D11Effective
run_cmd Q484.Checker.auditModule `Q484.TenBridge.D11Equations
run_cmd Q484.Checker.auditModule `Q484.TenBridge.D11Matrix
run_cmd Q484.Checker.auditModule `Q484.TenBridge.RationalGrid
run_cmd Q484.Checker.auditModule `Q484.Tensor.ActualGridIndex
run_cmd Q484.Checker.auditModule `Q484.Tensor.AssignedDegree
run_cmd Q484.Checker.auditModule `Q484.Tensor.AssignedEndpoints
run_cmd Q484.Checker.auditModule `Q484.Tensor.AssignedFactors
run_cmd Q484.Checker.auditModule `Q484.Tensor.AssignedFactorsWide
run_cmd Q484.Checker.auditModule `Q484.Tensor.AssignedNorm
run_cmd Q484.Checker.auditModule `Q484.Tensor.AssignedOrbit
run_cmd Q484.Checker.auditModule `Q484.Tensor.BoxProjectedNodeBounds
run_cmd Q484.Checker.auditModule `Q484.Tensor.BoxSpectralTolerance
run_cmd Q484.Checker.auditModule `Q484.Tensor.CompressedCost
run_cmd Q484.Checker.auditModule `Q484.Tensor.CompressedFactors
run_cmd Q484.Checker.auditModule `Q484.Tensor.CompressedMain
run_cmd Q484.Checker.auditModule `Q484.Tensor.CompressedSample
run_cmd Q484.Checker.auditModule `Q484.Tensor.CompressedSystems
run_cmd Q484.Checker.auditModule `Q484.Tensor.LabelOrbit
run_cmd Q484.Checker.auditModule `Q484.Tensor.OrbitCompression
run_cmd Q484.Checker.auditModule `Q484.Tensor.OrbitCompressionBounded
run_cmd Q484.Checker.auditModule `Q484.Tensor.OrbitSelection
run_cmd Q484.Checker.auditModule `Q484.Tensor.PackedNode
run_cmd Q484.Checker.auditModule `Q484.Tensor.PackedPaper
run_cmd Q484.Checker.auditModule `Q484.Tensor.PackedSystems
run_cmd Q484.Checker.auditModule `Q484.Tensor.PhysicalBudget
run_cmd Q484.Checker.auditModule `Q484.Tensor.PhysicalDigits
run_cmd Q484.Checker.auditModule `Q484.Tensor.PhysicalGauge
run_cmd Q484.Checker.auditModule `Q484.Tensor.PhysicalGrid
run_cmd Q484.Checker.auditModule `Q484.Tensor.PhysicalNormBudget
run_cmd Q484.Checker.auditModule `Q484.Tensor.PhysicalRound
run_cmd Q484.Checker.auditModule `Q484.Tensor.PhysicalSystems
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeCode
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeDiagonal
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeDiagonalCost
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeEnvelopeGrid
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeEveryNormal
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeFiniteExtension
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeFlatModel
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeGlobalLimit
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeImageSample
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeLimitNormal
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeLimitOrdinary
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeMergedNormal
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeNetworkLaw
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeNodeInputs
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeNormalRead
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeNormalSelector
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeNormalizedSample
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeOneDistance
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeOriginalData
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeOriginalGrid
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeOriginalGridOfMesh
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeOriginalMatrix
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeOriginalPlanar
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeOriginalWeight
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbePlanarData
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbePlanarOfData
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbePlanarSamples
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbePlaneSeed
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbePortData
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeReadSample
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeSelectorRange
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeSingleNormal
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeSmallComparison
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeSmallPlanar
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeTargetData
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeTargetsLimit
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeTestedSample
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeTripleCost
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeTripleWeight
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProductComparison
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProductOfFull
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProjectedNode
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProjectedNodeBounds
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProjectionPlanar
run_cmd Q484.Checker.auditModule `Q484.Tensor.SampledLoss
run_cmd Q484.Checker.auditModule `Q484.Tensor.SampledScale
run_cmd Q484.Checker.auditModule `Q484.Tensor.SampledWordScale
run_cmd Q484.Checker.auditModule `Q484.Tensor.SampledWordVariable
run_cmd Q484.Checker.auditModule `Q484.Tensor.SignedPhysical
run_cmd Q484.Checker.auditModule `Q484.Tensor.SignedSystems
run_cmd Q484.Checker.auditModule `Q484.Tensor.UniformCoordinates
run_cmd Q484.Checker.auditModule `Q484.Tensor.UniformGlobal
run_cmd Q484.Checker.auditModule `Q484.Tensor.UniformGlobalSelected
run_cmd Q484.Checker.auditModule `Q484.Tensor.UniformLattice
run_cmd Q484.Checker.auditModule `Q484.Tensor.UniformSampled
run_cmd Q484.Checker.auditModule `Q484.Tensor.UniformSelected
run_cmd Q484.Checker.auditModule `Q484.Tensor.UniformWeighted
run_cmd Q484.Checker.auditModule `Q484.Tensor.UniformWeightedR
run_cmd Q484.Checker.auditModule `Q484.Tensor.UpperBase
