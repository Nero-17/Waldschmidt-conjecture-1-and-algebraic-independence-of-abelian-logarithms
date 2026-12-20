import Q484.Checker.Tools
import Q484.Smooth.GlobalScaledLarge
import Q484.Smooth.GlobalShiftChart
import Q484.Smooth.GlobalShiftFamily
import Q484.Smooth.GlobalShiftLarge
import Q484.Smooth.GlobalShiftMain
import Q484.Smooth.GlobalShiftMainBound
import Q484.Smooth.GlobalShiftMainIdeal
import Q484.Smooth.GlobalShiftMainSplit
import Q484.Smooth.GlobalShiftPhysical
import Q484.Smooth.GlobalShiftSample
import Q484.Smooth.GlobalShiftUniformIdeal
import Q484.Spectral.ChamberLegFlux
import Q484.Spectral.DistinctWire
import Q484.Spectral.EnvelopeUpper
import Q484.Spectral.FinitePlanar
import Q484.Spectral.FixedTerminalFlux
import Q484.Spectral.FlatCost
import Q484.Spectral.FlatPlane
import Q484.Spectral.FlatPlaneLaws
import Q484.Spectral.FullComparison
import Q484.Spectral.FullDiagonal
import Q484.Spectral.ImageTarget
import Q484.Spectral.ImageTargetTile
import Q484.Spectral.InjectivePlacementN6
import Q484.Spectral.N6CanonicalExtension
import Q484.Spectral.N6CanonicalFlux
import Q484.Spectral.N6FluxBoundary
import Q484.Spectral.N6FluxIntegral
import Q484.Spectral.N6FluxLegs
import Q484.Spectral.N6OfOrdinary
import Q484.Spectral.N6PortPrice
import Q484.Spectral.N6PortWords
import Q484.Spectral.N6PriceBoundary
import Q484.Spectral.N6SharedBoundary
import Q484.Spectral.N7ATGBoundary
import Q484.Spectral.NetworkLawImages
import Q484.Spectral.NodePlaneFromSystems
import Q484.Spectral.OrdinaryEnvelope
import Q484.Spectral.PlanarAssigned
import Q484.Spectral.PlanarImageInput
import Q484.Spectral.PlanarInput
import Q484.Spectral.PlanarInputFlats
import Q484.Spectral.PlanarInputGrid
import Q484.Spectral.PlanarInputTargets
import Q484.Spectral.PlanarTheorem
import Q484.Spectral.PositivePlacementApplyN6
import Q484.Spectral.PositivePlacementData
import Q484.Spectral.PositiveRepeatedN6
import Q484.Spectral.ProbeActualFour
import Q484.Spectral.ProbeActualTest
import Q484.Spectral.ProbeGatherBound
import Q484.Spectral.ProbeMeshScale
import Q484.Spectral.ProbeSelectorBound
import Q484.Spectral.ProductGrid
import Q484.Spectral.SJActualInjective23
import Q484.Spectral.SJAtgN7
import Q484.Spectral.SJBoundaryN7
import Q484.Spectral.SJCompareN7
import Q484.Spectral.SJFinalN7
import Q484.Spectral.SJFluxN7
import Q484.Spectral.SJFullSiteN7
import Q484.Spectral.SJMetricN7
import Q484.Spectral.SJPlaneN7
import Q484.Spectral.SJPlanePrice23
import Q484.Spectral.SJPlaneUnit23
import Q484.Spectral.SJTestN7
import Q484.Spectral.SJTriangleN7
import Q484.Spectral.SJTrianglePrice23
import Q484.Spectral.SJZeroN7
import Q484.Spectral.StationBudget
import Q484.Spectral.StationMoving
import Q484.Spectral.StationNode
import Q484.Spectral.StationPhysical
import Q484.Spectral.SubsetDiagonal
import Q484.Spectral.TargetAxioms
import Q484.Spectral.TargetGeometry
import Q484.Spectral.TargetKirszbraun
import Q484.Spectral.TargetLimit
import Q484.Spectral.TargetNetwork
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
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.Smooth.GlobalScaledLarge
run_cmd Q484.Checker.auditModule `Q484.Smooth.GlobalShiftChart
run_cmd Q484.Checker.auditModule `Q484.Smooth.GlobalShiftFamily
run_cmd Q484.Checker.auditModule `Q484.Smooth.GlobalShiftLarge
run_cmd Q484.Checker.auditModule `Q484.Smooth.GlobalShiftMain
run_cmd Q484.Checker.auditModule `Q484.Smooth.GlobalShiftMainBound
run_cmd Q484.Checker.auditModule `Q484.Smooth.GlobalShiftMainIdeal
run_cmd Q484.Checker.auditModule `Q484.Smooth.GlobalShiftMainSplit
run_cmd Q484.Checker.auditModule `Q484.Smooth.GlobalShiftPhysical
run_cmd Q484.Checker.auditModule `Q484.Smooth.GlobalShiftSample
run_cmd Q484.Checker.auditModule `Q484.Smooth.GlobalShiftUniformIdeal
run_cmd Q484.Checker.auditModule `Q484.Spectral.ChamberLegFlux
run_cmd Q484.Checker.auditModule `Q484.Spectral.DistinctWire
run_cmd Q484.Checker.auditModule `Q484.Spectral.EnvelopeUpper
run_cmd Q484.Checker.auditModule `Q484.Spectral.FinitePlanar
run_cmd Q484.Checker.auditModule `Q484.Spectral.FixedTerminalFlux
run_cmd Q484.Checker.auditModule `Q484.Spectral.FlatCost
run_cmd Q484.Checker.auditModule `Q484.Spectral.FlatPlane
run_cmd Q484.Checker.auditModule `Q484.Spectral.FlatPlaneLaws
run_cmd Q484.Checker.auditModule `Q484.Spectral.FullComparison
run_cmd Q484.Checker.auditModule `Q484.Spectral.FullDiagonal
run_cmd Q484.Checker.auditModule `Q484.Spectral.ImageTarget
run_cmd Q484.Checker.auditModule `Q484.Spectral.ImageTargetTile
run_cmd Q484.Checker.auditModule `Q484.Spectral.InjectivePlacementN6
run_cmd Q484.Checker.auditModule `Q484.Spectral.N6CanonicalExtension
run_cmd Q484.Checker.auditModule `Q484.Spectral.N6CanonicalFlux
run_cmd Q484.Checker.auditModule `Q484.Spectral.N6FluxBoundary
run_cmd Q484.Checker.auditModule `Q484.Spectral.N6FluxIntegral
run_cmd Q484.Checker.auditModule `Q484.Spectral.N6FluxLegs
run_cmd Q484.Checker.auditModule `Q484.Spectral.N6OfOrdinary
run_cmd Q484.Checker.auditModule `Q484.Spectral.N6PortPrice
run_cmd Q484.Checker.auditModule `Q484.Spectral.N6PortWords
run_cmd Q484.Checker.auditModule `Q484.Spectral.N6PriceBoundary
run_cmd Q484.Checker.auditModule `Q484.Spectral.N6SharedBoundary
run_cmd Q484.Checker.auditModule `Q484.Spectral.N7ATGBoundary
run_cmd Q484.Checker.auditModule `Q484.Spectral.NetworkLawImages
run_cmd Q484.Checker.auditModule `Q484.Spectral.NodePlaneFromSystems
run_cmd Q484.Checker.auditModule `Q484.Spectral.OrdinaryEnvelope
run_cmd Q484.Checker.auditModule `Q484.Spectral.PlanarAssigned
run_cmd Q484.Checker.auditModule `Q484.Spectral.PlanarImageInput
run_cmd Q484.Checker.auditModule `Q484.Spectral.PlanarInput
run_cmd Q484.Checker.auditModule `Q484.Spectral.PlanarInputFlats
run_cmd Q484.Checker.auditModule `Q484.Spectral.PlanarInputGrid
run_cmd Q484.Checker.auditModule `Q484.Spectral.PlanarInputTargets
run_cmd Q484.Checker.auditModule `Q484.Spectral.PlanarTheorem
run_cmd Q484.Checker.auditModule `Q484.Spectral.PositivePlacementApplyN6
run_cmd Q484.Checker.auditModule `Q484.Spectral.PositivePlacementData
run_cmd Q484.Checker.auditModule `Q484.Spectral.PositiveRepeatedN6
run_cmd Q484.Checker.auditModule `Q484.Spectral.ProbeActualFour
run_cmd Q484.Checker.auditModule `Q484.Spectral.ProbeActualTest
run_cmd Q484.Checker.auditModule `Q484.Spectral.ProbeGatherBound
run_cmd Q484.Checker.auditModule `Q484.Spectral.ProbeMeshScale
run_cmd Q484.Checker.auditModule `Q484.Spectral.ProbeSelectorBound
run_cmd Q484.Checker.auditModule `Q484.Spectral.ProductGrid
run_cmd Q484.Checker.auditModule `Q484.Spectral.SJActualInjective23
run_cmd Q484.Checker.auditModule `Q484.Spectral.SJAtgN7
run_cmd Q484.Checker.auditModule `Q484.Spectral.SJBoundaryN7
run_cmd Q484.Checker.auditModule `Q484.Spectral.SJCompareN7
run_cmd Q484.Checker.auditModule `Q484.Spectral.SJFinalN7
run_cmd Q484.Checker.auditModule `Q484.Spectral.SJFluxN7
run_cmd Q484.Checker.auditModule `Q484.Spectral.SJFullSiteN7
run_cmd Q484.Checker.auditModule `Q484.Spectral.SJMetricN7
run_cmd Q484.Checker.auditModule `Q484.Spectral.SJPlaneN7
run_cmd Q484.Checker.auditModule `Q484.Spectral.SJPlanePrice23
run_cmd Q484.Checker.auditModule `Q484.Spectral.SJPlaneUnit23
run_cmd Q484.Checker.auditModule `Q484.Spectral.SJTestN7
run_cmd Q484.Checker.auditModule `Q484.Spectral.SJTriangleN7
run_cmd Q484.Checker.auditModule `Q484.Spectral.SJTrianglePrice23
run_cmd Q484.Checker.auditModule `Q484.Spectral.SJZeroN7
run_cmd Q484.Checker.auditModule `Q484.Spectral.StationBudget
run_cmd Q484.Checker.auditModule `Q484.Spectral.StationMoving
run_cmd Q484.Checker.auditModule `Q484.Spectral.StationNode
run_cmd Q484.Checker.auditModule `Q484.Spectral.StationPhysical
run_cmd Q484.Checker.auditModule `Q484.Spectral.SubsetDiagonal
run_cmd Q484.Checker.auditModule `Q484.Spectral.TargetAxioms
run_cmd Q484.Checker.auditModule `Q484.Spectral.TargetGeometry
run_cmd Q484.Checker.auditModule `Q484.Spectral.TargetKirszbraun
run_cmd Q484.Checker.auditModule `Q484.Spectral.TargetLimit
run_cmd Q484.Checker.auditModule `Q484.Spectral.TargetNetwork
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
