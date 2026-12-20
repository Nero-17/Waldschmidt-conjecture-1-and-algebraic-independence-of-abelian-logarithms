import Q484.Checker.Tools
import Q484.QuantFull.MovingPoly
import Q484.QuantFull.MovingPolyByTest
import Q484.QuantFull.MovingReceive
import Q484.QuantFull.MovingReceiveProof
import Q484.QuantFull.MovingReceiver
import Q484.QuantFull.NoMeasureWitness
import Q484.QuantFull.NoMeasureWitnessAll
import Q484.QuantFull.OrbitClose
import Q484.QuantFull.OrbitModels
import Q484.QuantFull.OrbitMoving
import Q484.QuantFull.OrbitShiftConditionedMoving
import Q484.QuantFull.OrbitShiftCount
import Q484.QuantFull.OrbitShiftExpandedMoving
import Q484.QuantFull.OrbitShiftRawMoving
import Q484.QuantFull.OrbitShiftShiftAt
import Q484.QuantFull.OrbitSourceCount
import Q484.QuantFull.OrbitSourceDivision
import Q484.QuantFull.OrbitSourceShift
import Q484.QuantFull.PairedProduct
import Q484.QuantFull.PaperConstants
import Q484.QuantFull.PermuteDist
import Q484.QuantFull.PermuteSample
import Q484.QuantFull.PhysicalAt
import Q484.QuantFull.PhysicalAtProof
import Q484.QuantFull.PhysicalOrbit
import Q484.QuantFull.PhysicalShift
import Q484.QuantFull.PhysicalSource
import Q484.QuantFull.PolyArchGrowth
import Q484.QuantFull.PolyArithmetic
import Q484.QuantFull.PolyArithmeticAt
import Q484.QuantFull.PolyBitsGrowth
import Q484.QuantFull.PolyDiscGrowth
import Q484.QuantFull.PolyFinalGrowth
import Q484.QuantFull.PolyRowBounds
import Q484.QuantFull.PolyRowCosts
import Q484.QuantFull.PolyScalarGrowth
import Q484.QuantFull.PolyTowerGrowth
import Q484.QuantFull.PositiveBoundedDegree
import Q484.QuantFull.PresentedAlphaInputs
import Q484.QuantFull.PresentedAlphaSupply
import Q484.QuantFull.PresentedAlphaSupplyAll
import Q484.QuantFull.ProductAt
import Q484.QuantFull.ProductComparison
import Q484.QuantFull.PureColumn
import Q484.QuantFull.PureColumnJoint
import Q484.QuantFull.PureColumnPhase
import Q484.QuantFull.PureColumnRow
import Q484.QuantFull.PureColumnSource
import Q484.QuantFull.PureReceive
import Q484.QuantFull.PureRowBudget
import Q484.QuantFull.PureSourceNorm
import Q484.QuantFull.PureSourcePhase
import Q484.QuantFull.PureTowerPlaces
import Q484.QuantFull.PureTowerRawOrbit
import Q484.QuantFull.PureTowerRegularPlaces
import Q484.QuantFull.PureTowerRow
import Q484.QuantFull.PureTowerSourceJet
import Q484.QuantFull.RawOrbit
import Q484.QuantFull.RawOrbitOfSource
import Q484.QuantFull.ReceiveLayerOfArithmetic
import Q484.QuantFull.ReceiveNodeWindow
import Q484.QuantFull.ReceivePolyAt
import Q484.QuantFull.ReceiveWeights
import Q484.QuantFull.ReceiverNodeCorrection
import Q484.QuantFull.ReceiverNodePlaces
import Q484.QuantFull.ReceivingLeft
import Q484.QuantFull.ReceivingPolyCosts
import Q484.QuantFull.ReceivingPolyTower
import Q484.QuantFull.ReceivingRetainedBudget
import Q484.QuantFull.RegularGridClose
import Q484.QuantFull.RootJetJoint
import Q484.QuantFull.RowConvolution
import Q484.QuantFull.ScaledPolyRow
import Q484.QuantFull.ScaledTowerCosts
import Q484.QuantFull.SectionFive
import Q484.QuantFull.SelectedAny
import Q484.QuantFull.SelectedOrbit
import Q484.QuantFull.SelectedPoly
import Q484.QuantFull.SelectedReceive
import Q484.QuantFull.SelectedTower
import Q484.QuantFull.SideBudget
import Q484.QuantFull.SimpleAlphaRows
import Q484.QuantFull.SimpleQualitativeRows
import Q484.QuantFull.SourceApproxJet
import Q484.QuantFull.SourceApproxRow
import Q484.QuantFull.SourceDivision
import Q484.QuantFull.SourceModel
import Q484.QuantFull.SourceProjection
import Q484.QuantFull.SourceRetainedBudget
import Q484.QuantFull.SourceTorus
import Q484.QuantFull.StoppedCount
import Q484.QuantFull.StoppedGraphBudget
import Q484.QuantFull.StoppedOrbit
import Q484.QuantFull.StoppedShift
import Q484.QuantFull.TestedGrid
import Q484.QuantFull.ThetaChartNodeGrid
import Q484.QuantFull.ThetaChartNodePlaces
import Q484.QuantFull.ThetaChartNodeScale
import Q484.QuantFull.ThetaConditionedGrid
import Q484.QuantFull.ThetaExpandedGrid
import Q484.QuantFull.ThetaFour
import Q484.QuantFull.ThetaLetterGrid
import Q484.QuantFull.ThetaLiftScale
import Q484.QuantFull.ThetaLocalized
import Q484.QuantFull.ThetaMarkedNodePlaces
import Q484.QuantFull.ThetaNodeBudget
import Q484.QuantFull.ThetaOrbit
import Q484.QuantFull.ThetaPhysical
import Q484.QuantFull.ThetaPhysicalRelabel
import Q484.QuantFull.ThetaPhysicalStation
import Q484.QuantFull.ThetaRawDef
import Q484.QuantFull.ThetaRawGrid
import Q484.QuantFull.ThetaReceiveBounds
import Q484.QuantFull.ThetaSignedNode
import Q484.QuantFull.ThetaSignedNodeScale
import Q484.QuantFull.ThetaSignedRows
import Q484.QuantFull.ThreeDeleted
import Q484.QuantFull.TorusAt
import Q484.QuantFull.TorusSource
import Q484.QuantFull.TowerArithmetic
import Q484.QuantFull.TowerCommonSource
import Q484.QuantFull.TowerFinalGrowth
import Q484.QuantFull.TowerFrequencySize
import Q484.QuantFull.TowerHeightGrowth
import Q484.QuantFull.TowerRawOrbit
import Q484.QuantFull.TowerScaleBound
import Q484.QuantFull.TowerSectionFive
import Q484.QuantFull.TowerSide
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.QuantFull.MovingPoly
run_cmd Q484.Checker.auditModule `Q484.QuantFull.MovingPolyByTest
run_cmd Q484.Checker.auditModule `Q484.QuantFull.MovingReceive
run_cmd Q484.Checker.auditModule `Q484.QuantFull.MovingReceiveProof
run_cmd Q484.Checker.auditModule `Q484.QuantFull.MovingReceiver
run_cmd Q484.Checker.auditModule `Q484.QuantFull.NoMeasureWitness
run_cmd Q484.Checker.auditModule `Q484.QuantFull.NoMeasureWitnessAll
run_cmd Q484.Checker.auditModule `Q484.QuantFull.OrbitClose
run_cmd Q484.Checker.auditModule `Q484.QuantFull.OrbitModels
run_cmd Q484.Checker.auditModule `Q484.QuantFull.OrbitMoving
run_cmd Q484.Checker.auditModule `Q484.QuantFull.OrbitShiftConditionedMoving
run_cmd Q484.Checker.auditModule `Q484.QuantFull.OrbitShiftCount
run_cmd Q484.Checker.auditModule `Q484.QuantFull.OrbitShiftExpandedMoving
run_cmd Q484.Checker.auditModule `Q484.QuantFull.OrbitShiftRawMoving
run_cmd Q484.Checker.auditModule `Q484.QuantFull.OrbitShiftShiftAt
run_cmd Q484.Checker.auditModule `Q484.QuantFull.OrbitSourceCount
run_cmd Q484.Checker.auditModule `Q484.QuantFull.OrbitSourceDivision
run_cmd Q484.Checker.auditModule `Q484.QuantFull.OrbitSourceShift
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PairedProduct
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PaperConstants
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PermuteDist
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PermuteSample
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PhysicalAt
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PhysicalAtProof
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PhysicalOrbit
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PhysicalShift
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PhysicalSource
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PolyArchGrowth
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PolyArithmetic
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PolyArithmeticAt
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PolyBitsGrowth
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PolyDiscGrowth
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PolyFinalGrowth
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PolyRowBounds
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PolyRowCosts
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PolyScalarGrowth
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PolyTowerGrowth
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PositiveBoundedDegree
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PresentedAlphaInputs
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PresentedAlphaSupply
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PresentedAlphaSupplyAll
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ProductAt
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ProductComparison
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PureColumn
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PureColumnJoint
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PureColumnPhase
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PureColumnRow
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PureColumnSource
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PureReceive
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PureRowBudget
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PureSourceNorm
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PureSourcePhase
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PureTowerPlaces
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PureTowerRawOrbit
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PureTowerRegularPlaces
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PureTowerRow
run_cmd Q484.Checker.auditModule `Q484.QuantFull.PureTowerSourceJet
run_cmd Q484.Checker.auditModule `Q484.QuantFull.RawOrbit
run_cmd Q484.Checker.auditModule `Q484.QuantFull.RawOrbitOfSource
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ReceiveLayerOfArithmetic
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ReceiveNodeWindow
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ReceivePolyAt
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ReceiveWeights
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ReceiverNodeCorrection
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ReceiverNodePlaces
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ReceivingLeft
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ReceivingPolyCosts
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ReceivingPolyTower
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ReceivingRetainedBudget
run_cmd Q484.Checker.auditModule `Q484.QuantFull.RegularGridClose
run_cmd Q484.Checker.auditModule `Q484.QuantFull.RootJetJoint
run_cmd Q484.Checker.auditModule `Q484.QuantFull.RowConvolution
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ScaledPolyRow
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ScaledTowerCosts
run_cmd Q484.Checker.auditModule `Q484.QuantFull.SectionFive
run_cmd Q484.Checker.auditModule `Q484.QuantFull.SelectedAny
run_cmd Q484.Checker.auditModule `Q484.QuantFull.SelectedOrbit
run_cmd Q484.Checker.auditModule `Q484.QuantFull.SelectedPoly
run_cmd Q484.Checker.auditModule `Q484.QuantFull.SelectedReceive
run_cmd Q484.Checker.auditModule `Q484.QuantFull.SelectedTower
run_cmd Q484.Checker.auditModule `Q484.QuantFull.SideBudget
run_cmd Q484.Checker.auditModule `Q484.QuantFull.SimpleAlphaRows
run_cmd Q484.Checker.auditModule `Q484.QuantFull.SimpleQualitativeRows
run_cmd Q484.Checker.auditModule `Q484.QuantFull.SourceApproxJet
run_cmd Q484.Checker.auditModule `Q484.QuantFull.SourceApproxRow
run_cmd Q484.Checker.auditModule `Q484.QuantFull.SourceDivision
run_cmd Q484.Checker.auditModule `Q484.QuantFull.SourceModel
run_cmd Q484.Checker.auditModule `Q484.QuantFull.SourceProjection
run_cmd Q484.Checker.auditModule `Q484.QuantFull.SourceRetainedBudget
run_cmd Q484.Checker.auditModule `Q484.QuantFull.SourceTorus
run_cmd Q484.Checker.auditModule `Q484.QuantFull.StoppedCount
run_cmd Q484.Checker.auditModule `Q484.QuantFull.StoppedGraphBudget
run_cmd Q484.Checker.auditModule `Q484.QuantFull.StoppedOrbit
run_cmd Q484.Checker.auditModule `Q484.QuantFull.StoppedShift
run_cmd Q484.Checker.auditModule `Q484.QuantFull.TestedGrid
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaChartNodeGrid
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaChartNodePlaces
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaChartNodeScale
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaConditionedGrid
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaExpandedGrid
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaFour
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaLetterGrid
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaLiftScale
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaLocalized
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaMarkedNodePlaces
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaNodeBudget
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaOrbit
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaPhysical
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaPhysicalRelabel
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaPhysicalStation
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaRawDef
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaRawGrid
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaReceiveBounds
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaSignedNode
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaSignedNodeScale
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThetaSignedRows
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ThreeDeleted
run_cmd Q484.Checker.auditModule `Q484.QuantFull.TorusAt
run_cmd Q484.Checker.auditModule `Q484.QuantFull.TorusSource
run_cmd Q484.Checker.auditModule `Q484.QuantFull.TowerArithmetic
run_cmd Q484.Checker.auditModule `Q484.QuantFull.TowerCommonSource
run_cmd Q484.Checker.auditModule `Q484.QuantFull.TowerFinalGrowth
run_cmd Q484.Checker.auditModule `Q484.QuantFull.TowerFrequencySize
run_cmd Q484.Checker.auditModule `Q484.QuantFull.TowerHeightGrowth
run_cmd Q484.Checker.auditModule `Q484.QuantFull.TowerRawOrbit
run_cmd Q484.Checker.auditModule `Q484.QuantFull.TowerScaleBound
run_cmd Q484.Checker.auditModule `Q484.QuantFull.TowerSectionFive
run_cmd Q484.Checker.auditModule `Q484.QuantFull.TowerSide
