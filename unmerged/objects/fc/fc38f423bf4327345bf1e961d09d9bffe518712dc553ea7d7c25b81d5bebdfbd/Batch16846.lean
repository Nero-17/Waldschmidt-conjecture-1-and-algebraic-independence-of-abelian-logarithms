import Q484.Checker.Tools
import Q484.PositiveSection.ZeroChartData
import Q484.PositiveSection.ZeroCount
import Q484.PositiveSection.ZeroCountSelection
import Q484.PositiveSection.ZeroDiscArch
import Q484.PositiveSection.ZeroDiscFactors
import Q484.PositiveSection.ZeroDiscFactorsAccept
import Q484.PositiveSection.ZeroDiscLetter
import Q484.PositiveSection.ZeroDiscPresentation
import Q484.PositiveSection.ZeroGridEval
import Q484.PositiveSection.ZeroGridPoint
import Q484.PositiveSection.ZeroGridRow
import Q484.PositiveSection.ZeroGridSample
import Q484.PositiveSection.ZeroGridSelected
import Q484.PositiveSection.ZeroGridSelectedAccept
import Q484.PositiveSection.ZeroGridSelectedMax
import Q484.PositiveSection.ZeroOtherGridJet
import Q484.PositiveSection.ZeroOtherSample
import Q484.PositiveSection.ZeroOtherShiftData
import Q484.PositiveSection.ZeroOtherWBounds
import Q484.PositiveSection.ZeroQBounds
import Q484.PositiveSection.ZeroQEnvelope
import Q484.PositiveSection.ZeroQUniform
import Q484.PositiveSection.ZeroReceiveRates
import Q484.PositiveSection.ZeroReceiveRows
import Q484.PositiveSection.ZeroSelectedFactors
import Q484.PositiveSection.ZeroSelectedFactorsAccept
import Q484.PositiveSection.ZeroSelectedFactorsMax
import Q484.PositiveSection.ZeroSelectedFactorsRates
import Q484.PositiveSection.ZeroSpecializeFin
import Q484.PositiveSection.ZeroSpecializePresentation
import Q484.PositiveSection.ZeroTupleCoord
import Q484.PositiveSection.ZeroTupleEnvelope
import Q484.PositiveSection.ZeroWordPresentation
import Q484.PositiveSection.ZeroWordPresentationMax
import Q484.Quant.ActualTraceScale
import Q484.Quant.ChangedNode
import Q484.Quant.FixedNode
import Q484.Quant.GaloisGrid
import Q484.Quant.GaloisStable
import Q484.Quant.LabelledGrid
import Q484.Quant.MixedFixedNode
import Q484.Quant.MixedGridResult
import Q484.Quant.MixedLabelledGeneric
import Q484.Quant.MixedLabelledGrid
import Q484.Quant.NodeGrid
import Q484.Quant.NodeWindow
import Q484.Quant.Orbit
import Q484.Quant.PhysicalWordErrors
import Q484.Quant.PlaneTolerance
import Q484.Quant.SampledGrid
import Q484.Quant.SelectedGrid
import Q484.Quant.SelectedTraceScale
import Q484.Quant.StationActualScale
import Q484.Quant.StationActualSelect
import Q484.Quant.StationAfterSelection
import Q484.Quant.StationArchSelectedGrid
import Q484.Quant.StationAtScale
import Q484.Quant.StationCommon
import Q484.Quant.StationIdealSelect
import Q484.Quant.StationJointGrid
import Q484.Quant.StationLayer
import Q484.Quant.StationMultiplier
import Q484.Quant.StationOriginalIdealSelect
import Q484.Quant.StationOriginalSelect
import Q484.Quant.StationPrimePower
import Q484.Quant.StationReceive
import Q484.Quant.StationReceiveWave
import Q484.Quant.StationSelect
import Q484.Quant.StationSelectCleared
import Q484.Quant.StationSelectedGrid
import Q484.Quant.StationSelectedWave
import Q484.Quant.StationSliceApply
import Q484.Quant.StationSliceConditions
import Q484.Quant.WordMainBound
import Q484.QuantFull.ActualNodeAt
import Q484.QuantFull.AlignedLetters
import Q484.QuantFull.AlignedSectionFive
import Q484.QuantFull.AlignedTrim
import Q484.QuantFull.AllAnalyticRows
import Q484.QuantFull.AllGridRows
import Q484.QuantFull.AllGridRowsOfGood
import Q484.QuantFull.AllPlacesBoundedDegree
import Q484.QuantFull.AllRetainedRows
import Q484.QuantFull.AlphaInclusion
import Q484.QuantFull.AlphaLayer
import Q484.QuantFull.AlphaPolyArithmetic
import Q484.QuantFull.AlphaProduct
import Q484.QuantFull.AlphaReady
import Q484.QuantFull.AlphaReadyAll
import Q484.QuantFull.AlphaReceive
import Q484.QuantFull.AlphaRows
import Q484.QuantFull.AlphaStation
import Q484.QuantFull.AlphaStationOfLayer
import Q484.QuantFull.AlphaSupply
import Q484.QuantFull.AlphaSupplyAll
import Q484.QuantFull.AlphaTrueRow
import Q484.QuantFull.AnalyticData
import Q484.QuantFull.AnalyticPlaces
import Q484.QuantFull.AnalyticProduct
import Q484.QuantFull.AnalyticRow
import Q484.QuantFull.AnyOrbit
import Q484.QuantFull.AnyReceive
import Q484.QuantFull.AnyReceiveProof
import Q484.QuantFull.AnyShift
import Q484.QuantFull.BoundedDegree
import Q484.QuantFull.BudgetFromGraph
import Q484.QuantFull.CombinedPlaces
import Q484.QuantFull.CommonLetters
import Q484.QuantFull.CommonSource
import Q484.QuantFull.CommonTorus
import Q484.QuantFull.CommonTowerRows
import Q484.QuantFull.Comparison
import Q484.QuantFull.CopyCosts
import Q484.QuantFull.CorrectedArch
import Q484.QuantFull.CorrectedJoint
import Q484.QuantFull.CorrectedProduct
import Q484.QuantFull.CorrectedSamples
import Q484.QuantFull.DenCost
import Q484.QuantFull.DistanceBoth
import Q484.QuantFull.DivisionNodeAny
import Q484.QuantFull.DivisionNodeAt
import Q484.QuantFull.EventualLayerArithmetic
import Q484.QuantFull.EventualLayerArithmeticAlpha
import Q484.QuantFull.EventualLayerArithmeticTheta
import Q484.QuantFull.EventualPhysicalCosts
import Q484.QuantFull.EventualPolyRow
import Q484.QuantFull.EventualPureRows
import Q484.QuantFull.EventualSourceControls
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroChartData
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroCount
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroCountSelection
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroDiscArch
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroDiscFactors
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroDiscFactorsAccept
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroDiscLetter
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroDiscPresentation
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroGridEval
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroGridPoint
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroGridRow
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroGridSample
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroGridSelected
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroGridSelectedAccept
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroGridSelectedMax
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroOtherGridJet
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroOtherSample
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroOtherShiftData
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroOtherWBounds
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroQBounds
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroQEnvelope
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroQUniform
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroReceiveRates
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroReceiveRows
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroSelectedFactors
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroSelectedFactorsAccept
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroSelectedFactorsMax
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroSelectedFactorsRates
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroSpecializeFin
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroSpecializePresentation
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroTupleCoord
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroTupleEnvelope
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroWordPresentation
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroWordPresentationMax
run_cmd Q484.Checker.auditModule `Q484.Quant.ActualTraceScale
run_cmd Q484.Checker.auditModule `Q484.Quant.ChangedNode
run_cmd Q484.Checker.auditModule `Q484.Quant.FixedNode
run_cmd Q484.Checker.auditModule `Q484.Quant.GaloisGrid
run_cmd Q484.Checker.auditModule `Q484.Quant.GaloisStable
run_cmd Q484.Checker.auditModule `Q484.Quant.LabelledGrid
run_cmd Q484.Checker.auditModule `Q484.Quant.MixedFixedNode
run_cmd Q484.Checker.auditModule `Q484.Quant.MixedGridResult
run_cmd Q484.Checker.auditModule `Q484.Quant.MixedLabelledGeneric
run_cmd Q484.Checker.auditModule `Q484.Quant.MixedLabelledGrid
run_cmd Q484.Checker.auditModule `Q484.Quant.NodeGrid
run_cmd Q484.Checker.auditModule `Q484.Quant.NodeWindow
run_cmd Q484.Checker.auditModule `Q484.Quant.Orbit
run_cmd Q484.Checker.auditModule `Q484.Quant.PhysicalWordErrors
run_cmd Q484.Checker.auditModule `Q484.Quant.PlaneTolerance
run_cmd Q484.Checker.auditModule `Q484.Quant.SampledGrid
run_cmd Q484.Checker.auditModule `Q484.Quant.SelectedGrid
run_cmd Q484.Checker.auditModule `Q484.Quant.SelectedTraceScale
run_cmd Q484.Checker.auditModule `Q484.Quant.StationActualScale
run_cmd Q484.Checker.auditModule `Q484.Quant.StationActualSelect
run_cmd Q484.Checker.auditModule `Q484.Quant.StationAfterSelection
run_cmd Q484.Checker.auditModule `Q484.Quant.StationArchSelectedGrid
run_cmd Q484.Checker.auditModule `Q484.Quant.StationAtScale
run_cmd Q484.Checker.auditModule `Q484.Quant.StationCommon
run_cmd Q484.Checker.auditModule `Q484.Quant.StationIdealSelect
run_cmd Q484.Checker.auditModule `Q484.Quant.StationJointGrid
run_cmd Q484.Checker.auditModule `Q484.Quant.StationLayer
run_cmd Q484.Checker.auditModule `Q484.Quant.StationMultiplier
run_cmd Q484.Checker.auditModule `Q484.Quant.StationOriginalIdealSelect
run_cmd Q484.Checker.auditModule `Q484.Quant.StationOriginalSelect
run_cmd Q484.Checker.auditModule `Q484.Quant.StationPrimePower
run_cmd Q484.Checker.auditModule `Q484.Quant.StationReceive
run_cmd Q484.Checker.auditModule `Q484.Quant.StationReceiveWave
run_cmd Q484.Checker.auditModule `Q484.Quant.StationSelect
run_cmd Q484.Checker.auditModule `Q484.Quant.StationSelectCleared
run_cmd Q484.Checker.auditModule `Q484.Quant.StationSelectedGrid
run_cmd Q484.Checker.auditModule `Q484.Quant.StationSelectedWave
run_cmd Q484.Checker.auditModule `Q484.Quant.StationSliceApply
run_cmd Q484.Checker.auditModule `Q484.Quant.StationSliceConditions
run_cmd Q484.Checker.auditModule `Q484.Quant.WordMainBound
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ActualNodeAt
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AlignedLetters
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AlignedSectionFive
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AlignedTrim
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AllAnalyticRows
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AllGridRows
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AllGridRowsOfGood
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AllPlacesBoundedDegree
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AllRetainedRows
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AlphaInclusion
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AlphaLayer
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AlphaPolyArithmetic
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AlphaProduct
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AlphaReady
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AlphaReadyAll
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AlphaReceive
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AlphaRows
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AlphaStation
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AlphaStationOfLayer
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AlphaSupply
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AlphaSupplyAll
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AlphaTrueRow
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AnalyticData
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AnalyticPlaces
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AnalyticProduct
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AnalyticRow
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AnyOrbit
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AnyReceive
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AnyReceiveProof
run_cmd Q484.Checker.auditModule `Q484.QuantFull.AnyShift
run_cmd Q484.Checker.auditModule `Q484.QuantFull.BoundedDegree
run_cmd Q484.Checker.auditModule `Q484.QuantFull.BudgetFromGraph
run_cmd Q484.Checker.auditModule `Q484.QuantFull.CombinedPlaces
run_cmd Q484.Checker.auditModule `Q484.QuantFull.CommonLetters
run_cmd Q484.Checker.auditModule `Q484.QuantFull.CommonSource
run_cmd Q484.Checker.auditModule `Q484.QuantFull.CommonTorus
run_cmd Q484.Checker.auditModule `Q484.QuantFull.CommonTowerRows
run_cmd Q484.Checker.auditModule `Q484.QuantFull.Comparison
run_cmd Q484.Checker.auditModule `Q484.QuantFull.CopyCosts
run_cmd Q484.Checker.auditModule `Q484.QuantFull.CorrectedArch
run_cmd Q484.Checker.auditModule `Q484.QuantFull.CorrectedJoint
run_cmd Q484.Checker.auditModule `Q484.QuantFull.CorrectedProduct
run_cmd Q484.Checker.auditModule `Q484.QuantFull.CorrectedSamples
run_cmd Q484.Checker.auditModule `Q484.QuantFull.DenCost
run_cmd Q484.Checker.auditModule `Q484.QuantFull.DistanceBoth
run_cmd Q484.Checker.auditModule `Q484.QuantFull.DivisionNodeAny
run_cmd Q484.Checker.auditModule `Q484.QuantFull.DivisionNodeAt
run_cmd Q484.Checker.auditModule `Q484.QuantFull.EventualLayerArithmetic
run_cmd Q484.Checker.auditModule `Q484.QuantFull.EventualLayerArithmeticAlpha
run_cmd Q484.Checker.auditModule `Q484.QuantFull.EventualLayerArithmeticTheta
run_cmd Q484.Checker.auditModule `Q484.QuantFull.EventualPhysicalCosts
run_cmd Q484.Checker.auditModule `Q484.QuantFull.EventualPolyRow
run_cmd Q484.Checker.auditModule `Q484.QuantFull.EventualPureRows
run_cmd Q484.Checker.auditModule `Q484.QuantFull.EventualSourceControls
