import Q484.Checker.Tools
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
import Q484.QuantFull.EventualSourceOrbit
import Q484.QuantFull.EventualTowerOrbit
import Q484.QuantFull.EventualTowerScaleBound
import Q484.QuantFull.EventualTrueRow
import Q484.QuantFull.ExtraSeries
import Q484.QuantFull.GapAny
import Q484.QuantFull.GapPoly
import Q484.QuantFull.GeometricLetters
import Q484.QuantFull.GeometricPhysicalCosts
import Q484.QuantFull.GeometricSectionFive
import Q484.QuantFull.GraphInteger
import Q484.QuantFull.GraphReceive
import Q484.QuantFull.GraphReceiveProof
import Q484.QuantFull.GraphSamples
import Q484.QuantFull.GridBudget
import Q484.QuantFull.GridCoefficientPair
import Q484.QuantFull.GridCorrected
import Q484.QuantFull.GridFiniteBudget
import Q484.QuantFull.GridJetBudget
import Q484.QuantFull.GridJetDegree
import Q484.QuantFull.GridJetDen
import Q484.QuantFull.GridJetSize
import Q484.QuantFull.GridNodePower
import Q484.QuantFull.GridPairGlobal
import Q484.QuantFull.GridPolynomialCosts
import Q484.QuantFull.GridReadyCoordinates
import Q484.QuantFull.GridReadyCosts
import Q484.QuantFull.GridReadyLocal
import Q484.QuantFull.GridRowVector
import Q484.QuantFull.GridTupleMarked
import Q484.QuantFull.GridWordPair
import Q484.QuantFull.HeightAnalytic
import Q484.QuantFull.HeightAny
import Q484.QuantFull.HeightCommon
import Q484.QuantFull.HeightCorrected
import Q484.QuantFull.HeightInteger
import Q484.QuantFull.HeightOrbit
import Q484.QuantFull.HeightPhysical
import Q484.QuantFull.HeightProduct
import Q484.QuantFull.HeightShift
import Q484.QuantFull.HeightSource
import Q484.QuantFull.HeightTorus
import Q484.QuantFull.HeightTower
import Q484.QuantFull.InitialTransform
import Q484.QuantFull.IntegerComparison
import Q484.QuantFull.IntegerLayer
import Q484.QuantFull.IntegerLetters
import Q484.QuantFull.IntegerPoly
import Q484.QuantFull.IntegerProduct
import Q484.QuantFull.IntegerWeight
import Q484.QuantFull.JetMap
import Q484.QuantFull.JointLetters
import Q484.QuantFull.KeepOfReceivingRows
import Q484.QuantFull.LayerArithmetic
import Q484.QuantFull.LayerArithmeticAlpha
import Q484.QuantFull.LayerBudget
import Q484.QuantFull.LayerClose
import Q484.QuantFull.LocalizedScale
import Q484.QuantFull.MeasureOfAlphaStation
import Q484.QuantFull.MeasurePresentedDisk
import Q484.QuantFull.MeasurePresentedFields
import Q484.QuantFull.MeasurePresentedReceivers
import Q484.QuantFull.MeasureRows
import Q484.QuantFull.MixedActualBox
import Q484.QuantFull.MixedComparison
import Q484.QuantFull.MixedGoodGridAll
import Q484.QuantFull.MixedHeight
import Q484.QuantFull.MixedLeft
import Q484.QuantFull.MixedLeftIdeal
import Q484.QuantFull.MixedLeftRows
import Q484.QuantFull.MixedMeasureDescent
import Q484.QuantFull.MixedMeasurePresented
import Q484.QuantFull.MixedMeasurePresentedAll
set_option maxHeartbeats 0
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
run_cmd Q484.Checker.auditModule `Q484.QuantFull.EventualSourceOrbit
run_cmd Q484.Checker.auditModule `Q484.QuantFull.EventualTowerOrbit
run_cmd Q484.Checker.auditModule `Q484.QuantFull.EventualTowerScaleBound
run_cmd Q484.Checker.auditModule `Q484.QuantFull.EventualTrueRow
run_cmd Q484.Checker.auditModule `Q484.QuantFull.ExtraSeries
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GapAny
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GapPoly
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GeometricLetters
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GeometricPhysicalCosts
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GeometricSectionFive
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GraphInteger
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GraphReceive
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GraphReceiveProof
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GraphSamples
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GridBudget
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GridCoefficientPair
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GridCorrected
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GridFiniteBudget
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GridJetBudget
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GridJetDegree
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GridJetDen
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GridJetSize
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GridNodePower
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GridPairGlobal
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GridPolynomialCosts
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GridReadyCoordinates
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GridReadyCosts
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GridReadyLocal
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GridRowVector
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GridTupleMarked
run_cmd Q484.Checker.auditModule `Q484.QuantFull.GridWordPair
run_cmd Q484.Checker.auditModule `Q484.QuantFull.HeightAnalytic
run_cmd Q484.Checker.auditModule `Q484.QuantFull.HeightAny
run_cmd Q484.Checker.auditModule `Q484.QuantFull.HeightCommon
run_cmd Q484.Checker.auditModule `Q484.QuantFull.HeightCorrected
run_cmd Q484.Checker.auditModule `Q484.QuantFull.HeightInteger
run_cmd Q484.Checker.auditModule `Q484.QuantFull.HeightOrbit
run_cmd Q484.Checker.auditModule `Q484.QuantFull.HeightPhysical
run_cmd Q484.Checker.auditModule `Q484.QuantFull.HeightProduct
run_cmd Q484.Checker.auditModule `Q484.QuantFull.HeightShift
run_cmd Q484.Checker.auditModule `Q484.QuantFull.HeightSource
run_cmd Q484.Checker.auditModule `Q484.QuantFull.HeightTorus
run_cmd Q484.Checker.auditModule `Q484.QuantFull.HeightTower
run_cmd Q484.Checker.auditModule `Q484.QuantFull.InitialTransform
run_cmd Q484.Checker.auditModule `Q484.QuantFull.IntegerComparison
run_cmd Q484.Checker.auditModule `Q484.QuantFull.IntegerLayer
run_cmd Q484.Checker.auditModule `Q484.QuantFull.IntegerLetters
run_cmd Q484.Checker.auditModule `Q484.QuantFull.IntegerPoly
run_cmd Q484.Checker.auditModule `Q484.QuantFull.IntegerProduct
run_cmd Q484.Checker.auditModule `Q484.QuantFull.IntegerWeight
run_cmd Q484.Checker.auditModule `Q484.QuantFull.JetMap
run_cmd Q484.Checker.auditModule `Q484.QuantFull.JointLetters
run_cmd Q484.Checker.auditModule `Q484.QuantFull.KeepOfReceivingRows
run_cmd Q484.Checker.auditModule `Q484.QuantFull.LayerArithmetic
run_cmd Q484.Checker.auditModule `Q484.QuantFull.LayerArithmeticAlpha
run_cmd Q484.Checker.auditModule `Q484.QuantFull.LayerBudget
run_cmd Q484.Checker.auditModule `Q484.QuantFull.LayerClose
run_cmd Q484.Checker.auditModule `Q484.QuantFull.LocalizedScale
run_cmd Q484.Checker.auditModule `Q484.QuantFull.MeasureOfAlphaStation
run_cmd Q484.Checker.auditModule `Q484.QuantFull.MeasurePresentedDisk
run_cmd Q484.Checker.auditModule `Q484.QuantFull.MeasurePresentedFields
run_cmd Q484.Checker.auditModule `Q484.QuantFull.MeasurePresentedReceivers
run_cmd Q484.Checker.auditModule `Q484.QuantFull.MeasureRows
run_cmd Q484.Checker.auditModule `Q484.QuantFull.MixedActualBox
run_cmd Q484.Checker.auditModule `Q484.QuantFull.MixedComparison
run_cmd Q484.Checker.auditModule `Q484.QuantFull.MixedGoodGridAll
run_cmd Q484.Checker.auditModule `Q484.QuantFull.MixedHeight
run_cmd Q484.Checker.auditModule `Q484.QuantFull.MixedLeft
run_cmd Q484.Checker.auditModule `Q484.QuantFull.MixedLeftIdeal
run_cmd Q484.Checker.auditModule `Q484.QuantFull.MixedLeftRows
run_cmd Q484.Checker.auditModule `Q484.QuantFull.MixedMeasureDescent
run_cmd Q484.Checker.auditModule `Q484.QuantFull.MixedMeasurePresented
run_cmd Q484.Checker.auditModule `Q484.QuantFull.MixedMeasurePresentedAll
