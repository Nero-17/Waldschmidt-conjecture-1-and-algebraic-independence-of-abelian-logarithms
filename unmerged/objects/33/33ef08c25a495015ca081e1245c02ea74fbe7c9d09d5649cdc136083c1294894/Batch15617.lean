import Q484.Checker.Tools
import Q484.MixedSlots.FirstPeriodVeluPer
import Q484.MixedSlots.FirstPeriodVeluPost
import Q484.MixedSlots.FirstPeriodVeluPull
import Q484.MixedSlots.FirstPeriodVeluReindex
import Q484.MixedSlots.FirstPeriodVeluSeparable
import Q484.MixedSlots.FirstPeriodVeluSmooth
import Q484.MixedSlots.FirstVeluDFCast
import Q484.MixedSlots.FirstVeluDiscLimit
import Q484.MixedSlots.FirstVeluKernelGround
import Q484.MixedSlots.FirstVeluSumGround
import Q484.MixedSlots.FirstVeluTraceCosets
import Q484.MixedSlots.FirstVeluTraceDF
import Q484.MixedSlots.FirstVeluTraceLimit
import Q484.MixedSlots.FirstVeluTraceLong
import Q484.MixedSlots.FirstVeluTraceScale
import Q484.MixedSlots.GaloisWitness
import Q484.MixedSlots.GraphEither
import Q484.MixedSlots.GraphMoving
import Q484.MixedSlots.GridSampled
import Q484.MixedSlots.Moving
import Q484.MixedSlots.MovingStopping
import Q484.MixedSlots.OneEquation
import Q484.MixedSlots.OrbitEstimate
import Q484.MixedSlots.PolynomialH
import Q484.MixedSlots.RawMoving
import Q484.MixedSlots.RowEstimate
import Q484.MixedSlots.RowStage
import Q484.MixedSlots.SampleCut
import Q484.MixedSlots.SelectedCut
import Q484.MixedSlots.SelectedWitness
import Q484.MixedSlots.ShiftAt
import Q484.MixedSlots.Stopping
import Q484.MixedSlots.StoppingGalois
import Q484.MixedSlots.SupportBasis
import Q484.MixedSlots.SupportForms
import Q484.MixedSlots.SupportedOneEquation
import Q484.MixedSlots.ThreeGridActualBoxN6
import Q484.MixedSlots.ThreeGridActualCloseN6
import Q484.MixedSlots.ThreeGridAllBeta
import Q484.MixedSlots.ThreeGridAllSitesN6
import Q484.MixedSlots.ThreeGridArchExceptionalN7
import Q484.MixedSlots.ThreeGridBeta
import Q484.MixedSlots.ThreeGridBetaBoxN6
import Q484.MixedSlots.ThreeGridBetaChartN6
import Q484.MixedSlots.ThreeGridBetaCurve
import Q484.MixedSlots.ThreeGridBetaGaloisN6
import Q484.MixedSlots.ThreeGridBetaRead
import Q484.MixedSlots.ThreeGridBetaValuesN7
import Q484.MixedSlots.ThreeGridBettiRowN7
import Q484.MixedSlots.ThreeGridBox
import Q484.MixedSlots.ThreeGridCenterJetN6
import Q484.MixedSlots.ThreeGridChart
import Q484.MixedSlots.ThreeGridChartCountN6
import Q484.MixedSlots.ThreeGridClearN6
import Q484.MixedSlots.ThreeGridCloseN6
import Q484.MixedSlots.ThreeGridCoeffN6
import Q484.MixedSlots.ThreeGridCommonBallsN6
import Q484.MixedSlots.ThreeGridCommonRawN6
import Q484.MixedSlots.ThreeGridComplexTripleN7
import Q484.MixedSlots.ThreeGridConsecutive
import Q484.MixedSlots.ThreeGridCoverN6
import Q484.MixedSlots.ThreeGridDBudgetN7
import Q484.MixedSlots.ThreeGridDDetN6
import Q484.MixedSlots.ThreeGridDDirectionNormN7
import Q484.MixedSlots.ThreeGridDInverseN7
import Q484.MixedSlots.ThreeGridDJetN7
import Q484.MixedSlots.ThreeGridDPrecisionN7
import Q484.MixedSlots.ThreeGridDRankBudgetN7
import Q484.MixedSlots.ThreeGridDReadN7
import Q484.MixedSlots.ThreeGridDScaleBudgetN7
import Q484.MixedSlots.ThreeGridDSlotN7
import Q484.MixedSlots.ThreeGridDSymbolN7
import Q484.MixedSlots.ThreeGridDSymbolScaleN7
import Q484.MixedSlots.ThreeGridDerivativeBudgetN6
import Q484.MixedSlots.ThreeGridDescentBoxN6
import Q484.MixedSlots.ThreeGridDescentN6
import Q484.MixedSlots.ThreeGridDirectionN6
import Q484.MixedSlots.ThreeGridDirectionScalarN6
import Q484.MixedSlots.ThreeGridExact
import Q484.MixedSlots.ThreeGridExpansion
import Q484.MixedSlots.ThreeGridFiniteGoodN7
import Q484.MixedSlots.ThreeGridFiniteIntegralN7
import Q484.MixedSlots.ThreeGridFiniteLogN7
import Q484.MixedSlots.ThreeGridFiniteTransportN7
import Q484.MixedSlots.ThreeGridFirstExcludeN6
import Q484.MixedSlots.ThreeGridFirstReadN6
import Q484.MixedSlots.ThreeGridFixed
import Q484.MixedSlots.ThreeGridFixedDataN6
import Q484.MixedSlots.ThreeGridFixedMarkedDenN7
import Q484.MixedSlots.ThreeGridGaloisLiftN7
import Q484.MixedSlots.ThreeGridGoodPriceN7
import Q484.MixedSlots.ThreeGridHorizontalDegreeN6
import Q484.MixedSlots.ThreeGridHorizontalHeightN7
import Q484.MixedSlots.ThreeGridIntegralCostN6
import Q484.MixedSlots.ThreeGridJet
import Q484.MixedSlots.ThreeGridLocalPermN6
import Q484.MixedSlots.ThreeGridManyBallsN6
import Q484.MixedSlots.ThreeGridManyBoxN6
import Q484.MixedSlots.ThreeGridManyCloseN6
import Q484.MixedSlots.ThreeGridManyGoodN6
import Q484.MixedSlots.ThreeGridManyModelN6
import Q484.MixedSlots.ThreeGridManyRateN6
import Q484.MixedSlots.ThreeGridManyRegularN6
import Q484.MixedSlots.ThreeGridManySeriesN6
import Q484.MixedSlots.ThreeGridMarkedAffineSquareN7
import Q484.MixedSlots.ThreeGridMarkedArchN7
import Q484.MixedSlots.ThreeGridMarkedArchSquareN7
import Q484.MixedSlots.ThreeGridMarkedBetaHeightN7
import Q484.MixedSlots.ThreeGridMarkedBetaReadN7
import Q484.MixedSlots.ThreeGridMarkedChangeN7
import Q484.MixedSlots.ThreeGridMarkedGlobalN7
import Q484.MixedSlots.ThreeGridMarkedHeightN7
import Q484.MixedSlots.ThreeGridMarkedJointN7
import Q484.MixedSlots.ThreeGridMarkedNormN7
import Q484.MixedSlots.ThreeGridMarkedPriceN7
import Q484.MixedSlots.ThreeGridMarkedRadiusN7
import Q484.MixedSlots.ThreeGridMarkedSlopeNormN7
import Q484.MixedSlots.ThreeGridMarkedSquareGlobalN7
import Q484.MixedSlots.ThreeGridMarkedSquareN7
import Q484.MixedSlots.ThreeGridMarkedTangentN7
import Q484.MixedSlots.ThreeGridMarkedTripleReadN7
import Q484.MixedSlots.ThreeGridMarkedValuationN7
import Q484.MixedSlots.ThreeGridMarkedValuationPriceN7
import Q484.MixedSlots.ThreeGridModelN6
import Q484.MixedSlots.ThreeGridMovingBetaN7
import Q484.MixedSlots.ThreeGridMovingBetaNormN7
import Q484.MixedSlots.ThreeGridMovingCostN7
import Q484.MixedSlots.ThreeGridMovingExceptionalN7
import Q484.MixedSlots.ThreeGridMovingJointDenN7
import Q484.MixedSlots.ThreeGridMovingJointLocalN7
import Q484.MixedSlots.ThreeGridMovingJointN7
import Q484.MixedSlots.ThreeGridMovingJointNormN7
import Q484.MixedSlots.ThreeGridMovingLocalN7
import Q484.MixedSlots.ThreeGridMovingNonTorsionN7
import Q484.MixedSlots.ThreeGridMovingPolynomialCostN7
import Q484.MixedSlots.ThreeGridMovingSeparatedN7
import Q484.MixedSlots.ThreeGridMovingSlopeLocalN7
import Q484.MixedSlots.ThreeGridMovingTransportCostN7
import Q484.MixedSlots.ThreeGridMovingUnitN7
import Q484.MixedSlots.ThreeGridNeroRelabel
import Q484.MixedSlots.ThreeGridNode
import Q484.MixedSlots.ThreeGridNodeExcludeN6
import Q484.MixedSlots.ThreeGridOnePlaceN7
import Q484.MixedSlots.ThreeGridOrbitIntegral
import Q484.MixedSlots.ThreeGridPadN6
import Q484.MixedSlots.ThreeGridParamRate
import Q484.MixedSlots.ThreeGridParamSeries
import Q484.MixedSlots.ThreeGridPhysical
import Q484.MixedSlots.ThreeGridPlaceActualXYN7
import Q484.MixedSlots.ThreeGridPlaceBetaN6
import Q484.MixedSlots.ThreeGridPlaceChartN6
import Q484.MixedSlots.ThreeGridPlaceCloseN7
import Q484.MixedSlots.ThreeGridPlaceCompleteN7
import Q484.MixedSlots.ThreeGridPlaceDescentN7
import Q484.MixedSlots.ThreeGridPlaceEndpointN6
import Q484.MixedSlots.ThreeGridPlaceErrorN6
import Q484.MixedSlots.ThreeGridPlaceFamilyN7
import Q484.MixedSlots.ThreeGridPlaceFlowN6
import Q484.MixedSlots.ThreeGridPlaceGaussN6
import Q484.MixedSlots.ThreeGridPlaceJointXYN7
import Q484.MixedSlots.ThreeGridPlaceLabelsN6
import Q484.MixedSlots.ThreeGridPlaceLabelsN7
import Q484.MixedSlots.ThreeGridPlaceLongN6
import Q484.MixedSlots.ThreeGridPlaceMapN7
import Q484.MixedSlots.ThreeGridPlaceModelN7
import Q484.MixedSlots.ThreeGridPlaceRadiusN6
import Q484.MixedSlots.ThreeGridPlaceReadN6
import Q484.MixedSlots.ThreeGridPlaceRowN7
import Q484.MixedSlots.ThreeGridPlaceSeriesN6
import Q484.MixedSlots.ThreeGridPlaceShearsN6
import Q484.MixedSlots.ThreeGridPlaceSourceN6
import Q484.MixedSlots.ThreeGridPlaceTailN6
import Q484.MixedSlots.ThreeGridPlaceTowerXYN7
import Q484.MixedSlots.ThreeGridPlaceXYN7
import Q484.MixedSlots.ThreeGridPlainSelectedN6
import Q484.MixedSlots.ThreeGridPointCostN6
import Q484.MixedSlots.ThreeGridPoleN6
import Q484.MixedSlots.ThreeGridPolynomialCostN7
import Q484.MixedSlots.ThreeGridPrimeWindowN6
import Q484.MixedSlots.ThreeGridProductBudgetN6
import Q484.MixedSlots.ThreeGridProductPoleN6
import Q484.MixedSlots.ThreeGridProjectionN6
import Q484.MixedSlots.ThreeGridRadiusN6
import Q484.MixedSlots.ThreeGridRawSourceN6
import Q484.MixedSlots.ThreeGridRawSourceReadN6
import Q484.MixedSlots.ThreeGridRawSourceReadN7
import Q484.MixedSlots.ThreeGridRealN6
import Q484.MixedSlots.ThreeGridReceive
import Q484.MixedSlots.ThreeGridReceiveBothN6
import Q484.MixedSlots.ThreeGridReceiveDetN6
import Q484.MixedSlots.ThreeGridReceiveShearsN6
import Q484.MixedSlots.ThreeGridRegularCloseN6
import Q484.MixedSlots.ThreeGridRegularMatch23
import Q484.MixedSlots.ThreeGridRegularPatched23
import Q484.MixedSlots.ThreeGridReindexedBoxN6
import Q484.MixedSlots.ThreeGridRepresentatives
import Q484.MixedSlots.ThreeGridRetain
import Q484.MixedSlots.ThreeGridRetainedN6
import Q484.MixedSlots.ThreeGridScaleBallsN6
import Q484.MixedSlots.ThreeGridSelectedDivisorsN6
import Q484.MixedSlots.ThreeGridSelectedTowerN6
import Q484.MixedSlots.ThreeGridSeries
import Q484.MixedSlots.ThreeGridSitesN6
import Q484.MixedSlots.ThreeGridSix
import Q484.MixedSlots.ThreeGridSlopeReadN6
import Q484.MixedSlots.ThreeGridSourceCloseN6
import Q484.MixedSlots.ThreeGridSpecBoundN6
import Q484.MixedSlots.ThreeGridSpecDegreeN6
import Q484.MixedSlots.ThreeGridSquare
import Q484.MixedSlots.ThreeGridTorsionBeta
import Q484.MixedSlots.ThreeGridTorsionChart
import Q484.MixedSlots.ThreeGridTorsionEval
import Q484.MixedSlots.ThreeGridTorsionLabels
import Q484.MixedSlots.ThreeGridTorsionXY
import Q484.MixedSlots.ThreeGridTowerAllN7
import Q484.MixedSlots.ThreeGridTowerBareN7
import Q484.MixedSlots.ThreeGridTowerBothN7
import Q484.MixedSlots.ThreeGridTowerCloseN7
import Q484.MixedSlots.ThreeGridTowerCompleteN7
import Q484.MixedSlots.ThreeGridTowerFamilyN7
import Q484.MixedSlots.ThreeGridTowerGaloisN7
import Q484.MixedSlots.ThreeGridTowerMissN7
import Q484.MixedSlots.ThreeGridTowerN6
import Q484.MixedSlots.ThreeGridTowerSlotN7
import Q484.MixedSlots.ThreeGridTransportCostN7
import Q484.MixedSlots.ThreeGridTripleLiftN7
import Q484.MixedSlots.ThreeGridTriplePeriodN7
import Q484.MixedSlots.ThreeGridTriplePriceN7
import Q484.MixedSlots.ThreeGridTripleShiftLiftN7
import Q484.MixedSlots.ThreeGridTruncBudgetN6
import Q484.MixedSlots.ThreeGridTubeN6
import Q484.MixedSlots.ThreeGridValuationOfPlaceN7
import Q484.MixedSlots.ThreeGridVector
import Q484.MixedSlots.ThreeGridVectorRate
import Q484.MixedSlots.ThreeGridVectorSeries
import Q484.MixedSlots.ThreeGridWeightBudgetN6
import Q484.MixedSlots.ThreeGridWindowN6
import Q484.MixedSlots.ThreeGridWordCostN7
import Q484.MixedSlots.ThreeGridXY
import Q484.MixedSlots.ThreeGridZeroBadClearN7
import Q484.MixedSlots.ThreeGridZeroBadFixedN7
import Q484.MixedSlots.ThreeGridZeroBadIntegralN7
import Q484.MixedSlots.ThreeGridZeroBadLogN7
import Q484.MixedSlots.ThreeGridZeroBadNormN7
import Q484.MixedSlots.ThreeGridZeroBadScaleN7
import Q484.MixedSlots.ThreeGridZeroBaseN7
import Q484.MixedSlots.ThreeGridZeroBaseStrongN7
import Q484.MixedSlots.ThreeGridZeroBetaStrongN7
import Q484.MixedSlots.ThreeGridZeroCloseStrongN7
import Q484.MixedSlots.ThreeGridZeroConstantPriceN7
import Q484.MixedSlots.ThreeGridZeroCurveN7
import Q484.MixedSlots.ThreeGridZeroDBaseN7
import Q484.MixedSlots.ThreeGridZeroDReadStrongN7
import Q484.MixedSlots.ThreeGridZeroDescentStrongN7
import Q484.MixedSlots.ThreeGridZeroFirstStrongN7
import Q484.MixedSlots.ThreeGridZeroHeightPriceN7
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodVeluPer
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodVeluPost
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodVeluPull
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodVeluReindex
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodVeluSeparable
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodVeluSmooth
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstVeluDFCast
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstVeluDiscLimit
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstVeluKernelGround
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstVeluSumGround
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstVeluTraceCosets
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstVeluTraceDF
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstVeluTraceLimit
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstVeluTraceLong
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstVeluTraceScale
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.GaloisWitness
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.GraphEither
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.GraphMoving
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.GridSampled
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.Moving
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.MovingStopping
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.OneEquation
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.OrbitEstimate
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.PolynomialH
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.RawMoving
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.RowEstimate
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.RowStage
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.SampleCut
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.SelectedCut
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.SelectedWitness
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ShiftAt
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.Stopping
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.StoppingGalois
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.SupportBasis
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.SupportForms
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.SupportedOneEquation
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridActualBoxN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridActualCloseN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridAllBeta
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridAllSitesN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridArchExceptionalN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridBeta
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridBetaBoxN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridBetaChartN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridBetaCurve
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridBetaGaloisN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridBetaRead
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridBetaValuesN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridBettiRowN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridBox
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridCenterJetN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridChart
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridChartCountN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridClearN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridCloseN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridCoeffN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridCommonBallsN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridCommonRawN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridComplexTripleN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridConsecutive
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridCoverN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDBudgetN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDDetN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDDirectionNormN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDInverseN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDJetN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDPrecisionN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDRankBudgetN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDReadN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDScaleBudgetN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDSlotN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDSymbolN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDSymbolScaleN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDerivativeBudgetN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDescentBoxN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDescentN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDirectionN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDirectionScalarN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridExact
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridExpansion
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridFiniteGoodN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridFiniteIntegralN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridFiniteLogN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridFiniteTransportN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridFirstExcludeN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridFirstReadN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridFixed
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridFixedDataN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridFixedMarkedDenN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridGaloisLiftN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridGoodPriceN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridHorizontalDegreeN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridHorizontalHeightN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridIntegralCostN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridJet
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridLocalPermN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridManyBallsN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridManyBoxN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridManyCloseN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridManyGoodN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridManyModelN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridManyRateN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridManyRegularN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridManySeriesN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedAffineSquareN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedArchN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedArchSquareN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedBetaHeightN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedBetaReadN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedChangeN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedGlobalN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedHeightN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedJointN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedNormN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedPriceN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedRadiusN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedSlopeNormN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedSquareGlobalN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedSquareN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedTangentN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedTripleReadN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedValuationN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedValuationPriceN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridModelN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingBetaN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingBetaNormN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingCostN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingExceptionalN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingJointDenN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingJointLocalN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingJointN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingJointNormN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingLocalN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingNonTorsionN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingPolynomialCostN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingSeparatedN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingSlopeLocalN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingTransportCostN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingUnitN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridNeroRelabel
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridNode
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridNodeExcludeN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridOnePlaceN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridOrbitIntegral
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPadN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridParamRate
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridParamSeries
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPhysical
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceActualXYN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceBetaN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceChartN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceCloseN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceCompleteN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceDescentN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceEndpointN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceErrorN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceFamilyN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceFlowN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceGaussN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceJointXYN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceLabelsN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceLabelsN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceLongN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceMapN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceModelN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceRadiusN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceReadN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceRowN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceSeriesN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceShearsN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceSourceN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceTailN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceTowerXYN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceXYN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlainSelectedN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPointCostN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPoleN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPolynomialCostN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPrimeWindowN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridProductBudgetN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridProductPoleN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridProjectionN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRadiusN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRawSourceN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRawSourceReadN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRawSourceReadN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRealN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridReceive
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridReceiveBothN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridReceiveDetN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridReceiveShearsN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRegularCloseN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRegularMatch23
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRegularPatched23
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridReindexedBoxN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRepresentatives
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRetain
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRetainedN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridScaleBallsN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridSelectedDivisorsN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridSelectedTowerN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridSeries
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridSitesN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridSix
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridSlopeReadN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridSourceCloseN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridSpecBoundN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridSpecDegreeN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridSquare
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTorsionBeta
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTorsionChart
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTorsionEval
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTorsionLabels
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTorsionXY
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTowerAllN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTowerBareN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTowerBothN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTowerCloseN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTowerCompleteN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTowerFamilyN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTowerGaloisN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTowerMissN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTowerN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTowerSlotN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTransportCostN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTripleLiftN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTriplePeriodN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTriplePriceN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTripleShiftLiftN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTruncBudgetN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridTubeN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridValuationOfPlaceN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridVector
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridVectorRate
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridVectorSeries
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridWeightBudgetN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridWindowN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridWordCostN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridXY
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridZeroBadClearN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridZeroBadFixedN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridZeroBadIntegralN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridZeroBadLogN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridZeroBadNormN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridZeroBadScaleN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridZeroBaseN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridZeroBaseStrongN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridZeroBetaStrongN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridZeroCloseStrongN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridZeroConstantPriceN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridZeroCurveN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridZeroDBaseN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridZeroDReadStrongN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridZeroDescentStrongN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridZeroFirstStrongN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridZeroHeightPriceN7
