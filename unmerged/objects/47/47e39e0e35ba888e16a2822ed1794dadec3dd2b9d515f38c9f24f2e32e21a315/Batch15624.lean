import Q484.Checker.Tools
import Q484.MixedSlots.FirstVeluDiscLimit
import Q484.MixedSlots.FirstVeluKernelGround
import Q484.MixedSlots.FirstVeluSumGround
import Q484.MixedSlots.FirstVeluTraceDF
import Q484.MixedSlots.FirstVeluTraceLimit
import Q484.MixedSlots.GaloisWitness
import Q484.MixedSlots.GraphEither
import Q484.MixedSlots.GraphMoving
import Q484.MixedSlots.GridSampled
import Q484.MixedSlots.Moving
import Q484.MixedSlots.MovingStopping
import Q484.MixedSlots.OneEquation
import Q484.MixedSlots.OrbitEstimate
import Q484.MixedSlots.RawMoving
import Q484.MixedSlots.SampleCut
import Q484.MixedSlots.SelectedCut
import Q484.MixedSlots.SelectedWitness
import Q484.MixedSlots.ShiftAt
import Q484.MixedSlots.StoppingGalois
import Q484.MixedSlots.SupportedOneEquation
import Q484.MixedSlots.ThreeGridActualBoxN6
import Q484.MixedSlots.ThreeGridActualCloseN6
import Q484.MixedSlots.ThreeGridAllBeta
import Q484.MixedSlots.ThreeGridAllSitesN6
import Q484.MixedSlots.ThreeGridArchExceptionalN7
import Q484.MixedSlots.ThreeGridBetaBoxN6
import Q484.MixedSlots.ThreeGridBetaChartN6
import Q484.MixedSlots.ThreeGridBetaGaloisN6
import Q484.MixedSlots.ThreeGridBetaValuesN7
import Q484.MixedSlots.ThreeGridBettiRowN7
import Q484.MixedSlots.ThreeGridBox
import Q484.MixedSlots.ThreeGridCenterJetN6
import Q484.MixedSlots.ThreeGridChart
import Q484.MixedSlots.ThreeGridChartCountN6
import Q484.MixedSlots.ThreeGridClearN6
import Q484.MixedSlots.ThreeGridCloseN6
import Q484.MixedSlots.ThreeGridCommonBallsN6
import Q484.MixedSlots.ThreeGridCommonRawN6
import Q484.MixedSlots.ThreeGridConsecutive
import Q484.MixedSlots.ThreeGridCoverN6
import Q484.MixedSlots.ThreeGridDBudgetN7
import Q484.MixedSlots.ThreeGridDJetN7
import Q484.MixedSlots.ThreeGridDReadN7
import Q484.MixedSlots.ThreeGridDScaleBudgetN7
import Q484.MixedSlots.ThreeGridDerivativeBudgetN6
import Q484.MixedSlots.ThreeGridDescentBoxN6
import Q484.MixedSlots.ThreeGridDescentN6
import Q484.MixedSlots.ThreeGridDirectionN6
import Q484.MixedSlots.ThreeGridDirectionScalarN6
import Q484.MixedSlots.ThreeGridExact
import Q484.MixedSlots.ThreeGridExpansion
import Q484.MixedSlots.ThreeGridFiniteGoodN7
import Q484.MixedSlots.ThreeGridFiniteLogN7
import Q484.MixedSlots.ThreeGridFiniteTransportN7
import Q484.MixedSlots.ThreeGridFirstExcludeN6
import Q484.MixedSlots.ThreeGridFirstReadN6
import Q484.MixedSlots.ThreeGridFixed
import Q484.MixedSlots.ThreeGridFixedDataN6
import Q484.MixedSlots.ThreeGridGoodPriceN7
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
import Q484.MixedSlots.ThreeGridMarkedArchSquareN7
import Q484.MixedSlots.ThreeGridMarkedBetaHeightN7
import Q484.MixedSlots.ThreeGridMarkedHeightN7
import Q484.MixedSlots.ThreeGridMarkedJointN7
import Q484.MixedSlots.ThreeGridMarkedPriceN7
import Q484.MixedSlots.ThreeGridMarkedValuationN7
import Q484.MixedSlots.ThreeGridMarkedValuationPriceN7
import Q484.MixedSlots.ThreeGridModelN6
import Q484.MixedSlots.ThreeGridMovingCostN7
import Q484.MixedSlots.ThreeGridMovingExceptionalN7
import Q484.MixedSlots.ThreeGridMovingJointDenN7
import Q484.MixedSlots.ThreeGridMovingJointLocalN7
import Q484.MixedSlots.ThreeGridMovingJointN7
import Q484.MixedSlots.ThreeGridMovingJointNormN7
import Q484.MixedSlots.ThreeGridMovingLocalN7
import Q484.MixedSlots.ThreeGridMovingPolynomialCostN7
import Q484.MixedSlots.ThreeGridMovingTransportCostN7
import Q484.MixedSlots.ThreeGridNode
import Q484.MixedSlots.ThreeGridNodeExcludeN6
import Q484.MixedSlots.ThreeGridOnePlaceN7
import Q484.MixedSlots.ThreeGridPadN6
import Q484.MixedSlots.ThreeGridParamRate
import Q484.MixedSlots.ThreeGridParamSeries
import Q484.MixedSlots.ThreeGridPhysical
import Q484.MixedSlots.ThreeGridPlaceChartN6
import Q484.MixedSlots.ThreeGridPlaceCloseN7
import Q484.MixedSlots.ThreeGridPlaceCompleteN7
import Q484.MixedSlots.ThreeGridPlaceDescentN7
import Q484.MixedSlots.ThreeGridPlaceErrorN6
import Q484.MixedSlots.ThreeGridPlaceFamilyN7
import Q484.MixedSlots.ThreeGridPlaceGaussN6
import Q484.MixedSlots.ThreeGridPlaceLabelsN6
import Q484.MixedSlots.ThreeGridPlaceModelN7
import Q484.MixedSlots.ThreeGridPlaceRadiusN6
import Q484.MixedSlots.ThreeGridPlaceReadN6
import Q484.MixedSlots.ThreeGridPlaceRowN7
import Q484.MixedSlots.ThreeGridPlaceSourceN6
import Q484.MixedSlots.ThreeGridPlaceTailN6
import Q484.MixedSlots.ThreeGridPlainSelectedN6
import Q484.MixedSlots.ThreeGridPointCostN6
import Q484.MixedSlots.ThreeGridPolynomialCostN7
import Q484.MixedSlots.ThreeGridProductBudgetN6
import Q484.MixedSlots.ThreeGridProductPoleN6
import Q484.MixedSlots.ThreeGridProjectionN6
import Q484.MixedSlots.ThreeGridRadiusN6
import Q484.MixedSlots.ThreeGridRawSourceN6
import Q484.MixedSlots.ThreeGridRawSourceReadN6
import Q484.MixedSlots.ThreeGridRawSourceReadN7
import Q484.MixedSlots.ThreeGridRealN6
import Q484.MixedSlots.ThreeGridReceive
import Q484.MixedSlots.ThreeGridRegularCloseN6
import Q484.MixedSlots.ThreeGridRegularMatch23
import Q484.MixedSlots.ThreeGridRegularPatched23
import Q484.MixedSlots.ThreeGridReindexedBoxN6
import Q484.MixedSlots.ThreeGridRetain
import Q484.MixedSlots.ThreeGridRetainedN6
import Q484.MixedSlots.ThreeGridScaleBallsN6
import Q484.MixedSlots.ThreeGridSelectedTowerN6
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstVeluDiscLimit
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstVeluKernelGround
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstVeluSumGround
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstVeluTraceDF
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstVeluTraceLimit
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.GaloisWitness
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.GraphEither
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.GraphMoving
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.GridSampled
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.Moving
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.MovingStopping
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.OneEquation
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.OrbitEstimate
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.RawMoving
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.SampleCut
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.SelectedCut
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.SelectedWitness
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ShiftAt
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.StoppingGalois
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.SupportedOneEquation
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridActualBoxN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridActualCloseN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridAllBeta
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridAllSitesN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridArchExceptionalN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridBetaBoxN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridBetaChartN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridBetaGaloisN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridBetaValuesN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridBettiRowN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridBox
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridCenterJetN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridChart
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridChartCountN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridClearN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridCloseN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridCommonBallsN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridCommonRawN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridConsecutive
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridCoverN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDBudgetN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDJetN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDReadN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDScaleBudgetN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDerivativeBudgetN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDescentBoxN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDescentN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDirectionN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridDirectionScalarN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridExact
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridExpansion
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridFiniteGoodN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridFiniteLogN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridFiniteTransportN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridFirstExcludeN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridFirstReadN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridFixed
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridFixedDataN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridGoodPriceN7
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
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedArchSquareN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedBetaHeightN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedHeightN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedJointN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedPriceN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedValuationN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMarkedValuationPriceN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridModelN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingCostN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingExceptionalN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingJointDenN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingJointLocalN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingJointN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingJointNormN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingLocalN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingPolynomialCostN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridMovingTransportCostN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridNode
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridNodeExcludeN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridOnePlaceN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPadN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridParamRate
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridParamSeries
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPhysical
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceChartN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceCloseN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceCompleteN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceDescentN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceErrorN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceFamilyN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceGaussN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceLabelsN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceModelN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceRadiusN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceReadN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceRowN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceSourceN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlaceTailN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPlainSelectedN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPointCostN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridPolynomialCostN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridProductBudgetN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridProductPoleN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridProjectionN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRadiusN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRawSourceN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRawSourceReadN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRawSourceReadN7
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRealN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridReceive
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRegularCloseN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRegularMatch23
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRegularPatched23
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridReindexedBoxN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRetain
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridRetainedN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridScaleBallsN6
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ThreeGridSelectedTowerN6
