import Q484.Checker.Tools
import Q484.HeightFull.H23DenseFrame
import Q484.HeightFull.H23FactorGeom
import Q484.HeightFull.H23Frame
import Q484.HeightFull.H23FrameCoord
import Q484.HeightFull.H23FrameExact
import Q484.HeightFull.H23FrameFromSlope
import Q484.HeightFull.H23FrameGeometric
import Q484.HeightFull.H23FrameRatio
import Q484.HeightFull.H23Kernel
import Q484.HeightFull.H23Milne
import Q484.HeightFull.H23Nonzero
import Q484.HeightFull.H23Origin
import Q484.HeightFull.H23Period
import Q484.HeightFull.H23Section
import Q484.HeightFull.H23Uniform
import Q484.HeightFull.H23ZeroMark
import Q484.HeightFull.HJetComplex
import Q484.HeightFull.HJetComplexCubic
import Q484.HeightFull.HJetComplexFrame
import Q484.HeightFull.HJetComplexInitial
import Q484.HeightFull.HJetComplexLaw
import Q484.HeightFull.HJetComplexPeriod
import Q484.HeightFull.HJetComplexSeries
import Q484.HeightFull.HPScaledReceive
import Q484.HeightFull.HValueCoset
import Q484.HeightFull.HValueGroup
import Q484.HeightFull.HValueIntegralGroup
import Q484.HeightFull.HValueJetBounds
import Q484.HeightFull.HValueJetCoset
import Q484.HeightFull.HValueJetLong
import Q484.HeightFull.HValueJetPeriodLong
import Q484.HeightFull.HValueJetSplit
import Q484.HeightFull.HValueLongShift
import Q484.HeightFull.HValuePeriod
import Q484.HeightFull.HValuePeriodGroup
import Q484.HeightFull.HValuePeriodShift
import Q484.HeightFull.HValueShiftB
import Q484.HeightFull.HValueTorsionGroup
import Q484.HeightFull.HpOrbitBall
import Q484.HeightFull.HpOrbitDisk
import Q484.HeightFull.HpReceiveRate
import Q484.HeightFull.HpSlopeWindow
import Q484.HeightFull.HpWindowBall
import Q484.HeightFull.IntegralGridActual
import Q484.HeightFull.IntegralGridEndpoint
import Q484.HeightFull.IntegralGridLift
import Q484.HeightFull.IntegralGridLiftBound
import Q484.HeightFull.IntegralGridLiftChart
import Q484.HeightFull.IntegralGridLiftClear
import Q484.HeightFull.IntegralGridLiftLocal
import Q484.HeightFull.IntegralGridOrbit
import Q484.HeightFull.IntegralGridRaw
import Q484.HeightFull.IntegralGridSample
import Q484.HeightFull.IntegralGridSlice
import Q484.HeightFull.IntegralGridSpecialize
import Q484.HeightFull.IntegralGridWeights
import Q484.HeightFull.JetArchValue
import Q484.HeightFull.JetAtPoint
import Q484.HeightFull.JetBaseValue
import Q484.HeightFull.JetBudgetGrowth
import Q484.HeightFull.JetDenValue
import Q484.HeightFull.JetPhysicalCosts
import Q484.HeightFull.JetPlaceCosts
import Q484.HeightFull.JetProjectiveCosts
import Q484.HeightFull.JetReceiveValue
import Q484.HeightFull.JetSampleNumerics
import Q484.HeightFull.JetWordGrowth
import Q484.HeightFull.LineScale
import Q484.HeightFull.LongDiskMarks
import Q484.HeightFull.LongDiskPoles
import Q484.HeightFull.LongPointLift
import Q484.HeightFull.LongShiftDisk
import Q484.HeightFull.LongShiftLabel
import Q484.HeightFull.LongShiftMarked
import Q484.HeightFull.LongShiftPoint
import Q484.HeightFull.MarkDivisionLabel
import Q484.HeightFull.MarkProject
import Q484.HeightFull.MarkProjectSigma
import Q484.HeightFull.MarkedActualRow
import Q484.HeightFull.MarkedAllPointsField
import Q484.HeightFull.MarkedAlphaParam
import Q484.HeightFull.MarkedAlphaParamFrame
import Q484.HeightFull.MarkedArchAffine
import Q484.HeightFull.MarkedArchAll
import Q484.HeightFull.MarkedArchAvoid
import Q484.HeightFull.MarkedArchBad
import Q484.HeightFull.MarkedArchBasis
import Q484.HeightFull.MarkedArchChange
import Q484.HeightFull.MarkedArchClassical
import Q484.HeightFull.MarkedArchCommonLogs
import Q484.HeightFull.MarkedArchCurveBasis
import Q484.HeightFull.MarkedArchCurveOrbit
import Q484.HeightFull.MarkedArchCurvePhysical
import Q484.HeightFull.MarkedArchCurveX
import Q484.HeightFull.MarkedArchEquiv
import Q484.HeightFull.MarkedArchExpProject
import Q484.HeightFull.MarkedArchFamilyAt
import Q484.HeightFull.MarkedArchFixed
import Q484.HeightFull.MarkedArchGrid
import Q484.HeightFull.MarkedArchGround
import Q484.HeightFull.MarkedArchInclInj
import Q484.HeightFull.MarkedArchLocal
import Q484.HeightFull.MarkedArchLogBase
import Q484.HeightFull.MarkedArchModel
import Q484.HeightFull.MarkedArchNormalized
import Q484.HeightFull.MarkedArchNormalizedAt
import Q484.HeightFull.MarkedArchNormalizedShared
import Q484.HeightFull.MarkedArchOrbitScale
import Q484.HeightFull.MarkedArchOrientedShared
import Q484.HeightFull.MarkedArchPeriods
import Q484.HeightFull.MarkedArchPerm
import Q484.HeightFull.MarkedArchPlaces
import Q484.HeightFull.MarkedArchProjected
import Q484.HeightFull.MarkedArchPsi
import Q484.HeightFull.MarkedArchRatio
import Q484.HeightFull.MarkedArchRatioCombine
import Q484.HeightFull.MarkedArchRefBase
import Q484.HeightFull.MarkedArchSelected
import Q484.HeightFull.MarkedArchShared
import Q484.HeightFull.MarkedArchSigma
import Q484.HeightFull.MarkedArchSigmaExists
import Q484.HeightFull.MarkedArchSigmaSource
import Q484.HeightFull.MarkedArchSigmaTarget
import Q484.HeightFull.MarkedArchTorBasis
import Q484.HeightFull.MarkedArchTorPull
import Q484.HeightFull.MarkedArchTorRows
import Q484.HeightFull.MarkedArchUni
import Q484.HeightFull.MarkedArchUniChart
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.HeightFull.H23DenseFrame
run_cmd Q484.Checker.auditModule `Q484.HeightFull.H23FactorGeom
run_cmd Q484.Checker.auditModule `Q484.HeightFull.H23Frame
run_cmd Q484.Checker.auditModule `Q484.HeightFull.H23FrameCoord
run_cmd Q484.Checker.auditModule `Q484.HeightFull.H23FrameExact
run_cmd Q484.Checker.auditModule `Q484.HeightFull.H23FrameFromSlope
run_cmd Q484.Checker.auditModule `Q484.HeightFull.H23FrameGeometric
run_cmd Q484.Checker.auditModule `Q484.HeightFull.H23FrameRatio
run_cmd Q484.Checker.auditModule `Q484.HeightFull.H23Kernel
run_cmd Q484.Checker.auditModule `Q484.HeightFull.H23Milne
run_cmd Q484.Checker.auditModule `Q484.HeightFull.H23Nonzero
run_cmd Q484.Checker.auditModule `Q484.HeightFull.H23Origin
run_cmd Q484.Checker.auditModule `Q484.HeightFull.H23Period
run_cmd Q484.Checker.auditModule `Q484.HeightFull.H23Section
run_cmd Q484.Checker.auditModule `Q484.HeightFull.H23Uniform
run_cmd Q484.Checker.auditModule `Q484.HeightFull.H23ZeroMark
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HJetComplex
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HJetComplexCubic
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HJetComplexFrame
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HJetComplexInitial
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HJetComplexLaw
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HJetComplexPeriod
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HJetComplexSeries
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HPScaledReceive
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HValueCoset
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HValueGroup
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HValueIntegralGroup
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HValueJetBounds
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HValueJetCoset
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HValueJetLong
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HValueJetPeriodLong
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HValueJetSplit
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HValueLongShift
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HValuePeriod
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HValuePeriodGroup
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HValuePeriodShift
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HValueShiftB
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HValueTorsionGroup
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HpOrbitBall
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HpOrbitDisk
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HpReceiveRate
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HpSlopeWindow
run_cmd Q484.Checker.auditModule `Q484.HeightFull.HpWindowBall
run_cmd Q484.Checker.auditModule `Q484.HeightFull.IntegralGridActual
run_cmd Q484.Checker.auditModule `Q484.HeightFull.IntegralGridEndpoint
run_cmd Q484.Checker.auditModule `Q484.HeightFull.IntegralGridLift
run_cmd Q484.Checker.auditModule `Q484.HeightFull.IntegralGridLiftBound
run_cmd Q484.Checker.auditModule `Q484.HeightFull.IntegralGridLiftChart
run_cmd Q484.Checker.auditModule `Q484.HeightFull.IntegralGridLiftClear
run_cmd Q484.Checker.auditModule `Q484.HeightFull.IntegralGridLiftLocal
run_cmd Q484.Checker.auditModule `Q484.HeightFull.IntegralGridOrbit
run_cmd Q484.Checker.auditModule `Q484.HeightFull.IntegralGridRaw
run_cmd Q484.Checker.auditModule `Q484.HeightFull.IntegralGridSample
run_cmd Q484.Checker.auditModule `Q484.HeightFull.IntegralGridSlice
run_cmd Q484.Checker.auditModule `Q484.HeightFull.IntegralGridSpecialize
run_cmd Q484.Checker.auditModule `Q484.HeightFull.IntegralGridWeights
run_cmd Q484.Checker.auditModule `Q484.HeightFull.JetArchValue
run_cmd Q484.Checker.auditModule `Q484.HeightFull.JetAtPoint
run_cmd Q484.Checker.auditModule `Q484.HeightFull.JetBaseValue
run_cmd Q484.Checker.auditModule `Q484.HeightFull.JetBudgetGrowth
run_cmd Q484.Checker.auditModule `Q484.HeightFull.JetDenValue
run_cmd Q484.Checker.auditModule `Q484.HeightFull.JetPhysicalCosts
run_cmd Q484.Checker.auditModule `Q484.HeightFull.JetPlaceCosts
run_cmd Q484.Checker.auditModule `Q484.HeightFull.JetProjectiveCosts
run_cmd Q484.Checker.auditModule `Q484.HeightFull.JetReceiveValue
run_cmd Q484.Checker.auditModule `Q484.HeightFull.JetSampleNumerics
run_cmd Q484.Checker.auditModule `Q484.HeightFull.JetWordGrowth
run_cmd Q484.Checker.auditModule `Q484.HeightFull.LineScale
run_cmd Q484.Checker.auditModule `Q484.HeightFull.LongDiskMarks
run_cmd Q484.Checker.auditModule `Q484.HeightFull.LongDiskPoles
run_cmd Q484.Checker.auditModule `Q484.HeightFull.LongPointLift
run_cmd Q484.Checker.auditModule `Q484.HeightFull.LongShiftDisk
run_cmd Q484.Checker.auditModule `Q484.HeightFull.LongShiftLabel
run_cmd Q484.Checker.auditModule `Q484.HeightFull.LongShiftMarked
run_cmd Q484.Checker.auditModule `Q484.HeightFull.LongShiftPoint
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkDivisionLabel
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkProject
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkProjectSigma
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedActualRow
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedAllPointsField
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedAlphaParam
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedAlphaParamFrame
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchAffine
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchAll
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchAvoid
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchBad
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchBasis
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchChange
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchClassical
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchCommonLogs
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchCurveBasis
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchCurveOrbit
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchCurvePhysical
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchCurveX
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchEquiv
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchExpProject
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchFamilyAt
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchFixed
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchGrid
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchGround
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchInclInj
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchLocal
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchLogBase
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchModel
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchNormalized
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchNormalizedAt
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchNormalizedShared
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchOrbitScale
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchOrientedShared
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchPeriods
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchPerm
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchPlaces
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchProjected
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchPsi
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchRatio
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchRatioCombine
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchRefBase
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchSelected
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchShared
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchSigma
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchSigmaExists
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchSigmaSource
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchSigmaTarget
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchTorBasis
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchTorPull
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchTorRows
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchUni
run_cmd Q484.Checker.auditModule `Q484.HeightFull.MarkedArchUniChart
