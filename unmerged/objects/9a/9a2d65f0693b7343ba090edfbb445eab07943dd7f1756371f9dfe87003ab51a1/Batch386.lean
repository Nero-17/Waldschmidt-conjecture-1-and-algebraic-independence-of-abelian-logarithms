import Q484.Checker.Tools
import Q484.CompareFull.PrincipalDigits
import Q484.CompareFull.PrincipalDimension
import Q484.CompareFull.PrincipalGrid
import Q484.CompareFull.PrincipalInstall
import Q484.CompareFull.PrincipalMoving
import Q484.CompareFull.PrincipalNorm
import Q484.CompareFull.PrincipalOrbit
import Q484.CompareFull.PrincipalReady
import Q484.CompareFull.PrincipalRound
import Q484.CompareFull.PrincipalSize
import Q484.CompareFull.PrincipalTransport
import Q484.CompareFull.RawGrid
import Q484.CompareFull.RawMoving
import Q484.CompareFull.ReceiveDegree
import Q484.CompareFull.ReceiveGrid
import Q484.CompareFull.ReceiveJoint
import Q484.CompareFull.ReceiveLift
import Q484.CompareFull.ReceiveLiftScale
import Q484.CompareFull.ReceiveLogCard
import Q484.CompareFull.ReceivePlaces
import Q484.CompareFull.ReceiveScale
import Q484.CompareFull.ReceiveThreshold
import Q484.CompareFull.ReceiveWeight
import Q484.CompareFull.SingleBudget
import Q484.CompareFull.TensorGrid
import Q484.CompareFull.TestBudget
import Q484.CompareFull.WeightedExpandedGrid
import Q484.CompareFull.WeightedGrid
import Q484.CompareFull.WeightedImage
import Q484.CompareFull.WeightedPrincipalGrid
import Q484.Compression.PhysicalBoxDimensions
import Q484.Compression.PhysicalBoxPacking
import Q484.Compression.PhysicalJetBudget
import Q484.Compression.PhysicalRegisterSize
import Q484.Compression.PhysicalWordDimensions
import Q484.Criterion.ActualStationGoal
import Q484.Criterion.AlphabetGrid
import Q484.Criterion.ArithmeticGrid
import Q484.Criterion.BoundedJetRegisters
import Q484.Criterion.CoefficientObstruction
import Q484.Criterion.ColumnSplit
import Q484.Criterion.CorrectedObstruction
import Q484.Criterion.DiscCorrection
import Q484.Criterion.DiscDigitReceiving
import Q484.Criterion.DiscExtended
import Q484.Criterion.DiscFactorInputs
import Q484.Criterion.DiscRightFamily
import Q484.Criterion.DiscSampledLocal
import Q484.Criterion.DiscSampledPhysical
import Q484.Criterion.DiscTowerReceiving
import Q484.Criterion.DiscWordPrecision
import Q484.Criterion.FactorRate
import Q484.Criterion.GramExponent
import Q484.Criterion.JetRegisters
import Q484.Criterion.MarkedDiscFactors
import Q484.Criterion.OrbitRegisters
import Q484.Criterion.ReceivingActual
import Q484.Criterion.ReceivingGoal
import Q484.Criterion.ReceivingObstruction
import Q484.Criterion.ReceivingStationJet
import Q484.Criterion.RegisterModel
import Q484.Criterion.RegisterObstruction
import Q484.Criterion.RegisterSelection
import Q484.Criterion.SampledArithmeticGrid
import Q484.Criterion.SampledJetInputs
import Q484.Criterion.SampledRegisterGrid
import Q484.Criterion.ScalarObstruction
import Q484.Criterion.SelectedDiscAccept
import Q484.Criterion.SelectedDiscFactors
import Q484.Criterion.SelectedRegisters
import Q484.Criterion.StationObjective
import Q484.Criterion.TowerCoordinateBound
import Q484.Criterion.TowerPolynomialRegisters
import Q484.Criterion.TowerRegisters
import Q484.Criterion.WholeActualStationGoal
import Q484.Criterion.WholeArithmeticGrid
import Q484.Criterion.WholeReceivingActual
import Q484.Criterion.WholeReceivingGoal
import Q484.Criterion.WholeReceivingObstruction
import Q484.Criterion.WholeReceivingStationJet
import Q484.Criterion.WordLocal
import Q484.Crystal.ExceptionAndreFamily
import Q484.Crystal.ExceptionAndreN6
import Q484.Crystal.ExceptionCanonicalBounds
import Q484.Crystal.ExceptionCanonicalSupply
import Q484.Crystal.ExceptionDeuringArmsN6
import Q484.Crystal.ExceptionDeuringArrowsN6
import Q484.Crystal.ExceptionDeuringLiftN6
import Q484.Crystal.ExceptionDirectBounds
import Q484.Crystal.ExceptionGeometricBounds
import Q484.Crystal.ExceptionGeometricPeriodN6
import Q484.Crystal.ExceptionHodgeN6
import Q484.Crystal.ExceptionIsogN6
import Q484.Crystal.ExceptionIsogOriginN6
import Q484.Crystal.ExceptionMovingToReference
import Q484.Crystal.ExceptionNeroActualLine
import Q484.Crystal.ExceptionNeroAndreObstruction
import Q484.Crystal.ExceptionNeroBettiColumns
import Q484.Crystal.ExceptionNeroBettiHodge
import Q484.Crystal.ExceptionNeroCupArrowDet23
import Q484.Crystal.ExceptionNeroCupDegree23
import Q484.Crystal.ExceptionNeroCupFamily23
import Q484.Crystal.ExceptionNeroCupKernel23
import Q484.Crystal.ExceptionNeroCupLocal23
import Q484.Crystal.ExceptionNeroCupLocalRead23
import Q484.Crystal.ExceptionNeroCupMarkedDet23
import Q484.Crystal.ExceptionNeroCupPeriod23
import Q484.Crystal.ExceptionNeroCupQDet23
import Q484.Crystal.ExceptionNeroFirstArrowReverse
import Q484.Crystal.ExceptionNeroFirstBettiRotation
import Q484.Crystal.ExceptionNeroFirstBoth
import Q484.Crystal.ExceptionNeroFirstCMIndexRead
import Q484.Crystal.ExceptionNeroFirstCMRead
import Q484.Crystal.ExceptionNeroFirstCechProjection
import Q484.Crystal.ExceptionNeroFirstClearComm
import Q484.Crystal.ExceptionNeroFirstDataFromClosure23
import Q484.Crystal.ExceptionNeroFirstEndoTransport
import Q484.Crystal.ExceptionNeroFirstFixedWindows
import Q484.Crystal.ExceptionNeroFirstGeometricThree
import Q484.Crystal.ExceptionNeroFirstGrid
import Q484.Crystal.ExceptionNeroFirstIntegralPlaces
import Q484.Crystal.ExceptionNeroFirstKernelExcluded
import Q484.Crystal.ExceptionNeroFirstLiftIntrinsic
import Q484.Crystal.ExceptionNeroFirstLiftSquare
import Q484.Crystal.ExceptionNeroFirstManyAlgebraic
import Q484.Crystal.ExceptionNeroFirstManyAtThree
import Q484.Crystal.ExceptionNeroFirstManyAtThreeArea23
import Q484.Crystal.ExceptionNeroFirstManyAtThreeData
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.CompareFull.PrincipalDigits
run_cmd Q484.Checker.auditModule `Q484.CompareFull.PrincipalDimension
run_cmd Q484.Checker.auditModule `Q484.CompareFull.PrincipalGrid
run_cmd Q484.Checker.auditModule `Q484.CompareFull.PrincipalInstall
run_cmd Q484.Checker.auditModule `Q484.CompareFull.PrincipalMoving
run_cmd Q484.Checker.auditModule `Q484.CompareFull.PrincipalNorm
run_cmd Q484.Checker.auditModule `Q484.CompareFull.PrincipalOrbit
run_cmd Q484.Checker.auditModule `Q484.CompareFull.PrincipalReady
run_cmd Q484.Checker.auditModule `Q484.CompareFull.PrincipalRound
run_cmd Q484.Checker.auditModule `Q484.CompareFull.PrincipalSize
run_cmd Q484.Checker.auditModule `Q484.CompareFull.PrincipalTransport
run_cmd Q484.Checker.auditModule `Q484.CompareFull.RawGrid
run_cmd Q484.Checker.auditModule `Q484.CompareFull.RawMoving
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ReceiveDegree
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ReceiveGrid
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ReceiveJoint
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ReceiveLift
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ReceiveLiftScale
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ReceiveLogCard
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ReceivePlaces
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ReceiveScale
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ReceiveThreshold
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ReceiveWeight
run_cmd Q484.Checker.auditModule `Q484.CompareFull.SingleBudget
run_cmd Q484.Checker.auditModule `Q484.CompareFull.TensorGrid
run_cmd Q484.Checker.auditModule `Q484.CompareFull.TestBudget
run_cmd Q484.Checker.auditModule `Q484.CompareFull.WeightedExpandedGrid
run_cmd Q484.Checker.auditModule `Q484.CompareFull.WeightedGrid
run_cmd Q484.Checker.auditModule `Q484.CompareFull.WeightedImage
run_cmd Q484.Checker.auditModule `Q484.CompareFull.WeightedPrincipalGrid
run_cmd Q484.Checker.auditModule `Q484.Compression.PhysicalBoxDimensions
run_cmd Q484.Checker.auditModule `Q484.Compression.PhysicalBoxPacking
run_cmd Q484.Checker.auditModule `Q484.Compression.PhysicalJetBudget
run_cmd Q484.Checker.auditModule `Q484.Compression.PhysicalRegisterSize
run_cmd Q484.Checker.auditModule `Q484.Compression.PhysicalWordDimensions
run_cmd Q484.Checker.auditModule `Q484.Criterion.ActualStationGoal
run_cmd Q484.Checker.auditModule `Q484.Criterion.AlphabetGrid
run_cmd Q484.Checker.auditModule `Q484.Criterion.ArithmeticGrid
run_cmd Q484.Checker.auditModule `Q484.Criterion.BoundedJetRegisters
run_cmd Q484.Checker.auditModule `Q484.Criterion.CoefficientObstruction
run_cmd Q484.Checker.auditModule `Q484.Criterion.ColumnSplit
run_cmd Q484.Checker.auditModule `Q484.Criterion.CorrectedObstruction
run_cmd Q484.Checker.auditModule `Q484.Criterion.DiscCorrection
run_cmd Q484.Checker.auditModule `Q484.Criterion.DiscDigitReceiving
run_cmd Q484.Checker.auditModule `Q484.Criterion.DiscExtended
run_cmd Q484.Checker.auditModule `Q484.Criterion.DiscFactorInputs
run_cmd Q484.Checker.auditModule `Q484.Criterion.DiscRightFamily
run_cmd Q484.Checker.auditModule `Q484.Criterion.DiscSampledLocal
run_cmd Q484.Checker.auditModule `Q484.Criterion.DiscSampledPhysical
run_cmd Q484.Checker.auditModule `Q484.Criterion.DiscTowerReceiving
run_cmd Q484.Checker.auditModule `Q484.Criterion.DiscWordPrecision
run_cmd Q484.Checker.auditModule `Q484.Criterion.FactorRate
run_cmd Q484.Checker.auditModule `Q484.Criterion.GramExponent
run_cmd Q484.Checker.auditModule `Q484.Criterion.JetRegisters
run_cmd Q484.Checker.auditModule `Q484.Criterion.MarkedDiscFactors
run_cmd Q484.Checker.auditModule `Q484.Criterion.OrbitRegisters
run_cmd Q484.Checker.auditModule `Q484.Criterion.ReceivingActual
run_cmd Q484.Checker.auditModule `Q484.Criterion.ReceivingGoal
run_cmd Q484.Checker.auditModule `Q484.Criterion.ReceivingObstruction
run_cmd Q484.Checker.auditModule `Q484.Criterion.ReceivingStationJet
run_cmd Q484.Checker.auditModule `Q484.Criterion.RegisterModel
run_cmd Q484.Checker.auditModule `Q484.Criterion.RegisterObstruction
run_cmd Q484.Checker.auditModule `Q484.Criterion.RegisterSelection
run_cmd Q484.Checker.auditModule `Q484.Criterion.SampledArithmeticGrid
run_cmd Q484.Checker.auditModule `Q484.Criterion.SampledJetInputs
run_cmd Q484.Checker.auditModule `Q484.Criterion.SampledRegisterGrid
run_cmd Q484.Checker.auditModule `Q484.Criterion.ScalarObstruction
run_cmd Q484.Checker.auditModule `Q484.Criterion.SelectedDiscAccept
run_cmd Q484.Checker.auditModule `Q484.Criterion.SelectedDiscFactors
run_cmd Q484.Checker.auditModule `Q484.Criterion.SelectedRegisters
run_cmd Q484.Checker.auditModule `Q484.Criterion.StationObjective
run_cmd Q484.Checker.auditModule `Q484.Criterion.TowerCoordinateBound
run_cmd Q484.Checker.auditModule `Q484.Criterion.TowerPolynomialRegisters
run_cmd Q484.Checker.auditModule `Q484.Criterion.TowerRegisters
run_cmd Q484.Checker.auditModule `Q484.Criterion.WholeActualStationGoal
run_cmd Q484.Checker.auditModule `Q484.Criterion.WholeArithmeticGrid
run_cmd Q484.Checker.auditModule `Q484.Criterion.WholeReceivingActual
run_cmd Q484.Checker.auditModule `Q484.Criterion.WholeReceivingGoal
run_cmd Q484.Checker.auditModule `Q484.Criterion.WholeReceivingObstruction
run_cmd Q484.Checker.auditModule `Q484.Criterion.WholeReceivingStationJet
run_cmd Q484.Checker.auditModule `Q484.Criterion.WordLocal
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionAndreFamily
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionAndreN6
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionCanonicalBounds
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionCanonicalSupply
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionDeuringArmsN6
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionDeuringArrowsN6
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionDeuringLiftN6
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionDirectBounds
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionGeometricBounds
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionGeometricPeriodN6
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionHodgeN6
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionIsogN6
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionIsogOriginN6
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionMovingToReference
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroActualLine
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroAndreObstruction
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroBettiColumns
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroBettiHodge
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroCupArrowDet23
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroCupDegree23
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroCupFamily23
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroCupKernel23
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroCupLocal23
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroCupLocalRead23
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroCupMarkedDet23
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroCupPeriod23
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroCupQDet23
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroFirstArrowReverse
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroFirstBettiRotation
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroFirstBoth
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroFirstCMIndexRead
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroFirstCMRead
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroFirstCechProjection
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroFirstClearComm
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroFirstDataFromClosure23
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroFirstEndoTransport
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroFirstFixedWindows
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroFirstGeometricThree
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroFirstGrid
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroFirstIntegralPlaces
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroFirstKernelExcluded
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroFirstLiftIntrinsic
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroFirstLiftSquare
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroFirstManyAlgebraic
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroFirstManyAtThree
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroFirstManyAtThreeArea23
run_cmd Q484.Checker.auditModule `Q484.Crystal.ExceptionNeroFirstManyAtThreeData
