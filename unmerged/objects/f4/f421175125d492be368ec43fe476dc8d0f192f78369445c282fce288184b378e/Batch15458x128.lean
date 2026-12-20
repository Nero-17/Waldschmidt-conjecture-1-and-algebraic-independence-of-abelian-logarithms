import Q484.Checker.Tools
import Q484.MixedFull.ShearFin
import Q484.MixedFull.SignedModel
import Q484.MixedFull.SignedNode
import Q484.MixedFull.SignedNodeScale
import Q484.MixedFull.SignedRows
import Q484.MixedFull.SignedSample
import Q484.MixedFull.StdRoot
import Q484.MixedFull.TorusBeforeLift
import Q484.MixedFull.TorusGridArbitrary
import Q484.MixedFull.TorusGridGalois
import Q484.MixedFull.TorusGridValue
import Q484.MixedFull.TorusJet
import Q484.MixedFull.TorusJetEnvelope
import Q484.MixedFull.TorusJetJoint
import Q484.MixedFull.TorusJetPolynomial
import Q484.MixedFull.TorusJetWeight
import Q484.MixedFull.TorusJetWeightHeight
import Q484.MixedFull.TorusJetWeightLocal
import Q484.MixedFull.TorusMarkedJet
import Q484.MixedFull.TorusReindex
import Q484.MixedFull.TowerArchPower
import Q484.MixedFull.TowerArchPowerMixed
import Q484.MixedFull.TowerArithmeticBare
import Q484.MixedFull.TowerArithmeticEventually
import Q484.MixedFull.TowerArithmeticGeometry
import Q484.MixedFull.TowerArithmeticGood
import Q484.MixedFull.TowerArithmeticPolyEventually
import Q484.MixedFull.TowerArithmeticPolyGeometry
import Q484.MixedFull.TowerArithmeticPolySample
import Q484.MixedFull.TowerArithmeticRegular
import Q484.MixedFull.TowerArithmeticSample
import Q484.MixedFull.Translate
import Q484.MixedFull.TrimEnvelope
import Q484.MixedFull.TrimMatrixClear
import Q484.MixedFull.TrimMatrixClearJet
import Q484.MixedFull.TrimMatrixClearPoly
import Q484.MixedFull.TrimSample
import Q484.MixedFull.TrimTransport
import Q484.MixedFull.TrueColumnRows
import Q484.MixedFull.TrueFiniteDyadic
import Q484.MixedFull.TrueGridCosts
import Q484.MixedFull.TrueGridMeasured
import Q484.MixedFull.TrueGridReceiving
import Q484.MixedFull.TrueOtherRows
import Q484.MixedFull.TrueOtherScale
import Q484.MixedFull.TrueOtherTotal
import Q484.MixedFull.TrueProductBound
import Q484.MixedFull.TrueProductScaled
import Q484.MixedFull.TrueReceiveRows
import Q484.MixedFull.TrueReceiveScale
import Q484.MixedFull.TrueRegularProduct
import Q484.MixedFull.TrueRowConvolution
import Q484.MixedFull.TrueRowCosts
import Q484.MixedFull.TrueRowJoint
import Q484.MixedFull.TrueTorusCost
import Q484.MixedFull.TrueTorusJoint
import Q484.MixedFull.TrueTorusReg
import Q484.MixedFull.TrueTowerAtGood
import Q484.MixedFull.TrueTowerAtPlaces
import Q484.MixedFull.TrueTowerCosts
import Q484.MixedFull.TrueTowerExceptSample
import Q484.MixedFull.TrueTowerFiniteBare
import Q484.MixedFull.TrueTowerFiniteBranches
import Q484.MixedFull.TrueTowerFiniteBudget
import Q484.MixedFull.TrueTowerFixedSample
import Q484.MixedFull.TrueTowerJointSample
import Q484.MixedFull.TrueTowerMarkedBlock
import Q484.MixedFull.TrueTowerMeasured
import Q484.MixedFull.TrueTowerPolySample
import Q484.MixedFull.TrueTowerRows
import Q484.MixedFull.TrueTowerValues
import Q484.MixedFull.TrueVectorArch
import Q484.MixedFull.TrueVectorFinite
import Q484.MixedFull.TrueVectorFiniteCost
import Q484.MixedFull.TrueVectorHeight
import Q484.MixedFull.TrueVectorJoint
import Q484.MixedFull.TrueVectorScale
import Q484.MixedFull.TwoGrids
import Q484.MixedFull.WeightProductArch
import Q484.MixedFull.ZeroChart
import Q484.MixedFull.ZeroLGK
import Q484.MixedFull.ZeroReadout
import Q484.MixedFull.ZeroScaled
import Q484.MixedFull.ZeroSpecialization
import Q484.MixedFull.ZeroToric
import Q484.MixedFull.ZeroUniversal
import Q484.MixedJointNew
import Q484.MixedNormNew
import Q484.MixedSlots.Comparison
import Q484.MixedSlots.ConditionedMoving
import Q484.MixedSlots.ExactCut
import Q484.MixedSlots.ExactGaloisWitness
import Q484.MixedSlots.ExactOneEquation
import Q484.MixedSlots.ExactSpan
import Q484.MixedSlots.ExactWitness
import Q484.MixedSlots.ExpandedMoving
import Q484.MixedSlots.FirstPeriodBetaDegree
import Q484.MixedSlots.FirstPeriodBetaFinite
import Q484.MixedSlots.FirstPeriodBetaRational
import Q484.MixedSlots.FirstPeriodCubeSeparable
import Q484.MixedSlots.FirstPeriodEta
import Q484.MixedSlots.FirstPeriodEtaWp
import Q484.MixedSlots.FirstPeriodExpNeighborhood
import Q484.MixedSlots.FirstPeriodFiberTransfer
import Q484.MixedSlots.FirstPeriodGoodTransport
import Q484.MixedSlots.FirstPeriodIntegralFamily
import Q484.MixedSlots.FirstPeriodIntegralSpecialFamily
import Q484.MixedSlots.FirstPeriodKernelInput
import Q484.MixedSlots.FirstPeriodKernelKilled
import Q484.MixedSlots.FirstPeriodKernelLift
import Q484.MixedSlots.FirstPeriodKernelMarked
import Q484.MixedSlots.FirstPeriodKernelNative
import Q484.MixedSlots.FirstPeriodKernelResidue
import Q484.MixedSlots.FirstPeriodLocalOrder
import Q484.MixedSlots.FirstPeriodLocalSur
import Q484.MixedSlots.FirstPeriodMarkBridge
import Q484.MixedSlots.FirstPeriodMarkUnique
import Q484.MixedSlots.FirstPeriodMarkedFamily
import Q484.MixedSlots.FirstPeriodMarkedReduction
import Q484.MixedSlots.FirstPeriodOrderNotCube
import Q484.MixedSlots.FirstPeriodPointCard
import Q484.MixedSlots.FirstPeriodPointKernel
import Q484.MixedSlots.FirstPeriodPointNative
import Q484.MixedSlots.FirstPeriodPointOnto
import Q484.MixedSlots.FirstPeriodPointOrder
import Q484.MixedSlots.FirstPeriodPostCompat
import Q484.MixedSlots.FirstPeriodReductionFamily
import Q484.MixedSlots.FirstPeriodResidueGood
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ShearFin
run_cmd Q484.Checker.auditModule `Q484.MixedFull.SignedModel
run_cmd Q484.Checker.auditModule `Q484.MixedFull.SignedNode
run_cmd Q484.Checker.auditModule `Q484.MixedFull.SignedNodeScale
run_cmd Q484.Checker.auditModule `Q484.MixedFull.SignedRows
run_cmd Q484.Checker.auditModule `Q484.MixedFull.SignedSample
run_cmd Q484.Checker.auditModule `Q484.MixedFull.StdRoot
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TorusBeforeLift
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TorusGridArbitrary
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TorusGridGalois
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TorusGridValue
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TorusJet
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TorusJetEnvelope
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TorusJetJoint
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TorusJetPolynomial
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TorusJetWeight
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TorusJetWeightHeight
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TorusJetWeightLocal
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TorusMarkedJet
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TorusReindex
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TowerArchPower
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TowerArchPowerMixed
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TowerArithmeticBare
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TowerArithmeticEventually
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TowerArithmeticGeometry
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TowerArithmeticGood
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TowerArithmeticPolyEventually
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TowerArithmeticPolyGeometry
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TowerArithmeticPolySample
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TowerArithmeticRegular
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TowerArithmeticSample
run_cmd Q484.Checker.auditModule `Q484.MixedFull.Translate
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrimEnvelope
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrimMatrixClear
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrimMatrixClearJet
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrimMatrixClearPoly
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrimSample
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrimTransport
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueColumnRows
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueFiniteDyadic
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueGridCosts
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueGridMeasured
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueGridReceiving
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueOtherRows
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueOtherScale
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueOtherTotal
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueProductBound
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueProductScaled
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueReceiveRows
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueReceiveScale
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueRegularProduct
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueRowConvolution
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueRowCosts
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueRowJoint
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueTorusCost
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueTorusJoint
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueTorusReg
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueTowerAtGood
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueTowerAtPlaces
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueTowerCosts
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueTowerExceptSample
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueTowerFiniteBare
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueTowerFiniteBranches
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueTowerFiniteBudget
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueTowerFixedSample
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueTowerJointSample
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueTowerMarkedBlock
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueTowerMeasured
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueTowerPolySample
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueTowerRows
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueTowerValues
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueVectorArch
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueVectorFinite
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueVectorFiniteCost
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueVectorHeight
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueVectorJoint
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TrueVectorScale
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TwoGrids
run_cmd Q484.Checker.auditModule `Q484.MixedFull.WeightProductArch
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ZeroChart
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ZeroLGK
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ZeroReadout
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ZeroScaled
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ZeroSpecialization
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ZeroToric
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ZeroUniversal
run_cmd Q484.Checker.auditModule `Q484.MixedJointNew
run_cmd Q484.Checker.auditModule `Q484.MixedNormNew
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.Comparison
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ConditionedMoving
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ExactCut
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ExactGaloisWitness
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ExactOneEquation
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ExactSpan
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ExactWitness
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.ExpandedMoving
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodBetaDegree
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodBetaFinite
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodBetaRational
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodCubeSeparable
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodEta
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodEtaWp
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodExpNeighborhood
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodFiberTransfer
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodGoodTransport
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodIntegralFamily
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodIntegralSpecialFamily
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodKernelInput
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodKernelKilled
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodKernelLift
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodKernelMarked
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodKernelNative
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodKernelResidue
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodLocalOrder
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodLocalSur
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodMarkBridge
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodMarkUnique
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodMarkedFamily
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodMarkedReduction
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodOrderNotCube
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodPointCard
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodPointKernel
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodPointNative
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodPointOnto
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodPointOrder
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodPostCompat
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodReductionFamily
run_cmd Q484.Checker.auditModule `Q484.MixedSlots.FirstPeriodResidueGood
