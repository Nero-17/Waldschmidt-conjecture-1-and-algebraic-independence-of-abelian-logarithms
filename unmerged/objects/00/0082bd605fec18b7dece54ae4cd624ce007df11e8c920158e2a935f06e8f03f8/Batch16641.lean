import Q484.Checker.Tools
import Q484.Perimeter.Zero
import Q484.PositiveSection.Affine
import Q484.PositiveSection.Algebraic
import Q484.PositiveSection.Approximate
import Q484.PositiveSection.Atlas
import Q484.PositiveSection.Bounded
import Q484.PositiveSection.BoundedAtlas
import Q484.PositiveSection.Canonical
import Q484.PositiveSection.Character
import Q484.PositiveSection.Compact
import Q484.PositiveSection.Cover
import Q484.PositiveSection.Cutoff
import Q484.PositiveSection.Extension
import Q484.PositiveSection.FW
import Q484.PositiveSection.FWPolynomial
import Q484.PositiveSection.FWProduct
import Q484.PositiveSection.Fixed
import Q484.PositiveSection.Growth
import Q484.PositiveSection.Holomorphic
import Q484.PositiveSection.Joint
import Q484.PositiveSection.LetterAbsorb
import Q484.PositiveSection.LetterAccepted
import Q484.PositiveSection.LetterAcceptedOption
import Q484.PositiveSection.LetterAcceptedOptionRate
import Q484.PositiveSection.LetterBallBudget
import Q484.PositiveSection.LetterBits
import Q484.PositiveSection.LetterBitsUpper
import Q484.PositiveSection.LetterBzero
import Q484.PositiveSection.LetterCostBound
import Q484.PositiveSection.LetterCostEnlarge
import Q484.PositiveSection.LetterCostSmooth
import Q484.PositiveSection.LetterDirection
import Q484.PositiveSection.LetterDisc
import Q484.PositiveSection.LetterDominates
import Q484.PositiveSection.LetterError
import Q484.PositiveSection.LetterFamily
import Q484.PositiveSection.LetterFiniteBudget
import Q484.PositiveSection.LetterFiniteBudgetRate
import Q484.PositiveSection.LetterFrequency
import Q484.PositiveSection.LetterGeom
import Q484.PositiveSection.LetterGoodArch
import Q484.PositiveSection.LetterGoodArchAll
import Q484.PositiveSection.LetterGoodArchCost
import Q484.PositiveSection.LetterGoodArchFamily
import Q484.PositiveSection.LetterGoodArchOne
import Q484.PositiveSection.LetterGoodArchPlaces
import Q484.PositiveSection.LetterGoodArchPower
import Q484.PositiveSection.LetterGoodArchPowerFamily
import Q484.PositiveSection.LetterGoodArchPowerSmooth
import Q484.PositiveSection.LetterGoodArchSingle
import Q484.PositiveSection.LetterGoodArchSmooth
import Q484.PositiveSection.LetterGoodArchUniform
import Q484.PositiveSection.LetterGoodFinite
import Q484.PositiveSection.LetterGoodFiniteDen
import Q484.PositiveSection.LetterGoodFiniteIdeal
import Q484.PositiveSection.LetterGoodFiniteJoint
import Q484.PositiveSection.LetterGoodFiniteLog
import Q484.PositiveSection.LetterGoodFiniteOther
import Q484.PositiveSection.LetterGoodFiniteRatio
import Q484.PositiveSection.LetterGoodFiniteRow
import Q484.PositiveSection.LetterGoodFiniteRows
import Q484.PositiveSection.LetterGoodFiniteRowsRate
import Q484.PositiveSection.LetterGoodFiniteScale
import Q484.PositiveSection.LetterGridDimension
import Q484.PositiveSection.LetterGridDimensionPower
import Q484.PositiveSection.LetterGridFamily
import Q484.PositiveSection.LetterGridFamilyPower
import Q484.PositiveSection.LetterGridFamilyPowerRate
import Q484.PositiveSection.LetterGridRank
import Q484.PositiveSection.LetterGridWords
import Q484.PositiveSection.LetterGridWordsPower
import Q484.PositiveSection.LetterGridWordsPowerRate
import Q484.PositiveSection.LetterIdealMask
import Q484.PositiveSection.LetterIdealSize
import Q484.PositiveSection.LetterIdealSizeFamily
import Q484.PositiveSection.LetterIdealSizeTensor
import Q484.PositiveSection.LetterIncidenceScale
import Q484.PositiveSection.LetterJetPower
import Q484.PositiveSection.LetterLocalCost
import Q484.PositiveSection.LetterLog
import Q484.PositiveSection.LetterMask
import Q484.PositiveSection.LetterMaskBudget
import Q484.PositiveSection.LetterMaskDenBudget
import Q484.PositiveSection.LetterMaskIdeal
import Q484.PositiveSection.LetterMixAny
import Q484.PositiveSection.LetterMixBlocks
import Q484.PositiveSection.LetterMixBudget
import Q484.PositiveSection.LetterMixDen
import Q484.PositiveSection.LetterMixEntries
import Q484.PositiveSection.LetterMixInstalled
import Q484.PositiveSection.LetterMixWords
import Q484.PositiveSection.LetterOtherCost
import Q484.PositiveSection.LetterPassiveAbsorb
import Q484.PositiveSection.LetterPassiveBoth
import Q484.PositiveSection.LetterPassiveBudget
import Q484.PositiveSection.LetterPassiveCard
import Q484.PositiveSection.LetterPassiveInstalled
import Q484.PositiveSection.LetterPassiveLeft
import Q484.PositiveSection.LetterPassiveProduct
import Q484.PositiveSection.LetterPassiveRight
import Q484.PositiveSection.LetterPassiveScale
import Q484.PositiveSection.LetterPhysicalInstalled
import Q484.PositiveSection.LetterPowers
import Q484.PositiveSection.LetterRates
import Q484.PositiveSection.LetterReindex
import Q484.PositiveSection.LetterReindexOption
import Q484.PositiveSection.LetterSampled
import Q484.PositiveSection.LetterSampledOption
import Q484.PositiveSection.LetterSampledOptionRate
import Q484.PositiveSection.LetterSampledRate
import Q484.PositiveSection.LetterScale
import Q484.PositiveSection.LetterScaleFacts
import Q484.PositiveSection.LetterScaleFactsPower
import Q484.PositiveSection.LetterScaledWords
import Q484.PositiveSection.LetterScaledWordsPower
import Q484.PositiveSection.LetterScaledWordsPowerRate
import Q484.PositiveSection.LetterSize
import Q484.PositiveSection.LetterTensorBudget
import Q484.PositiveSection.LetterTensorDecay
import Q484.PositiveSection.LetterTensorDen
import Q484.PositiveSection.LetterTensorEntries
import Q484.PositiveSection.LetterTensorError
import Q484.PositiveSection.LetterTensorLift
import Q484.PositiveSection.LetterTensorMul
import Q484.PositiveSection.LetterTensorOne
import Q484.PositiveSection.LetterTensorRank
import Q484.PositiveSection.LetterTensorRankBudget
import Q484.PositiveSection.LetterTensorUniform
import Q484.PositiveSection.LetterTensorWords
import Q484.PositiveSection.LetterTerminal
import Q484.PositiveSection.LetterTerminalPower
import Q484.PositiveSection.LetterThreshold
import Q484.PositiveSection.LetterWindow
import Q484.PositiveSection.LetterWindowPower
import Q484.PositiveSection.LetterWordFinite
import Q484.PositiveSection.LetterWords
import Q484.PositiveSection.Lift
import Q484.PositiveSection.LocalSection
import Q484.PositiveSection.Maximal
import Q484.PositiveSection.MovingBlocksBounds
import Q484.PositiveSection.MovingColumn
import Q484.PositiveSection.MovingDenScale
import Q484.PositiveSection.MovingDirection
import Q484.PositiveSection.MovingFamilyJoint
import Q484.PositiveSection.MovingFamilyMass
import Q484.PositiveSection.MovingFourierDen
import Q484.PositiveSection.MovingHeightScale
import Q484.PositiveSection.MovingJetBounds
import Q484.PositiveSection.MovingJointIdeal
import Q484.PositiveSection.MovingMScale
import Q484.PositiveSection.MovingMaskCorr
import Q484.PositiveSection.MovingMaskJoint
import Q484.PositiveSection.MovingMassScale
import Q484.PositiveSection.MovingMergeScale
import Q484.PositiveSection.MovingNode
import Q484.PositiveSection.MovingOperator
import Q484.PositiveSection.MovingPaperBox
import Q484.PositiveSection.MovingPaperCard
import Q484.PositiveSection.MovingPaperFull
import Q484.PositiveSection.MovingPaperSize
import Q484.PositiveSection.MovingPaperWord
import Q484.PositiveSection.MovingSeriesDen
import Q484.PositiveSection.MovingSeriesDenSum
import Q484.PositiveSection.MovingSeriesNorm
import Q484.PositiveSection.MovingTarget
import Q484.PositiveSection.MovingWordFamily
import Q484.PositiveSection.MovingWordInputs
import Q484.PositiveSection.MovingWordScale
import Q484.PositiveSection.Period
import Q484.PositiveSection.Polynomial
import Q484.PositiveSection.ProductChart
import Q484.PositiveSection.ProductDegree
import Q484.PositiveSection.ProductError
import Q484.PositiveSection.Projective
import Q484.PositiveSection.ProjectiveGrid
import Q484.PositiveSection.ProjectiveInputs
import Q484.PositiveSection.RegisterDimensionWords
import Q484.PositiveSection.RegisterPhysical
import Q484.PositiveSection.RegisterPhysicalBound
import Q484.PositiveSection.RegisterPhysicalConstants
import Q484.PositiveSection.RegisterPhysicalCore
import Q484.PositiveSection.RegisterPhysicalData
import Q484.PositiveSection.RegisterPhysicalDirect
import Q484.PositiveSection.RegisterPhysicalInput
import Q484.PositiveSection.RegisterPhysicalRaise
import Q484.PositiveSection.RegisterPhysicalResult
import Q484.PositiveSection.RegisterPhysicalShift
import Q484.PositiveSection.RegisterPhysicalStage
import Q484.PositiveSection.RegisterPhysicalStageOf
import Q484.PositiveSection.RegisterPhysicalWordData
import Q484.PositiveSection.RegisterPhysicalWords
import Q484.PositiveSection.SectionAnalytic
import Q484.PositiveSection.Tensor
import Q484.PositiveSection.Trace
import Q484.PositiveSection.Transition
import Q484.PositiveSection.Translated
import Q484.PositiveSection.Transport
import Q484.PositiveSection.Uniform
import Q484.PositiveSection.Unit
import Q484.PositiveSection.VariablePhysical
import Q484.PositiveSection.VariableRank
import Q484.PositiveSection.VariableRound
import Q484.PositiveSection.ZeroArch
import Q484.PositiveSection.ZeroArchCap
import Q484.PositiveSection.ZeroArchSelection
import Q484.PositiveSection.ZeroChartData
import Q484.PositiveSection.ZeroCount
import Q484.PositiveSection.ZeroCountSelection
import Q484.PositiveSection.ZeroDeriv
import Q484.PositiveSection.ZeroDerivCoord
import Q484.PositiveSection.ZeroDiscArch
import Q484.PositiveSection.ZeroDiscBad
import Q484.PositiveSection.ZeroDiscCost
import Q484.PositiveSection.ZeroDiscEval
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
import Q484.PositiveSection.ZeroJetBaseChange
import Q484.PositiveSection.ZeroJetConvShift
import Q484.PositiveSection.ZeroJetConvolution
import Q484.PositiveSection.ZeroJetDerivative
import Q484.PositiveSection.ZeroJetEval
import Q484.PositiveSection.ZeroJetFlow
import Q484.PositiveSection.ZeroJetFlowArch
import Q484.PositiveSection.ZeroJetRing
import Q484.PositiveSection.ZeroJetStep
import Q484.PositiveSection.ZeroJointEval
import Q484.PositiveSection.ZeroOtherCoordJet
import Q484.PositiveSection.ZeroOtherDiscWeight
import Q484.PositiveSection.ZeroOtherGridJet
import Q484.PositiveSection.ZeroOtherInflate
import Q484.PositiveSection.ZeroOtherSample
import Q484.PositiveSection.ZeroOtherShiftData
import Q484.PositiveSection.ZeroOtherWBounds
import Q484.PositiveSection.ZeroQBounds
import Q484.PositiveSection.ZeroQEnvelope
import Q484.PositiveSection.ZeroQUniform
import Q484.PositiveSection.ZeroReceiveRates
import Q484.PositiveSection.ZeroReceiveRows
import Q484.PositiveSection.ZeroReceiveRowsTower
import Q484.PositiveSection.ZeroSelectedFactors
import Q484.PositiveSection.ZeroSelectedFactorsAccept
import Q484.PositiveSection.ZeroSelectedFactorsMax
import Q484.PositiveSection.ZeroSelectedFactorsRates
import Q484.PositiveSection.ZeroShiftedBounds
import Q484.PositiveSection.ZeroShiftedBudget
import Q484.PositiveSection.ZeroShiftedCut
import Q484.PositiveSection.ZeroSpecialize
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Zero
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Affine
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Algebraic
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Approximate
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Atlas
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Bounded
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.BoundedAtlas
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Canonical
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Character
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Compact
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Cover
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Cutoff
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Extension
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.FW
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.FWPolynomial
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.FWProduct
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Fixed
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Growth
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Holomorphic
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Joint
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterAbsorb
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterAccepted
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterAcceptedOption
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterAcceptedOptionRate
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterBallBudget
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterBits
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterBitsUpper
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterBzero
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterCostBound
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterCostEnlarge
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterCostSmooth
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterDirection
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterDisc
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterDominates
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterError
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterFamily
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterFiniteBudget
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterFiniteBudgetRate
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterFrequency
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGeom
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodArch
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodArchAll
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodArchCost
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodArchFamily
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodArchOne
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodArchPlaces
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodArchPower
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodArchPowerFamily
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodArchPowerSmooth
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodArchSingle
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodArchSmooth
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodArchUniform
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodFinite
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodFiniteDen
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodFiniteIdeal
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodFiniteJoint
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodFiniteLog
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodFiniteOther
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodFiniteRatio
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodFiniteRow
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodFiniteRows
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodFiniteRowsRate
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodFiniteScale
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGridDimension
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGridDimensionPower
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGridFamily
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGridFamilyPower
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGridFamilyPowerRate
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGridRank
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGridWords
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGridWordsPower
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGridWordsPowerRate
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterIdealMask
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterIdealSize
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterIdealSizeFamily
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterIdealSizeTensor
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterIncidenceScale
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterJetPower
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterLocalCost
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterLog
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterMask
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterMaskBudget
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterMaskDenBudget
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterMaskIdeal
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterMixAny
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterMixBlocks
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterMixBudget
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterMixDen
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterMixEntries
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterMixInstalled
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterMixWords
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterOtherCost
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterPassiveAbsorb
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterPassiveBoth
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterPassiveBudget
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterPassiveCard
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterPassiveInstalled
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterPassiveLeft
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterPassiveProduct
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterPassiveRight
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterPassiveScale
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterPhysicalInstalled
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterPowers
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterRates
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterReindex
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterReindexOption
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterSampled
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterSampledOption
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterSampledOptionRate
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterSampledRate
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterScale
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterScaleFacts
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterScaleFactsPower
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterScaledWords
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterScaledWordsPower
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterScaledWordsPowerRate
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterSize
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterTensorBudget
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterTensorDecay
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterTensorDen
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterTensorEntries
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterTensorError
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterTensorLift
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterTensorMul
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterTensorOne
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterTensorRank
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterTensorRankBudget
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterTensorUniform
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterTensorWords
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterTerminal
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterTerminalPower
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterThreshold
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterWindow
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterWindowPower
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterWordFinite
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterWords
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Lift
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LocalSection
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Maximal
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingBlocksBounds
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingColumn
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingDenScale
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingDirection
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingFamilyJoint
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingFamilyMass
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingFourierDen
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingHeightScale
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingJetBounds
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingJointIdeal
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingMScale
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingMaskCorr
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingMaskJoint
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingMassScale
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingMergeScale
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingNode
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingOperator
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingPaperBox
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingPaperCard
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingPaperFull
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingPaperSize
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingPaperWord
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingSeriesDen
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingSeriesDenSum
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingSeriesNorm
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingTarget
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingWordFamily
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingWordInputs
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingWordScale
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Period
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Polynomial
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ProductChart
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ProductDegree
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ProductError
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Projective
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ProjectiveGrid
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ProjectiveInputs
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterDimensionWords
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysical
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalBound
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalConstants
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalCore
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalData
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalDirect
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalInput
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalRaise
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalResult
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalShift
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalStage
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalStageOf
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalWordData
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalWords
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.SectionAnalytic
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Tensor
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Trace
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Transition
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Translated
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Transport
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Uniform
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.Unit
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.VariablePhysical
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.VariableRank
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.VariableRound
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroArch
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroArchCap
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroArchSelection
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroChartData
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroCount
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroCountSelection
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroDeriv
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroDerivCoord
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroDiscArch
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroDiscBad
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroDiscCost
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroDiscEval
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
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroJetBaseChange
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroJetConvShift
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroJetConvolution
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroJetDerivative
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroJetEval
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroJetFlow
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroJetFlowArch
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroJetRing
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroJetStep
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroJointEval
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroOtherCoordJet
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroOtherDiscWeight
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroOtherGridJet
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroOtherInflate
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroOtherSample
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroOtherShiftData
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroOtherWBounds
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroQBounds
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroQEnvelope
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroQUniform
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroReceiveRates
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroReceiveRows
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroReceiveRowsTower
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroSelectedFactors
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroSelectedFactorsAccept
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroSelectedFactorsMax
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroSelectedFactorsRates
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroShiftedBounds
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroShiftedBudget
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroShiftedCut
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroSpecialize
