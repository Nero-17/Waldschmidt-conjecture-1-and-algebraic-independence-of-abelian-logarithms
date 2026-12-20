import Q484.Checker.Tools
import Q484.Perimeter.ScalarCases
import Q484.Perimeter.ScalarTheorem
import Q484.Perimeter.SharedPrice
import Q484.Perimeter.Steiner
import Q484.Perimeter.Theorem
import Q484.Perimeter.Transport
import Q484.Perimeter.Tree
import Q484.Perimeter.TreeSites
import Q484.Perimeter.TriangleNetwork
import Q484.Perimeter.Uniform
import Q484.Perimeter.UniformGrid
import Q484.Perimeter.UniformLaw
import Q484.Perimeter.UniformSteiner
import Q484.Perimeter.Unpriced
import Q484.PositiveSection.LetterAccepted
import Q484.PositiveSection.LetterAcceptedOption
import Q484.PositiveSection.LetterAcceptedOptionRate
import Q484.PositiveSection.LetterFiniteBudget
import Q484.PositiveSection.LetterFiniteBudgetRate
import Q484.PositiveSection.LetterGoodArchAll
import Q484.PositiveSection.LetterGoodArchOne
import Q484.PositiveSection.LetterGoodArchPower
import Q484.PositiveSection.LetterGoodFiniteIdeal
import Q484.PositiveSection.LetterGoodFiniteJoint
import Q484.PositiveSection.LetterGoodFiniteRows
import Q484.PositiveSection.LetterGoodFiniteRowsRate
import Q484.PositiveSection.LetterGridDimensionPower
import Q484.PositiveSection.LetterGridFamily
import Q484.PositiveSection.LetterGridFamilyPower
import Q484.PositiveSection.LetterGridFamilyPowerRate
import Q484.PositiveSection.LetterGridRank
import Q484.PositiveSection.LetterGridWords
import Q484.PositiveSection.LetterGridWordsPower
import Q484.PositiveSection.LetterGridWordsPowerRate
import Q484.PositiveSection.LetterMixInstalled
import Q484.PositiveSection.LetterPassiveBoth
import Q484.PositiveSection.LetterPassiveCard
import Q484.PositiveSection.LetterPassiveInstalled
import Q484.PositiveSection.LetterPassiveLeft
import Q484.PositiveSection.LetterPassiveProduct
import Q484.PositiveSection.LetterPassiveRight
import Q484.PositiveSection.LetterPassiveScale
import Q484.PositiveSection.LetterPhysicalInstalled
import Q484.PositiveSection.LetterRates
import Q484.PositiveSection.LetterSampled
import Q484.PositiveSection.LetterSampledOption
import Q484.PositiveSection.LetterSampledOptionRate
import Q484.PositiveSection.LetterSampledRate
import Q484.PositiveSection.LetterScaledWords
import Q484.PositiveSection.LetterScaledWordsPower
import Q484.PositiveSection.LetterScaledWordsPowerRate
import Q484.PositiveSection.LetterWords
import Q484.PositiveSection.MovingFamilyJoint
import Q484.PositiveSection.MovingFamilyMass
import Q484.PositiveSection.MovingPaperCard
import Q484.PositiveSection.MovingPaperFull
import Q484.PositiveSection.MovingPaperWord
import Q484.PositiveSection.MovingWordFamily
import Q484.PositiveSection.MovingWordInputs
import Q484.PositiveSection.MovingWordScale
import Q484.PositiveSection.RegisterDimensionWords
import Q484.PositiveSection.RegisterPhysical
import Q484.PositiveSection.RegisterPhysicalCore
import Q484.PositiveSection.RegisterPhysicalData
import Q484.PositiveSection.RegisterPhysicalDirect
import Q484.PositiveSection.RegisterPhysicalInput
import Q484.PositiveSection.RegisterPhysicalResult
import Q484.PositiveSection.RegisterPhysicalShift
import Q484.PositiveSection.RegisterPhysicalStage
import Q484.PositiveSection.RegisterPhysicalStageOf
import Q484.PositiveSection.RegisterPhysicalWordData
import Q484.PositiveSection.RegisterPhysicalWords
import Q484.PositiveSection.VariablePhysical
import Q484.PositiveSection.ZeroArchCap
import Q484.PositiveSection.ZeroArchSelection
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
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.Perimeter.ScalarCases
run_cmd Q484.Checker.auditModule `Q484.Perimeter.ScalarTheorem
run_cmd Q484.Checker.auditModule `Q484.Perimeter.SharedPrice
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Steiner
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Theorem
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Transport
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Tree
run_cmd Q484.Checker.auditModule `Q484.Perimeter.TreeSites
run_cmd Q484.Checker.auditModule `Q484.Perimeter.TriangleNetwork
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Uniform
run_cmd Q484.Checker.auditModule `Q484.Perimeter.UniformGrid
run_cmd Q484.Checker.auditModule `Q484.Perimeter.UniformLaw
run_cmd Q484.Checker.auditModule `Q484.Perimeter.UniformSteiner
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Unpriced
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterAccepted
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterAcceptedOption
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterAcceptedOptionRate
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterFiniteBudget
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterFiniteBudgetRate
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodArchAll
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodArchOne
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodArchPower
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodFiniteIdeal
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodFiniteJoint
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodFiniteRows
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGoodFiniteRowsRate
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGridDimensionPower
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGridFamily
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGridFamilyPower
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGridFamilyPowerRate
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGridRank
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGridWords
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGridWordsPower
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterGridWordsPowerRate
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterMixInstalled
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterPassiveBoth
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterPassiveCard
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterPassiveInstalled
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterPassiveLeft
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterPassiveProduct
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterPassiveRight
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterPassiveScale
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterPhysicalInstalled
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterRates
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterSampled
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterSampledOption
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterSampledOptionRate
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterSampledRate
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterScaledWords
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterScaledWordsPower
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterScaledWordsPowerRate
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.LetterWords
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingFamilyJoint
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingFamilyMass
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingPaperCard
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingPaperFull
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingPaperWord
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingWordFamily
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingWordInputs
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.MovingWordScale
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterDimensionWords
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysical
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalCore
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalData
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalDirect
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalInput
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalResult
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalShift
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalStage
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalStageOf
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalWordData
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.RegisterPhysicalWords
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.VariablePhysical
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroArchCap
run_cmd Q484.Checker.auditModule `Q484.PositiveSection.ZeroArchSelection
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
