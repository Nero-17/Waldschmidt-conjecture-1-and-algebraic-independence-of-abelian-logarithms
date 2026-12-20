import Q484.Checker.Tools
import Q484.OneEquation.SampledExclusion
import Q484.OneEquation.SelectedCut
import Q484.OneEquation.SelectedWitness
import Q484.OneEquation.ShiftAt
import Q484.OneEquation.ShiftExclusion
import Q484.OneEquation.ShiftStopping
import Q484.OneEquation.TerminalExclusion
import Q484.OneEquation.TowerExclusion
import Q484.OnePlaceFull.Fixed
import Q484.OnePlaceFull.FixedLetters
import Q484.OnePlaceFull.FixedOperator
import Q484.OnePlaceFull.FixedStation
import Q484.OnePlaceFull.Grid
import Q484.OnePlaceFull.Joint
import Q484.OnePlaceFull.Letters
import Q484.OnePlaceFull.SingleFixed
import Q484.OnePlaceFull.SingleGrid
import Q484.OnePlaceFull.SingleSize
import Q484.OnePlaceFull.SingleWeighted
import Q484.OnePlaceFull.SingleWeightedGrid
import Q484.OnePlaceFull.Size
import Q484.OnePlaceFull.StationDegree
import Q484.OnePlaceFull.StationJoint
import Q484.OnePlaceFull.Weighted
import Q484.OnePlaceFull.WeightedLetters
import Q484.OnePlaceFull.WeightedOperator
import Q484.OnePlaceFull.WeightedStation
import Q484.Perimeter.Assemble
import Q484.Perimeter.Bijective
import Q484.Perimeter.Binary
import Q484.Perimeter.Canonical
import Q484.Perimeter.Conclusion
import Q484.Perimeter.DetPrice
import Q484.Perimeter.DetTerminal
import Q484.Perimeter.Embedding
import Q484.Perimeter.Expansion
import Q484.Perimeter.External
import Q484.Perimeter.FactorNetwork
import Q484.Perimeter.FlatLaw
import Q484.Perimeter.FlatPair
import Q484.Perimeter.FlatPositive
import Q484.Perimeter.Gather
import Q484.Perimeter.Gluing
import Q484.Perimeter.GridSharpPorts
import Q484.Perimeter.Insert
import Q484.Perimeter.Integration
import Q484.Perimeter.Monotone
import Q484.Perimeter.Normalize
import Q484.Perimeter.Planar
import Q484.Perimeter.Raw
import Q484.Perimeter.ReaderCompare
import Q484.Perimeter.Rewire
import Q484.Perimeter.Rhombus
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
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.OneEquation.SampledExclusion
run_cmd Q484.Checker.auditModule `Q484.OneEquation.SelectedCut
run_cmd Q484.Checker.auditModule `Q484.OneEquation.SelectedWitness
run_cmd Q484.Checker.auditModule `Q484.OneEquation.ShiftAt
run_cmd Q484.Checker.auditModule `Q484.OneEquation.ShiftExclusion
run_cmd Q484.Checker.auditModule `Q484.OneEquation.ShiftStopping
run_cmd Q484.Checker.auditModule `Q484.OneEquation.TerminalExclusion
run_cmd Q484.Checker.auditModule `Q484.OneEquation.TowerExclusion
run_cmd Q484.Checker.auditModule `Q484.OnePlaceFull.Fixed
run_cmd Q484.Checker.auditModule `Q484.OnePlaceFull.FixedLetters
run_cmd Q484.Checker.auditModule `Q484.OnePlaceFull.FixedOperator
run_cmd Q484.Checker.auditModule `Q484.OnePlaceFull.FixedStation
run_cmd Q484.Checker.auditModule `Q484.OnePlaceFull.Grid
run_cmd Q484.Checker.auditModule `Q484.OnePlaceFull.Joint
run_cmd Q484.Checker.auditModule `Q484.OnePlaceFull.Letters
run_cmd Q484.Checker.auditModule `Q484.OnePlaceFull.SingleFixed
run_cmd Q484.Checker.auditModule `Q484.OnePlaceFull.SingleGrid
run_cmd Q484.Checker.auditModule `Q484.OnePlaceFull.SingleSize
run_cmd Q484.Checker.auditModule `Q484.OnePlaceFull.SingleWeighted
run_cmd Q484.Checker.auditModule `Q484.OnePlaceFull.SingleWeightedGrid
run_cmd Q484.Checker.auditModule `Q484.OnePlaceFull.Size
run_cmd Q484.Checker.auditModule `Q484.OnePlaceFull.StationDegree
run_cmd Q484.Checker.auditModule `Q484.OnePlaceFull.StationJoint
run_cmd Q484.Checker.auditModule `Q484.OnePlaceFull.Weighted
run_cmd Q484.Checker.auditModule `Q484.OnePlaceFull.WeightedLetters
run_cmd Q484.Checker.auditModule `Q484.OnePlaceFull.WeightedOperator
run_cmd Q484.Checker.auditModule `Q484.OnePlaceFull.WeightedStation
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Assemble
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Bijective
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Binary
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Canonical
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Conclusion
run_cmd Q484.Checker.auditModule `Q484.Perimeter.DetPrice
run_cmd Q484.Checker.auditModule `Q484.Perimeter.DetTerminal
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Embedding
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Expansion
run_cmd Q484.Checker.auditModule `Q484.Perimeter.External
run_cmd Q484.Checker.auditModule `Q484.Perimeter.FactorNetwork
run_cmd Q484.Checker.auditModule `Q484.Perimeter.FlatLaw
run_cmd Q484.Checker.auditModule `Q484.Perimeter.FlatPair
run_cmd Q484.Checker.auditModule `Q484.Perimeter.FlatPositive
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Gather
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Gluing
run_cmd Q484.Checker.auditModule `Q484.Perimeter.GridSharpPorts
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Insert
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Integration
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Monotone
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Normalize
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Planar
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Raw
run_cmd Q484.Checker.auditModule `Q484.Perimeter.ReaderCompare
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Rewire
run_cmd Q484.Checker.auditModule `Q484.Perimeter.Rhombus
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
