import Q484.Checker.Tools
import Q484.Local.TowerDerivative
import Q484.Local.TowerLetterBounds
import Q484.Local.TowerNorm
import Q484.Local.TowerPolynomialBits
import Q484.Local.TowerReceivingFamily
import Q484.Local.TowerRowSets
import Q484.Local.TowerValues
import Q484.Local.ZeroGridPolynomial
import Q484.Local.ZeroGridUniform
import Q484.Main.AffineRanks
import Q484.Main.ArbitraryRegisterLetters
import Q484.Main.ArithmeticDisk
import Q484.Main.ArithmeticJetDisk
import Q484.Main.ArithmeticSelection
import Q484.Main.ArithmeticTower
import Q484.Main.ArithmeticTowers
import Q484.Main.BoundedPhysical
import Q484.Main.BoundedPolynomial
import Q484.Main.BoundedPolynomialRate
import Q484.Main.ChartLetters
import Q484.Main.ChartLettersBound
import Q484.Main.ChartMark
import Q484.Main.ChartPeriods
import Q484.Main.ChosenGrid
import Q484.Main.CorrectedWordExclusion
import Q484.Main.CurveApplicationAudit
import Q484.Main.DivisionStability
import Q484.Main.EveryBasis
import Q484.Main.ExtensionRanks
import Q484.Main.FixedMarkedSelection
import Q484.Main.GeneratorMark
import Q484.Main.GridLetters
import Q484.Main.GridLettersPolynomial
import Q484.Main.GridLettersPolynomialRate
import Q484.Main.GridLettersPower
import Q484.Main.GridSelection
import Q484.Main.IntroFour
import Q484.Main.IntroKernel
import Q484.Main.JetArithmeticExclusion
import Q484.Main.JetControl
import Q484.Main.JetCorrBudget
import Q484.Main.JetDiscBounds
import Q484.Main.JetDiscExclusion
import Q484.Main.JetDiscLetter
import Q484.Main.JetDiscMultiplicative
import Q484.Main.JetInstalledExclusion
import Q484.Main.JetMovingExclusion
import Q484.Main.JetNodeExclusion
import Q484.Main.JetReceivingExclusion
import Q484.Main.JetSlotCost
import Q484.Main.JetSpectralPlane
import Q484.Main.JetTowerExclusion
import Q484.Main.JetWordExclusion
import Q484.Main.LetterGridPolynomial
import Q484.Main.LetterGridPolynomialRate
import Q484.Main.LevelCharacters
import Q484.Main.LevelCharactersBound
import Q484.Main.MarkedStability
import Q484.Main.MarkedTower
import Q484.Main.MarkedTowerBound
import Q484.Main.MixedTowerAudit
import Q484.Main.NamedChart
import Q484.Main.NoArithmeticTowers
import Q484.Main.NodeAndLiftAudit
import Q484.Main.Obstruction
import Q484.Main.ObstructionArithmetic
import Q484.Main.ObstructionGrid
import Q484.Main.ObstructionNamed
import Q484.Main.ObstructionSampled
import Q484.Main.ObstructionSampledBound
import Q484.Main.ObstructionTower
import Q484.Main.OneEquationAudit
import Q484.Main.PhysicalLetters
import Q484.Main.PhysicalPolynomial
import Q484.Main.PhysicalPolynomialRate
import Q484.Main.PhysicalWordExclusion
import Q484.Main.PhysicalWordGoal
import Q484.Main.PhysicalWordNumeric
import Q484.Main.PhysicalWordObstruction
import Q484.Main.PolynomialRow
import Q484.Main.PolynomialWitness
import Q484.Main.ProjectiveArithmetic
import Q484.Main.ProjectiveRegistered
import Q484.Main.ProjectiveTower
import Q484.Main.ProjectiveTowerBound
import Q484.Main.RankCurveAudit
import Q484.Main.RationalRanks
import Q484.Main.ReceivingChart
import Q484.Main.ReceivingSelection
import Q484.Main.RegisterBoxStage
import Q484.Main.RegisterBoxStageRate
import Q484.Main.RegisterBoxes
import Q484.Main.RegisterEvent
import Q484.Main.RegisterFourTests
import Q484.Main.RegisterLetters
import Q484.Main.RegisterPolynomial
import Q484.Main.RegisterPolynomialRate
import Q484.Main.RegisterProbability
import Q484.Main.RegisterSelected
import Q484.Main.RegisterWitness
import Q484.Main.RegisterWitnessRate
import Q484.Main.RegisteredTower
import Q484.Main.RetainedPolynomial
import Q484.Main.SampledModel
import Q484.Main.SampledModelBound
import Q484.Main.SampledSelection
import Q484.Main.SampledSelectionBound
import Q484.Main.SampledTower
import Q484.Main.SampledTowerBound
import Q484.Main.SampledTubeChart
import Q484.Main.SampledWordExclusion
import Q484.Main.SampledWordNumeric
import Q484.Main.SamplingData
import Q484.Main.SamplingDataBound
import Q484.Main.SectionOne
import Q484.Main.SelectedAction
import Q484.Main.SelectedGrowth
import Q484.Main.SeparatedMark
import Q484.Main.SimultaneousGrid
import Q484.Main.SimultaneousPlaces
import Q484.Main.SimultaneousShifts
import Q484.Main.SplittingAudit
import Q484.Main.ThreeFourBoth23
import Q484.Main.ThreeFourDen23
import Q484.Main.ThreeFourMarked23
import Q484.Main.ThreeFourN7
import Q484.Main.ThreeFourN7Paper
import Q484.Main.ThreeFourN7Stage
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.Local.TowerDerivative
run_cmd Q484.Checker.auditModule `Q484.Local.TowerLetterBounds
run_cmd Q484.Checker.auditModule `Q484.Local.TowerNorm
run_cmd Q484.Checker.auditModule `Q484.Local.TowerPolynomialBits
run_cmd Q484.Checker.auditModule `Q484.Local.TowerReceivingFamily
run_cmd Q484.Checker.auditModule `Q484.Local.TowerRowSets
run_cmd Q484.Checker.auditModule `Q484.Local.TowerValues
run_cmd Q484.Checker.auditModule `Q484.Local.ZeroGridPolynomial
run_cmd Q484.Checker.auditModule `Q484.Local.ZeroGridUniform
run_cmd Q484.Checker.auditModule `Q484.Main.AffineRanks
run_cmd Q484.Checker.auditModule `Q484.Main.ArbitraryRegisterLetters
run_cmd Q484.Checker.auditModule `Q484.Main.ArithmeticDisk
run_cmd Q484.Checker.auditModule `Q484.Main.ArithmeticJetDisk
run_cmd Q484.Checker.auditModule `Q484.Main.ArithmeticSelection
run_cmd Q484.Checker.auditModule `Q484.Main.ArithmeticTower
run_cmd Q484.Checker.auditModule `Q484.Main.ArithmeticTowers
run_cmd Q484.Checker.auditModule `Q484.Main.BoundedPhysical
run_cmd Q484.Checker.auditModule `Q484.Main.BoundedPolynomial
run_cmd Q484.Checker.auditModule `Q484.Main.BoundedPolynomialRate
run_cmd Q484.Checker.auditModule `Q484.Main.ChartLetters
run_cmd Q484.Checker.auditModule `Q484.Main.ChartLettersBound
run_cmd Q484.Checker.auditModule `Q484.Main.ChartMark
run_cmd Q484.Checker.auditModule `Q484.Main.ChartPeriods
run_cmd Q484.Checker.auditModule `Q484.Main.ChosenGrid
run_cmd Q484.Checker.auditModule `Q484.Main.CorrectedWordExclusion
run_cmd Q484.Checker.auditModule `Q484.Main.CurveApplicationAudit
run_cmd Q484.Checker.auditModule `Q484.Main.DivisionStability
run_cmd Q484.Checker.auditModule `Q484.Main.EveryBasis
run_cmd Q484.Checker.auditModule `Q484.Main.ExtensionRanks
run_cmd Q484.Checker.auditModule `Q484.Main.FixedMarkedSelection
run_cmd Q484.Checker.auditModule `Q484.Main.GeneratorMark
run_cmd Q484.Checker.auditModule `Q484.Main.GridLetters
run_cmd Q484.Checker.auditModule `Q484.Main.GridLettersPolynomial
run_cmd Q484.Checker.auditModule `Q484.Main.GridLettersPolynomialRate
run_cmd Q484.Checker.auditModule `Q484.Main.GridLettersPower
run_cmd Q484.Checker.auditModule `Q484.Main.GridSelection
run_cmd Q484.Checker.auditModule `Q484.Main.IntroFour
run_cmd Q484.Checker.auditModule `Q484.Main.IntroKernel
run_cmd Q484.Checker.auditModule `Q484.Main.JetArithmeticExclusion
run_cmd Q484.Checker.auditModule `Q484.Main.JetControl
run_cmd Q484.Checker.auditModule `Q484.Main.JetCorrBudget
run_cmd Q484.Checker.auditModule `Q484.Main.JetDiscBounds
run_cmd Q484.Checker.auditModule `Q484.Main.JetDiscExclusion
run_cmd Q484.Checker.auditModule `Q484.Main.JetDiscLetter
run_cmd Q484.Checker.auditModule `Q484.Main.JetDiscMultiplicative
run_cmd Q484.Checker.auditModule `Q484.Main.JetInstalledExclusion
run_cmd Q484.Checker.auditModule `Q484.Main.JetMovingExclusion
run_cmd Q484.Checker.auditModule `Q484.Main.JetNodeExclusion
run_cmd Q484.Checker.auditModule `Q484.Main.JetReceivingExclusion
run_cmd Q484.Checker.auditModule `Q484.Main.JetSlotCost
run_cmd Q484.Checker.auditModule `Q484.Main.JetSpectralPlane
run_cmd Q484.Checker.auditModule `Q484.Main.JetTowerExclusion
run_cmd Q484.Checker.auditModule `Q484.Main.JetWordExclusion
run_cmd Q484.Checker.auditModule `Q484.Main.LetterGridPolynomial
run_cmd Q484.Checker.auditModule `Q484.Main.LetterGridPolynomialRate
run_cmd Q484.Checker.auditModule `Q484.Main.LevelCharacters
run_cmd Q484.Checker.auditModule `Q484.Main.LevelCharactersBound
run_cmd Q484.Checker.auditModule `Q484.Main.MarkedStability
run_cmd Q484.Checker.auditModule `Q484.Main.MarkedTower
run_cmd Q484.Checker.auditModule `Q484.Main.MarkedTowerBound
run_cmd Q484.Checker.auditModule `Q484.Main.MixedTowerAudit
run_cmd Q484.Checker.auditModule `Q484.Main.NamedChart
run_cmd Q484.Checker.auditModule `Q484.Main.NoArithmeticTowers
run_cmd Q484.Checker.auditModule `Q484.Main.NodeAndLiftAudit
run_cmd Q484.Checker.auditModule `Q484.Main.Obstruction
run_cmd Q484.Checker.auditModule `Q484.Main.ObstructionArithmetic
run_cmd Q484.Checker.auditModule `Q484.Main.ObstructionGrid
run_cmd Q484.Checker.auditModule `Q484.Main.ObstructionNamed
run_cmd Q484.Checker.auditModule `Q484.Main.ObstructionSampled
run_cmd Q484.Checker.auditModule `Q484.Main.ObstructionSampledBound
run_cmd Q484.Checker.auditModule `Q484.Main.ObstructionTower
run_cmd Q484.Checker.auditModule `Q484.Main.OneEquationAudit
run_cmd Q484.Checker.auditModule `Q484.Main.PhysicalLetters
run_cmd Q484.Checker.auditModule `Q484.Main.PhysicalPolynomial
run_cmd Q484.Checker.auditModule `Q484.Main.PhysicalPolynomialRate
run_cmd Q484.Checker.auditModule `Q484.Main.PhysicalWordExclusion
run_cmd Q484.Checker.auditModule `Q484.Main.PhysicalWordGoal
run_cmd Q484.Checker.auditModule `Q484.Main.PhysicalWordNumeric
run_cmd Q484.Checker.auditModule `Q484.Main.PhysicalWordObstruction
run_cmd Q484.Checker.auditModule `Q484.Main.PolynomialRow
run_cmd Q484.Checker.auditModule `Q484.Main.PolynomialWitness
run_cmd Q484.Checker.auditModule `Q484.Main.ProjectiveArithmetic
run_cmd Q484.Checker.auditModule `Q484.Main.ProjectiveRegistered
run_cmd Q484.Checker.auditModule `Q484.Main.ProjectiveTower
run_cmd Q484.Checker.auditModule `Q484.Main.ProjectiveTowerBound
run_cmd Q484.Checker.auditModule `Q484.Main.RankCurveAudit
run_cmd Q484.Checker.auditModule `Q484.Main.RationalRanks
run_cmd Q484.Checker.auditModule `Q484.Main.ReceivingChart
run_cmd Q484.Checker.auditModule `Q484.Main.ReceivingSelection
run_cmd Q484.Checker.auditModule `Q484.Main.RegisterBoxStage
run_cmd Q484.Checker.auditModule `Q484.Main.RegisterBoxStageRate
run_cmd Q484.Checker.auditModule `Q484.Main.RegisterBoxes
run_cmd Q484.Checker.auditModule `Q484.Main.RegisterEvent
run_cmd Q484.Checker.auditModule `Q484.Main.RegisterFourTests
run_cmd Q484.Checker.auditModule `Q484.Main.RegisterLetters
run_cmd Q484.Checker.auditModule `Q484.Main.RegisterPolynomial
run_cmd Q484.Checker.auditModule `Q484.Main.RegisterPolynomialRate
run_cmd Q484.Checker.auditModule `Q484.Main.RegisterProbability
run_cmd Q484.Checker.auditModule `Q484.Main.RegisterSelected
run_cmd Q484.Checker.auditModule `Q484.Main.RegisterWitness
run_cmd Q484.Checker.auditModule `Q484.Main.RegisterWitnessRate
run_cmd Q484.Checker.auditModule `Q484.Main.RegisteredTower
run_cmd Q484.Checker.auditModule `Q484.Main.RetainedPolynomial
run_cmd Q484.Checker.auditModule `Q484.Main.SampledModel
run_cmd Q484.Checker.auditModule `Q484.Main.SampledModelBound
run_cmd Q484.Checker.auditModule `Q484.Main.SampledSelection
run_cmd Q484.Checker.auditModule `Q484.Main.SampledSelectionBound
run_cmd Q484.Checker.auditModule `Q484.Main.SampledTower
run_cmd Q484.Checker.auditModule `Q484.Main.SampledTowerBound
run_cmd Q484.Checker.auditModule `Q484.Main.SampledTubeChart
run_cmd Q484.Checker.auditModule `Q484.Main.SampledWordExclusion
run_cmd Q484.Checker.auditModule `Q484.Main.SampledWordNumeric
run_cmd Q484.Checker.auditModule `Q484.Main.SamplingData
run_cmd Q484.Checker.auditModule `Q484.Main.SamplingDataBound
run_cmd Q484.Checker.auditModule `Q484.Main.SectionOne
run_cmd Q484.Checker.auditModule `Q484.Main.SelectedAction
run_cmd Q484.Checker.auditModule `Q484.Main.SelectedGrowth
run_cmd Q484.Checker.auditModule `Q484.Main.SeparatedMark
run_cmd Q484.Checker.auditModule `Q484.Main.SimultaneousGrid
run_cmd Q484.Checker.auditModule `Q484.Main.SimultaneousPlaces
run_cmd Q484.Checker.auditModule `Q484.Main.SimultaneousShifts
run_cmd Q484.Checker.auditModule `Q484.Main.SplittingAudit
run_cmd Q484.Checker.auditModule `Q484.Main.ThreeFourBoth23
run_cmd Q484.Checker.auditModule `Q484.Main.ThreeFourDen23
run_cmd Q484.Checker.auditModule `Q484.Main.ThreeFourMarked23
run_cmd Q484.Checker.auditModule `Q484.Main.ThreeFourN7
run_cmd Q484.Checker.auditModule `Q484.Main.ThreeFourN7Paper
run_cmd Q484.Checker.auditModule `Q484.Main.ThreeFourN7Stage
