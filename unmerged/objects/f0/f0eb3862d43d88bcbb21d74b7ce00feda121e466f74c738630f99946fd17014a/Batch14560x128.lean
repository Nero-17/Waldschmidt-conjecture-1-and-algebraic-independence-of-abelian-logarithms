import Q484.Checker.Tools
import Q484.Local.JointFiniteBudget
import Q484.Local.JointFiniteExact
import Q484.Local.LetterGridPolynomialBits
import Q484.Local.LetterNorm
import Q484.Local.LetterTrace
import Q484.Local.LetterWord
import Q484.Local.LevelReceivingFamily
import Q484.Local.LocalLetterCost
import Q484.Local.MarkedPlaceTests
import Q484.Local.MixMaskReceive
import Q484.Local.MixRatesBlocks
import Q484.Local.MixRatesInstalled
import Q484.Local.OtherAcceptance
import Q484.Local.OtherProximity
import Q484.Local.PhysicalPolynomialBits
import Q484.Local.PlaceEmbedding
import Q484.Local.PolynomialRowBits
import Q484.Local.ReceiveRatio
import Q484.Local.ReceiveScale
import Q484.Local.ReceivingAcceptance
import Q484.Local.ReceivingCost
import Q484.Local.RegisterBoxStageBits
import Q484.Local.RegisterBoxStageJet
import Q484.Local.RegisterPhysicalJet
import Q484.Local.RegisterPhysicalRate
import Q484.Local.RegisterPhysicalRates
import Q484.Local.RegisterPhysicalResultJet
import Q484.Local.RegisterPhysicalResultRate
import Q484.Local.RegisterPhysicalStageBits
import Q484.Local.RegisterPhysicalStageJet
import Q484.Local.RegisterPhysicalStageRate
import Q484.Local.RegisterPolynomialBits
import Q484.Local.RegisterWitnessBits
import Q484.Local.RegisterWitnessJet
import Q484.Local.ReindexedRates
import Q484.Local.SampledLetterBounds
import Q484.Local.SampledLettersRate
import Q484.Local.SampledRates
import Q484.Local.SampledSelection
import Q484.Local.ScaledReceivingFamily
import Q484.Local.SupportedTrace
import Q484.Local.TestedLetterTrace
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
import Q484.Main.JointLogarithmsRank25
import Q484.Main.LetterGridPolynomial
import Q484.Main.LetterGridPolynomialRate
import Q484.Main.LevelCharacters
import Q484.Main.LevelCharactersBound
import Q484.Main.LogarithmsRankFromATG25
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
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.Local.JointFiniteBudget
run_cmd Q484.Checker.auditModule `Q484.Local.JointFiniteExact
run_cmd Q484.Checker.auditModule `Q484.Local.LetterGridPolynomialBits
run_cmd Q484.Checker.auditModule `Q484.Local.LetterNorm
run_cmd Q484.Checker.auditModule `Q484.Local.LetterTrace
run_cmd Q484.Checker.auditModule `Q484.Local.LetterWord
run_cmd Q484.Checker.auditModule `Q484.Local.LevelReceivingFamily
run_cmd Q484.Checker.auditModule `Q484.Local.LocalLetterCost
run_cmd Q484.Checker.auditModule `Q484.Local.MarkedPlaceTests
run_cmd Q484.Checker.auditModule `Q484.Local.MixMaskReceive
run_cmd Q484.Checker.auditModule `Q484.Local.MixRatesBlocks
run_cmd Q484.Checker.auditModule `Q484.Local.MixRatesInstalled
run_cmd Q484.Checker.auditModule `Q484.Local.OtherAcceptance
run_cmd Q484.Checker.auditModule `Q484.Local.OtherProximity
run_cmd Q484.Checker.auditModule `Q484.Local.PhysicalPolynomialBits
run_cmd Q484.Checker.auditModule `Q484.Local.PlaceEmbedding
run_cmd Q484.Checker.auditModule `Q484.Local.PolynomialRowBits
run_cmd Q484.Checker.auditModule `Q484.Local.ReceiveRatio
run_cmd Q484.Checker.auditModule `Q484.Local.ReceiveScale
run_cmd Q484.Checker.auditModule `Q484.Local.ReceivingAcceptance
run_cmd Q484.Checker.auditModule `Q484.Local.ReceivingCost
run_cmd Q484.Checker.auditModule `Q484.Local.RegisterBoxStageBits
run_cmd Q484.Checker.auditModule `Q484.Local.RegisterBoxStageJet
run_cmd Q484.Checker.auditModule `Q484.Local.RegisterPhysicalJet
run_cmd Q484.Checker.auditModule `Q484.Local.RegisterPhysicalRate
run_cmd Q484.Checker.auditModule `Q484.Local.RegisterPhysicalRates
run_cmd Q484.Checker.auditModule `Q484.Local.RegisterPhysicalResultJet
run_cmd Q484.Checker.auditModule `Q484.Local.RegisterPhysicalResultRate
run_cmd Q484.Checker.auditModule `Q484.Local.RegisterPhysicalStageBits
run_cmd Q484.Checker.auditModule `Q484.Local.RegisterPhysicalStageJet
run_cmd Q484.Checker.auditModule `Q484.Local.RegisterPhysicalStageRate
run_cmd Q484.Checker.auditModule `Q484.Local.RegisterPolynomialBits
run_cmd Q484.Checker.auditModule `Q484.Local.RegisterWitnessBits
run_cmd Q484.Checker.auditModule `Q484.Local.RegisterWitnessJet
run_cmd Q484.Checker.auditModule `Q484.Local.ReindexedRates
run_cmd Q484.Checker.auditModule `Q484.Local.SampledLetterBounds
run_cmd Q484.Checker.auditModule `Q484.Local.SampledLettersRate
run_cmd Q484.Checker.auditModule `Q484.Local.SampledRates
run_cmd Q484.Checker.auditModule `Q484.Local.SampledSelection
run_cmd Q484.Checker.auditModule `Q484.Local.ScaledReceivingFamily
run_cmd Q484.Checker.auditModule `Q484.Local.SupportedTrace
run_cmd Q484.Checker.auditModule `Q484.Local.TestedLetterTrace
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
run_cmd Q484.Checker.auditModule `Q484.Main.JointLogarithmsRank25
run_cmd Q484.Checker.auditModule `Q484.Main.LetterGridPolynomial
run_cmd Q484.Checker.auditModule `Q484.Main.LetterGridPolynomialRate
run_cmd Q484.Checker.auditModule `Q484.Main.LevelCharacters
run_cmd Q484.Checker.auditModule `Q484.Main.LevelCharactersBound
run_cmd Q484.Checker.auditModule `Q484.Main.LogarithmsRankFromATG25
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
