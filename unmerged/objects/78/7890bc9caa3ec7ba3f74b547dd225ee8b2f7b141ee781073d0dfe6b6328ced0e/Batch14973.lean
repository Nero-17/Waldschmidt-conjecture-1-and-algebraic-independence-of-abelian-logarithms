import Q484.Checker.Tools
import Q484.Main.ThreeFourNorm23
import Q484.Main.ThreeFourRate23
import Q484.Main.ThreeFourRows23
import Q484.Main.TowerGridLetters
import Q484.Main.TowerGridLettersPower
import Q484.Main.TowerLetters
import Q484.Main.TowerPolynomial
import Q484.Main.TowerPolynomialRate
import Q484.Main.TupleRanks
import Q484.Main.UniversalLogarithm
import Q484.Main.VariableWordExclusion
import Q484.Main.Waldschmidt
import Q484.Mixed.BoundedGridAlternative
import Q484.Mixed.BoundedStability
import Q484.Mixed.ChosenMixedRows
import Q484.Mixed.ComparisonObstruction
import Q484.Mixed.ComparisonRows
import Q484.Mixed.MixedComparisonFailure
import Q484.Mixed.MixedObstruction
import Q484.Mixed.MixedStableSelection
import Q484.Mixed.ReceiveArithmetic
import Q484.Mixed.ReceiveDenominator
import Q484.Mixed.ReceiveEquiv
import Q484.Mixed.ReceiveLetters
import Q484.Mixed.ReceiveNorm
import Q484.Mixed.ReceivePacketGrid
import Q484.Mixed.ReceiveWaves
import Q484.Mixed.SelectedMarkedGrid
import Q484.Mixed.WholeMixedArithmetic
import Q484.Mixed.WholeTrace
import Q484.MixedFull.ActionFin
import Q484.MixedFull.ActualNode
import Q484.MixedFull.ActualSampleBox
import Q484.MixedFull.AllLiftedAnalyticRows
import Q484.MixedFull.AnalyticFailure
import Q484.MixedFull.AnalyticRows
import Q484.MixedFull.ArbitraryBox
import Q484.MixedFull.ArbitraryComparison
import Q484.MixedFull.ArbitraryData
import Q484.MixedFull.ArbitraryDivision
import Q484.MixedFull.ArbitraryGrid
import Q484.MixedFull.ArbitraryMoving
import Q484.MixedFull.ArbitraryNode
import Q484.MixedFull.ArbitraryOrbit
import Q484.MixedFull.ArbitrarySigned
import Q484.MixedFull.ArithmeticCut
import Q484.MixedFull.ArithmeticFailure
import Q484.MixedFull.ArithmeticRows
import Q484.MixedFull.BoxModel
import Q484.MixedFull.CharacterFrequency
import Q484.MixedFull.CharacterShift
import Q484.MixedFull.CharacterTower
import Q484.MixedFull.ChartNodeGrid
import Q484.MixedFull.ChartNodePlaces
import Q484.MixedFull.ChartNodeScale
import Q484.MixedFull.CommonPhysical
import Q484.MixedFull.CommonPolynomial
import Q484.MixedFull.Comparison
import Q484.MixedFull.CorrectMarked
import Q484.MixedFull.CorrectedArch
import Q484.MixedFull.CorrectedFrequency
import Q484.MixedFull.CorrectedGridArch
import Q484.MixedFull.CorrectedJetConvolutionClear
import Q484.MixedFull.CorrectedTorusClear
import Q484.MixedFull.CorrectedTorusClose
import Q484.MixedFull.CorrectedTorusEnvelope
import Q484.MixedFull.CorrectedTorusFinite
import Q484.MixedFull.CorrectedTorusReceive
import Q484.MixedFull.CorrectionNumerics
import Q484.MixedFull.Cut
import Q484.MixedFull.DivisionAt
import Q484.MixedFull.DivisionInverse
import Q484.MixedFull.DivisionModel
import Q484.MixedFull.DivisionNode
import Q484.MixedFull.DivisionPhysicalBox
import Q484.MixedFull.DivisionRank
import Q484.MixedFull.DivisionSampleBox
import Q484.MixedFull.Expanded
import Q484.MixedFull.FinTower
import Q484.MixedFull.FirstCost
import Q484.MixedFull.FixedGridAuto
import Q484.MixedFull.FixedGridBridge
import Q484.MixedFull.FixedGridComparison
import Q484.MixedFull.GraphShift
import Q484.MixedFull.GraphTower
import Q484.MixedFull.GridJetValues
import Q484.MixedFull.GridLift
import Q484.MixedFull.GridSectionJets
import Q484.MixedFull.GridSectionTail
import Q484.MixedFull.GridTorusEnvelope
import Q484.MixedFull.GridTorusUniform
import Q484.MixedFull.GridTupleScale
import Q484.MixedFull.IntegerTorusClose
import Q484.MixedFull.JetConvolutionEnvelope
import Q484.MixedFull.JetFin
import Q484.MixedFull.JetPolynomialCost
import Q484.MixedFull.JetProductSeries
import Q484.MixedFull.JetRowCosts
import Q484.MixedFull.JetRowMono
import Q484.MixedFull.JointAnyLift
import Q484.MixedFull.JointFinal
import Q484.MixedFull.JointFinalAll
import Q484.MixedFull.LiftClosure
import Q484.MixedFull.LiftFamily
import Q484.MixedFull.LiftSample
import Q484.MixedFull.MarkGridPerm
import Q484.MixedFull.MarkedArchCoords
import Q484.MixedFull.MarkedArchEventually
import Q484.MixedFull.MarkedArchSample
import Q484.MixedFull.MarkedDirectionBound
import Q484.MixedFull.MarkedDirections
import Q484.MixedFull.MarkedJetCost
import Q484.MixedFull.MarkedJetScale
import Q484.MixedFull.MarkedJetValues
import Q484.MixedFull.MarkedNodePlaces
import Q484.MixedFull.MarkedPowerRetained
import Q484.MixedFull.MarkedProductBeforeLift
import Q484.MixedFull.MarkedRetainedJets
import Q484.MixedFull.MarkedRowBits
import Q484.MixedFull.MarkedSampleEventually
import Q484.MixedFull.MarkedSynchronousSample
import Q484.MixedFull.MarkedTaylorSeries
import Q484.MixedFull.MarkedTorusBound
import Q484.MixedFull.MarkedTorusClose
import Q484.MixedFull.MarkedTorusEnvelope
import Q484.MixedFull.MarkedTorusGridBox
import Q484.MixedFull.MarkedTorusPolynomial
import Q484.MixedFull.MarkedTorusPower
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.Main.ThreeFourNorm23
run_cmd Q484.Checker.auditModule `Q484.Main.ThreeFourRate23
run_cmd Q484.Checker.auditModule `Q484.Main.ThreeFourRows23
run_cmd Q484.Checker.auditModule `Q484.Main.TowerGridLetters
run_cmd Q484.Checker.auditModule `Q484.Main.TowerGridLettersPower
run_cmd Q484.Checker.auditModule `Q484.Main.TowerLetters
run_cmd Q484.Checker.auditModule `Q484.Main.TowerPolynomial
run_cmd Q484.Checker.auditModule `Q484.Main.TowerPolynomialRate
run_cmd Q484.Checker.auditModule `Q484.Main.TupleRanks
run_cmd Q484.Checker.auditModule `Q484.Main.UniversalLogarithm
run_cmd Q484.Checker.auditModule `Q484.Main.VariableWordExclusion
run_cmd Q484.Checker.auditModule `Q484.Main.Waldschmidt
run_cmd Q484.Checker.auditModule `Q484.Mixed.BoundedGridAlternative
run_cmd Q484.Checker.auditModule `Q484.Mixed.BoundedStability
run_cmd Q484.Checker.auditModule `Q484.Mixed.ChosenMixedRows
run_cmd Q484.Checker.auditModule `Q484.Mixed.ComparisonObstruction
run_cmd Q484.Checker.auditModule `Q484.Mixed.ComparisonRows
run_cmd Q484.Checker.auditModule `Q484.Mixed.MixedComparisonFailure
run_cmd Q484.Checker.auditModule `Q484.Mixed.MixedObstruction
run_cmd Q484.Checker.auditModule `Q484.Mixed.MixedStableSelection
run_cmd Q484.Checker.auditModule `Q484.Mixed.ReceiveArithmetic
run_cmd Q484.Checker.auditModule `Q484.Mixed.ReceiveDenominator
run_cmd Q484.Checker.auditModule `Q484.Mixed.ReceiveEquiv
run_cmd Q484.Checker.auditModule `Q484.Mixed.ReceiveLetters
run_cmd Q484.Checker.auditModule `Q484.Mixed.ReceiveNorm
run_cmd Q484.Checker.auditModule `Q484.Mixed.ReceivePacketGrid
run_cmd Q484.Checker.auditModule `Q484.Mixed.ReceiveWaves
run_cmd Q484.Checker.auditModule `Q484.Mixed.SelectedMarkedGrid
run_cmd Q484.Checker.auditModule `Q484.Mixed.WholeMixedArithmetic
run_cmd Q484.Checker.auditModule `Q484.Mixed.WholeTrace
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ActionFin
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ActualNode
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ActualSampleBox
run_cmd Q484.Checker.auditModule `Q484.MixedFull.AllLiftedAnalyticRows
run_cmd Q484.Checker.auditModule `Q484.MixedFull.AnalyticFailure
run_cmd Q484.Checker.auditModule `Q484.MixedFull.AnalyticRows
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ArbitraryBox
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ArbitraryComparison
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ArbitraryData
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ArbitraryDivision
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ArbitraryGrid
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ArbitraryMoving
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ArbitraryNode
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ArbitraryOrbit
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ArbitrarySigned
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ArithmeticCut
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ArithmeticFailure
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ArithmeticRows
run_cmd Q484.Checker.auditModule `Q484.MixedFull.BoxModel
run_cmd Q484.Checker.auditModule `Q484.MixedFull.CharacterFrequency
run_cmd Q484.Checker.auditModule `Q484.MixedFull.CharacterShift
run_cmd Q484.Checker.auditModule `Q484.MixedFull.CharacterTower
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ChartNodeGrid
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ChartNodePlaces
run_cmd Q484.Checker.auditModule `Q484.MixedFull.ChartNodeScale
run_cmd Q484.Checker.auditModule `Q484.MixedFull.CommonPhysical
run_cmd Q484.Checker.auditModule `Q484.MixedFull.CommonPolynomial
run_cmd Q484.Checker.auditModule `Q484.MixedFull.Comparison
run_cmd Q484.Checker.auditModule `Q484.MixedFull.CorrectMarked
run_cmd Q484.Checker.auditModule `Q484.MixedFull.CorrectedArch
run_cmd Q484.Checker.auditModule `Q484.MixedFull.CorrectedFrequency
run_cmd Q484.Checker.auditModule `Q484.MixedFull.CorrectedGridArch
run_cmd Q484.Checker.auditModule `Q484.MixedFull.CorrectedJetConvolutionClear
run_cmd Q484.Checker.auditModule `Q484.MixedFull.CorrectedTorusClear
run_cmd Q484.Checker.auditModule `Q484.MixedFull.CorrectedTorusClose
run_cmd Q484.Checker.auditModule `Q484.MixedFull.CorrectedTorusEnvelope
run_cmd Q484.Checker.auditModule `Q484.MixedFull.CorrectedTorusFinite
run_cmd Q484.Checker.auditModule `Q484.MixedFull.CorrectedTorusReceive
run_cmd Q484.Checker.auditModule `Q484.MixedFull.CorrectionNumerics
run_cmd Q484.Checker.auditModule `Q484.MixedFull.Cut
run_cmd Q484.Checker.auditModule `Q484.MixedFull.DivisionAt
run_cmd Q484.Checker.auditModule `Q484.MixedFull.DivisionInverse
run_cmd Q484.Checker.auditModule `Q484.MixedFull.DivisionModel
run_cmd Q484.Checker.auditModule `Q484.MixedFull.DivisionNode
run_cmd Q484.Checker.auditModule `Q484.MixedFull.DivisionPhysicalBox
run_cmd Q484.Checker.auditModule `Q484.MixedFull.DivisionRank
run_cmd Q484.Checker.auditModule `Q484.MixedFull.DivisionSampleBox
run_cmd Q484.Checker.auditModule `Q484.MixedFull.Expanded
run_cmd Q484.Checker.auditModule `Q484.MixedFull.FinTower
run_cmd Q484.Checker.auditModule `Q484.MixedFull.FirstCost
run_cmd Q484.Checker.auditModule `Q484.MixedFull.FixedGridAuto
run_cmd Q484.Checker.auditModule `Q484.MixedFull.FixedGridBridge
run_cmd Q484.Checker.auditModule `Q484.MixedFull.FixedGridComparison
run_cmd Q484.Checker.auditModule `Q484.MixedFull.GraphShift
run_cmd Q484.Checker.auditModule `Q484.MixedFull.GraphTower
run_cmd Q484.Checker.auditModule `Q484.MixedFull.GridJetValues
run_cmd Q484.Checker.auditModule `Q484.MixedFull.GridLift
run_cmd Q484.Checker.auditModule `Q484.MixedFull.GridSectionJets
run_cmd Q484.Checker.auditModule `Q484.MixedFull.GridSectionTail
run_cmd Q484.Checker.auditModule `Q484.MixedFull.GridTorusEnvelope
run_cmd Q484.Checker.auditModule `Q484.MixedFull.GridTorusUniform
run_cmd Q484.Checker.auditModule `Q484.MixedFull.GridTupleScale
run_cmd Q484.Checker.auditModule `Q484.MixedFull.IntegerTorusClose
run_cmd Q484.Checker.auditModule `Q484.MixedFull.JetConvolutionEnvelope
run_cmd Q484.Checker.auditModule `Q484.MixedFull.JetFin
run_cmd Q484.Checker.auditModule `Q484.MixedFull.JetPolynomialCost
run_cmd Q484.Checker.auditModule `Q484.MixedFull.JetProductSeries
run_cmd Q484.Checker.auditModule `Q484.MixedFull.JetRowCosts
run_cmd Q484.Checker.auditModule `Q484.MixedFull.JetRowMono
run_cmd Q484.Checker.auditModule `Q484.MixedFull.JointAnyLift
run_cmd Q484.Checker.auditModule `Q484.MixedFull.JointFinal
run_cmd Q484.Checker.auditModule `Q484.MixedFull.JointFinalAll
run_cmd Q484.Checker.auditModule `Q484.MixedFull.LiftClosure
run_cmd Q484.Checker.auditModule `Q484.MixedFull.LiftFamily
run_cmd Q484.Checker.auditModule `Q484.MixedFull.LiftSample
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkGridPerm
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedArchCoords
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedArchEventually
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedArchSample
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedDirectionBound
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedDirections
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedJetCost
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedJetScale
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedJetValues
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedNodePlaces
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedPowerRetained
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedProductBeforeLift
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedRetainedJets
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedRowBits
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedSampleEventually
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedSynchronousSample
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedTaylorSeries
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedTorusBound
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedTorusClose
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedTorusEnvelope
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedTorusGridBox
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedTorusPolynomial
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedTorusPower
