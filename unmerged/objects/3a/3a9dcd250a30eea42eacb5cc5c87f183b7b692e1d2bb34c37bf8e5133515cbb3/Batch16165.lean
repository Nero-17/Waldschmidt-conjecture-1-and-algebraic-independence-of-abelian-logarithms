import Q484.Checker.Tools
import Q484.MovingCompare.ChainCost
import Q484.MovingCompare.ChainDiagonal
import Q484.MovingCompare.ChainField
import Q484.MovingCompare.ChainGain
import Q484.MovingCompare.ChainGrid
import Q484.MovingCompare.ChainJet
import Q484.MovingCompare.ChainJetGrid
import Q484.MovingCompare.ChainLocal
import Q484.MovingCompare.ChainRoundSplit
import Q484.MovingCompare.ChainSeparate
import Q484.MovingCompare.ChainToRound
import Q484.MovingCompare.ChainTransport
import Q484.MovingCompare.ChainWord
import Q484.MovingCompare.Comparison
import Q484.MovingCompare.Compressed
import Q484.MovingCompare.CoordinateLetterVolume
import Q484.MovingCompare.CoordinateWordVolume
import Q484.MovingCompare.CorrectCap
import Q484.MovingCompare.CorrectEncoded
import Q484.MovingCompare.CorrectWord
import Q484.MovingCompare.CorrectedRank
import Q484.MovingCompare.CorrectedStream
import Q484.MovingCompare.CostCard
import Q484.MovingCompare.CostJet
import Q484.MovingCompare.CostShift
import Q484.MovingCompare.DigitFamily
import Q484.MovingCompare.DigitInput
import Q484.MovingCompare.Family
import Q484.MovingCompare.FromRound
import Q484.MovingCompare.FullCost
import Q484.MovingCompare.Gain
import Q484.MovingCompare.Grid
import Q484.MovingCompare.JetAlignedAt
import Q484.MovingCompare.JetAlignedDimensions
import Q484.MovingCompare.JetAlignment
import Q484.MovingCompare.JetAssemble
import Q484.MovingCompare.JetDigits
import Q484.MovingCompare.JetFamily
import Q484.MovingCompare.JetInput
import Q484.MovingCompare.JetOrbit
import Q484.MovingCompare.JetRaw
import Q484.MovingCompare.JetShift
import Q484.MovingCompare.JetShiftCompression
import Q484.MovingCompare.JetShiftOrbit
import Q484.MovingCompare.JetShiftWord
import Q484.MovingCompare.JetSigns
import Q484.MovingCompare.LatticeDivide
import Q484.MovingCompare.LatticeImage
import Q484.MovingCompare.LatticeMap
import Q484.MovingCompare.LatticeModulo
import Q484.MovingCompare.LatticeRegisters
import Q484.MovingCompare.LatticeRetract
import Q484.MovingCompare.LatticeSurj
import Q484.MovingCompare.LayoutFamily
import Q484.MovingCompare.LayoutInput
import Q484.MovingCompare.LetterFamily
import Q484.MovingCompare.LetterInput
import Q484.MovingCompare.LocalLayout
import Q484.MovingCompare.MatrixFamily
import Q484.MovingCompare.MatrixInput
import Q484.MovingCompare.Node
import Q484.MovingCompare.OrbitBox
import Q484.MovingCompare.OrbitBoxStage
import Q484.MovingCompare.OrbitConditionedWindow
import Q484.MovingCompare.OrbitCorrectBudget
import Q484.MovingCompare.OrbitCorrectedBox
import Q484.MovingCompare.OrbitCorrectedCoset
import Q484.MovingCompare.OrbitCorrectedRank29
import Q484.MovingCompare.OrbitCoset
import Q484.MovingCompare.OrbitFamily
import Q484.MovingCompare.OrbitFourierBounds
import Q484.MovingCompare.OrbitFourierFamily
import Q484.MovingCompare.OrbitFromPhysical
import Q484.MovingCompare.OrbitGalois
import Q484.MovingCompare.OrbitGridBounds
import Q484.MovingCompare.OrbitGridStrong
import Q484.MovingCompare.OrbitLetters
import Q484.MovingCompare.OrbitPaperBudget
import Q484.MovingCompare.OrbitPhysicalBox
import Q484.MovingCompare.OrbitPhysicalCoset
import Q484.MovingCompare.OrbitPhysicalPrincipal
import Q484.MovingCompare.OrbitPrincipal29
import Q484.MovingCompare.OrbitProbability
import Q484.MovingCompare.OrbitReady
import Q484.MovingCompare.OrbitRealize
import Q484.MovingCompare.OrbitRegisterCards
import Q484.MovingCompare.OrbitRegisterIndexed
import Q484.MovingCompare.OrbitRegisterSample
import Q484.MovingCompare.OrbitRegisterStream
import Q484.MovingCompare.OrbitRegisterWindow
import Q484.MovingCompare.OrbitSizedBox
import Q484.MovingCompare.OrbitSizedCoset
import Q484.MovingCompare.OrbitSplit
import Q484.MovingCompare.OrbitStream
import Q484.MovingCompare.OrbitTensorPrecision
import Q484.MovingCompare.OrbitTiledBox
import Q484.MovingCompare.OrbitTiledBoxWeak
import Q484.MovingCompare.OrbitTiledCoset
import Q484.MovingCompare.OrbitTowerBox
import Q484.MovingCompare.OrbitTowerBoxWeak
import Q484.MovingCompare.OrbitTowerCoset
import Q484.MovingCompare.OrbitUpper
import Q484.MovingCompare.OrbitVariableBudget
import Q484.MovingCompare.OrbitWeakBudget
import Q484.MovingCompare.OrbitWeakCap
import Q484.MovingCompare.OrbitWeakRank
import Q484.MovingCompare.OrbitWindow
import Q484.MovingCompare.PackBudget
import Q484.MovingCompare.Packing
import Q484.MovingCompare.PadCap
import Q484.MovingCompare.PadCard
import Q484.MovingCompare.PadFamily
import Q484.MovingCompare.PadPair
import Q484.MovingCompare.PaperBudget
import Q484.MovingCompare.PaperCost
import Q484.MovingCompare.PaperParameters
import Q484.MovingCompare.PaperRegisters
import Q484.MovingCompare.PaperVolume
import Q484.MovingCompare.PaperWord
import Q484.MovingCompare.PlaneSystem
import Q484.MovingCompare.Principal
import Q484.MovingCompare.RawAssemble
import Q484.MovingCompare.RawFamily
import Q484.MovingCompare.RawInput
import Q484.MovingCompare.Realization
import Q484.MovingCompare.RectangleVolume
import Q484.MovingCompare.RelabelRegisters
import Q484.MovingCompare.RoundAssignData
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.ChainCost
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.ChainDiagonal
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.ChainField
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.ChainGain
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.ChainGrid
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.ChainJet
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.ChainJetGrid
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.ChainLocal
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.ChainRoundSplit
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.ChainSeparate
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.ChainToRound
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.ChainTransport
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.ChainWord
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.Comparison
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.Compressed
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.CoordinateLetterVolume
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.CoordinateWordVolume
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.CorrectCap
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.CorrectEncoded
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.CorrectWord
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.CorrectedRank
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.CorrectedStream
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.CostCard
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.CostJet
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.CostShift
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.DigitFamily
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.DigitInput
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.Family
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.FromRound
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.FullCost
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.Gain
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.Grid
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.JetAlignedAt
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.JetAlignedDimensions
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.JetAlignment
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.JetAssemble
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.JetDigits
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.JetFamily
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.JetInput
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.JetOrbit
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.JetRaw
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.JetShift
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.JetShiftCompression
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.JetShiftOrbit
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.JetShiftWord
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.JetSigns
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.LatticeDivide
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.LatticeImage
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.LatticeMap
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.LatticeModulo
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.LatticeRegisters
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.LatticeRetract
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.LatticeSurj
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.LayoutFamily
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.LayoutInput
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.LetterFamily
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.LetterInput
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.LocalLayout
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.MatrixFamily
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.MatrixInput
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.Node
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitBox
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitBoxStage
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitConditionedWindow
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitCorrectBudget
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitCorrectedBox
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitCorrectedCoset
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitCorrectedRank29
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitCoset
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitFamily
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitFourierBounds
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitFourierFamily
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitFromPhysical
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitGalois
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitGridBounds
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitGridStrong
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitLetters
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitPaperBudget
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitPhysicalBox
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitPhysicalCoset
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitPhysicalPrincipal
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitPrincipal29
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitProbability
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitReady
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitRealize
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitRegisterCards
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitRegisterIndexed
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitRegisterSample
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitRegisterStream
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitRegisterWindow
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitSizedBox
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitSizedCoset
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitSplit
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitStream
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitTensorPrecision
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitTiledBox
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitTiledBoxWeak
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitTiledCoset
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitTowerBox
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitTowerBoxWeak
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitTowerCoset
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitUpper
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitVariableBudget
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitWeakBudget
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitWeakCap
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitWeakRank
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.OrbitWindow
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.PackBudget
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.Packing
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.PadCap
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.PadCard
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.PadFamily
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.PadPair
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.PaperBudget
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.PaperCost
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.PaperParameters
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.PaperRegisters
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.PaperVolume
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.PaperWord
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.PlaneSystem
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.Principal
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.RawAssemble
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.RawFamily
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.RawInput
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.Realization
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.RectangleVolume
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.RelabelRegisters
run_cmd Q484.Checker.auditModule `Q484.MovingCompare.RoundAssignData
