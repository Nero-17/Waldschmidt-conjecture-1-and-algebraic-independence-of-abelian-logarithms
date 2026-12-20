import Q484.Checker.Tools
import Q484.Upper.PhysicalWindow
import Q484.Upper.PhysicalWindowPoly
import Q484.Upper.PolyAssembly
import Q484.Upper.PolyAssemblyArch
import Q484.Upper.PolyAssemblyDegree
import Q484.Upper.PolyAssemblyEval
import Q484.Upper.PolyAssemblyFinite
import Q484.Upper.PolyAssemblyJoint
import Q484.Upper.PolyAssemblyL1
import Q484.Upper.PolyAssemblyNorm
import Q484.Upper.PolyFamilyJoint
import Q484.Upper.PolyFamilyMerge
import Q484.Upper.PolyJoint
import Q484.Upper.PolyMask
import Q484.Upper.PolyMaskEnvelope
import Q484.Upper.PolyMaskReceiving
import Q484.Upper.PolyPhysical
import Q484.Upper.PolyPhysicalAudit
import Q484.Upper.PolyPhysicalDigits
import Q484.Upper.PolyPhysicalFamily
import Q484.Upper.PolyPhysicalInputs
import Q484.Upper.PolyPhysicalLocal
import Q484.Upper.PolyPhysicalReceiving
import Q484.Upper.PolyPhysicalRestricted
import Q484.Upper.PolyPhysicalWord
import Q484.Upper.PolyRegister
import Q484.Upper.PolyWordArch
import Q484.Upper.PolyWordDegree
import Q484.Upper.PolyWordEval
import Q484.Upper.PolyWordFinite
import Q484.Upper.PolyWordNorm
import Q484.Upper.PolynomialEdges
import Q484.Upper.PowerApprox
import Q484.Upper.PowerModels
import Q484.Upper.ProperSelectionCard
import Q484.Upper.Rank
import Q484.Upper.RawBasisHeight
import Q484.Upper.RawBoxGrowth
import Q484.Upper.RawCosetHeight
import Q484.Upper.RawGlobalHeight
import Q484.Upper.RawLetterBounds
import Q484.Upper.RawPhaseHeight
import Q484.Upper.RawProperGrowth
import Q484.Upper.RawSimplexGrowth
import Q484.Upper.RealPair
import Q484.Upper.RegisterBox
import Q484.Upper.RegisterBoxesResolved
import Q484.Upper.RegisterCorrectionBits
import Q484.Upper.RegisterCorrectionJet
import Q484.Upper.RegisterCoset
import Q484.Upper.RegisterFaithfulBits
import Q484.Upper.RegisterFaithfulJet
import Q484.Upper.RegisterGrid
import Q484.Upper.RegisterModelBits
import Q484.Upper.RegisterModelJet
import Q484.Upper.RegisterOrbitRoot
import Q484.Upper.RegisterWidth
import Q484.Upper.RepeatedEdges
import Q484.Upper.ResolvedCard
import Q484.Upper.ResolvedJet
import Q484.Upper.ResolvedScales
import Q484.Upper.RightAlphabet
import Q484.Upper.RightJetError
import Q484.Upper.RightLetter
import Q484.Upper.RightNorm
import Q484.Upper.SamplingOrbit
import Q484.Upper.ScaleCost
import Q484.Upper.SelectedChain
import Q484.Upper.SelectedCoordinates
import Q484.Upper.SelectedCount
import Q484.Upper.SelectedFrequency
import Q484.Upper.SelectedIdeal
import Q484.Upper.SelectedLetters
import Q484.Upper.SelectedNodeBudgetLe
import Q484.Upper.SelectedStreamAudit
import Q484.Upper.SelectionBudget
import Q484.Upper.SeriesShiftChart
import Q484.Upper.ShiftApprox
import Q484.Upper.ShiftChart
import Q484.Upper.ShiftedArray
import Q484.Upper.ShiftedEnvelope
import Q484.Upper.ShiftedFull
import Q484.Upper.SignedSum
import Q484.Upper.Spectral
import Q484.Upper.StationEnvelope
import Q484.Upper.StationStep
import Q484.Upper.StreamBounds
import Q484.Upper.StreamOrbit
import Q484.Upper.SubboxCoordinates
import Q484.Upper.SubboxOrigin
import Q484.Upper.SubboxPhase
import Q484.Upper.SubboxProduct
import Q484.Upper.SubboxRank
import Q484.Upper.SubboxRelabel
import Q484.Upper.SubboxSelected
import Q484.Upper.SubboxShift
import Q484.Upper.SubboxTolerance
import Q484.Upper.SumData
import Q484.Upper.SumFirst
import Q484.Upper.SumGalois
import Q484.Upper.SumOrbit
import Q484.Upper.TargetBasis
import Q484.Upper.TargetCosets
import Q484.Upper.TargetHeight
import Q484.Upper.TargetJetOrder
import Q484.Upper.TargetJetSize
import Q484.Upper.Tower
import Q484.Upper.TowerActive
import Q484.Upper.TowerAlphabet
import Q484.Upper.TowerAlphabetBudget
import Q484.Upper.TowerAtScale
import Q484.Upper.TowerAux
import Q484.Upper.TowerCard
import Q484.Upper.TowerCoordinates
import Q484.Upper.TowerEnvelope
import Q484.Upper.TowerFiber
import Q484.Upper.TowerFourierMass
import Q484.Upper.TowerFourierSide
import Q484.Upper.TowerGridSize
import Q484.Upper.TowerHeight
import Q484.Upper.TowerJetBudget
import Q484.Upper.TowerLetters
import Q484.Upper.TowerReady
import Q484.Upper.TowerSide
import Q484.Upper.Trace
import Q484.Upper.Vary
import Q484.Upper.WaveGrid
import Q484.Upper.WaveTerms
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.Upper.PhysicalWindow
run_cmd Q484.Checker.auditModule `Q484.Upper.PhysicalWindowPoly
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyAssembly
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyAssemblyArch
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyAssemblyDegree
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyAssemblyEval
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyAssemblyFinite
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyAssemblyJoint
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyAssemblyL1
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyAssemblyNorm
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyFamilyJoint
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyFamilyMerge
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyJoint
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyMask
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyMaskEnvelope
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyMaskReceiving
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyPhysical
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyPhysicalAudit
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyPhysicalDigits
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyPhysicalFamily
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyPhysicalInputs
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyPhysicalLocal
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyPhysicalReceiving
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyPhysicalRestricted
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyPhysicalWord
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyRegister
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyWordArch
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyWordDegree
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyWordEval
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyWordFinite
run_cmd Q484.Checker.auditModule `Q484.Upper.PolyWordNorm
run_cmd Q484.Checker.auditModule `Q484.Upper.PolynomialEdges
run_cmd Q484.Checker.auditModule `Q484.Upper.PowerApprox
run_cmd Q484.Checker.auditModule `Q484.Upper.PowerModels
run_cmd Q484.Checker.auditModule `Q484.Upper.ProperSelectionCard
run_cmd Q484.Checker.auditModule `Q484.Upper.Rank
run_cmd Q484.Checker.auditModule `Q484.Upper.RawBasisHeight
run_cmd Q484.Checker.auditModule `Q484.Upper.RawBoxGrowth
run_cmd Q484.Checker.auditModule `Q484.Upper.RawCosetHeight
run_cmd Q484.Checker.auditModule `Q484.Upper.RawGlobalHeight
run_cmd Q484.Checker.auditModule `Q484.Upper.RawLetterBounds
run_cmd Q484.Checker.auditModule `Q484.Upper.RawPhaseHeight
run_cmd Q484.Checker.auditModule `Q484.Upper.RawProperGrowth
run_cmd Q484.Checker.auditModule `Q484.Upper.RawSimplexGrowth
run_cmd Q484.Checker.auditModule `Q484.Upper.RealPair
run_cmd Q484.Checker.auditModule `Q484.Upper.RegisterBox
run_cmd Q484.Checker.auditModule `Q484.Upper.RegisterBoxesResolved
run_cmd Q484.Checker.auditModule `Q484.Upper.RegisterCorrectionBits
run_cmd Q484.Checker.auditModule `Q484.Upper.RegisterCorrectionJet
run_cmd Q484.Checker.auditModule `Q484.Upper.RegisterCoset
run_cmd Q484.Checker.auditModule `Q484.Upper.RegisterFaithfulBits
run_cmd Q484.Checker.auditModule `Q484.Upper.RegisterFaithfulJet
run_cmd Q484.Checker.auditModule `Q484.Upper.RegisterGrid
run_cmd Q484.Checker.auditModule `Q484.Upper.RegisterModelBits
run_cmd Q484.Checker.auditModule `Q484.Upper.RegisterModelJet
run_cmd Q484.Checker.auditModule `Q484.Upper.RegisterOrbitRoot
run_cmd Q484.Checker.auditModule `Q484.Upper.RegisterWidth
run_cmd Q484.Checker.auditModule `Q484.Upper.RepeatedEdges
run_cmd Q484.Checker.auditModule `Q484.Upper.ResolvedCard
run_cmd Q484.Checker.auditModule `Q484.Upper.ResolvedJet
run_cmd Q484.Checker.auditModule `Q484.Upper.ResolvedScales
run_cmd Q484.Checker.auditModule `Q484.Upper.RightAlphabet
run_cmd Q484.Checker.auditModule `Q484.Upper.RightJetError
run_cmd Q484.Checker.auditModule `Q484.Upper.RightLetter
run_cmd Q484.Checker.auditModule `Q484.Upper.RightNorm
run_cmd Q484.Checker.auditModule `Q484.Upper.SamplingOrbit
run_cmd Q484.Checker.auditModule `Q484.Upper.ScaleCost
run_cmd Q484.Checker.auditModule `Q484.Upper.SelectedChain
run_cmd Q484.Checker.auditModule `Q484.Upper.SelectedCoordinates
run_cmd Q484.Checker.auditModule `Q484.Upper.SelectedCount
run_cmd Q484.Checker.auditModule `Q484.Upper.SelectedFrequency
run_cmd Q484.Checker.auditModule `Q484.Upper.SelectedIdeal
run_cmd Q484.Checker.auditModule `Q484.Upper.SelectedLetters
run_cmd Q484.Checker.auditModule `Q484.Upper.SelectedNodeBudgetLe
run_cmd Q484.Checker.auditModule `Q484.Upper.SelectedStreamAudit
run_cmd Q484.Checker.auditModule `Q484.Upper.SelectionBudget
run_cmd Q484.Checker.auditModule `Q484.Upper.SeriesShiftChart
run_cmd Q484.Checker.auditModule `Q484.Upper.ShiftApprox
run_cmd Q484.Checker.auditModule `Q484.Upper.ShiftChart
run_cmd Q484.Checker.auditModule `Q484.Upper.ShiftedArray
run_cmd Q484.Checker.auditModule `Q484.Upper.ShiftedEnvelope
run_cmd Q484.Checker.auditModule `Q484.Upper.ShiftedFull
run_cmd Q484.Checker.auditModule `Q484.Upper.SignedSum
run_cmd Q484.Checker.auditModule `Q484.Upper.Spectral
run_cmd Q484.Checker.auditModule `Q484.Upper.StationEnvelope
run_cmd Q484.Checker.auditModule `Q484.Upper.StationStep
run_cmd Q484.Checker.auditModule `Q484.Upper.StreamBounds
run_cmd Q484.Checker.auditModule `Q484.Upper.StreamOrbit
run_cmd Q484.Checker.auditModule `Q484.Upper.SubboxCoordinates
run_cmd Q484.Checker.auditModule `Q484.Upper.SubboxOrigin
run_cmd Q484.Checker.auditModule `Q484.Upper.SubboxPhase
run_cmd Q484.Checker.auditModule `Q484.Upper.SubboxProduct
run_cmd Q484.Checker.auditModule `Q484.Upper.SubboxRank
run_cmd Q484.Checker.auditModule `Q484.Upper.SubboxRelabel
run_cmd Q484.Checker.auditModule `Q484.Upper.SubboxSelected
run_cmd Q484.Checker.auditModule `Q484.Upper.SubboxShift
run_cmd Q484.Checker.auditModule `Q484.Upper.SubboxTolerance
run_cmd Q484.Checker.auditModule `Q484.Upper.SumData
run_cmd Q484.Checker.auditModule `Q484.Upper.SumFirst
run_cmd Q484.Checker.auditModule `Q484.Upper.SumGalois
run_cmd Q484.Checker.auditModule `Q484.Upper.SumOrbit
run_cmd Q484.Checker.auditModule `Q484.Upper.TargetBasis
run_cmd Q484.Checker.auditModule `Q484.Upper.TargetCosets
run_cmd Q484.Checker.auditModule `Q484.Upper.TargetHeight
run_cmd Q484.Checker.auditModule `Q484.Upper.TargetJetOrder
run_cmd Q484.Checker.auditModule `Q484.Upper.TargetJetSize
run_cmd Q484.Checker.auditModule `Q484.Upper.Tower
run_cmd Q484.Checker.auditModule `Q484.Upper.TowerActive
run_cmd Q484.Checker.auditModule `Q484.Upper.TowerAlphabet
run_cmd Q484.Checker.auditModule `Q484.Upper.TowerAlphabetBudget
run_cmd Q484.Checker.auditModule `Q484.Upper.TowerAtScale
run_cmd Q484.Checker.auditModule `Q484.Upper.TowerAux
run_cmd Q484.Checker.auditModule `Q484.Upper.TowerCard
run_cmd Q484.Checker.auditModule `Q484.Upper.TowerCoordinates
run_cmd Q484.Checker.auditModule `Q484.Upper.TowerEnvelope
run_cmd Q484.Checker.auditModule `Q484.Upper.TowerFiber
run_cmd Q484.Checker.auditModule `Q484.Upper.TowerFourierMass
run_cmd Q484.Checker.auditModule `Q484.Upper.TowerFourierSide
run_cmd Q484.Checker.auditModule `Q484.Upper.TowerGridSize
run_cmd Q484.Checker.auditModule `Q484.Upper.TowerHeight
run_cmd Q484.Checker.auditModule `Q484.Upper.TowerJetBudget
run_cmd Q484.Checker.auditModule `Q484.Upper.TowerLetters
run_cmd Q484.Checker.auditModule `Q484.Upper.TowerReady
run_cmd Q484.Checker.auditModule `Q484.Upper.TowerSide
run_cmd Q484.Checker.auditModule `Q484.Upper.Trace
run_cmd Q484.Checker.auditModule `Q484.Upper.Vary
run_cmd Q484.Checker.auditModule `Q484.Upper.WaveGrid
run_cmd Q484.Checker.auditModule `Q484.Upper.WaveTerms
