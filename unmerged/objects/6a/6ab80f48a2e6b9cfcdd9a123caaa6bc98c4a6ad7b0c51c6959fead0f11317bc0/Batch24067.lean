import Q484.Checker.Tools
import Q484.Upper.MovingPhysicalModel
import Q484.Upper.NodeCard
import Q484.Upper.NodeCharacter
import Q484.Upper.NodeCoset
import Q484.Upper.NodeData
import Q484.Upper.NodeEnvelope
import Q484.Upper.NodeFirst
import Q484.Upper.NodeGalois
import Q484.Upper.NodeGridTargets
import Q484.Upper.NodeLocal
import Q484.Upper.NodeMovingResolve
import Q484.Upper.NodeNumbers
import Q484.Upper.NodeOrbit
import Q484.Upper.NodePassive
import Q484.Upper.NodePlane
import Q484.Upper.NodeResolve
import Q484.Upper.NodeSamples
import Q484.Upper.NodeSelectedSide
import Q484.Upper.NodeSelectionScale
import Q484.Upper.NodeSelectionWidth
import Q484.Upper.NodeSelections
import Q484.Upper.NodeSharpDirect
import Q484.Upper.NodeSharpTargets
import Q484.Upper.NodeSizeEnvelope
import Q484.Upper.NodeTowerEnvelope
import Q484.Upper.NodeTowerEnvelopeStrong
import Q484.Upper.NodeTowerHeight
import Q484.Upper.NodeVaryEnvelope
import Q484.Upper.NodeVaryHeight
import Q484.Upper.Orbit
import Q484.Upper.OrbitCharge
import Q484.Upper.OrbitFiber
import Q484.Upper.OrbitInstance
import Q484.Upper.Paired
import Q484.Upper.PairedTrace
import Q484.Upper.PassiveCharts
import Q484.Upper.PhasePerturbBudget
import Q484.Upper.PhasePerturbDirect
import Q484.Upper.PhasePerturbFinal
import Q484.Upper.PhasePerturbScale
import Q484.Upper.PhasePerturbThreshold
import Q484.Upper.PhysicalCard
import Q484.Upper.PhysicalCertificates
import Q484.Upper.PhysicalEdges
import Q484.Upper.PhysicalGrid
import Q484.Upper.PhysicalHeight
import Q484.Upper.PhysicalMass
import Q484.Upper.PhysicalModel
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
import Q484.Upper.WeightCard
import Q484.Upper.Weighted
import Q484.Upper.WeightedBounds
import Q484.Upper.WeightedDegree
import Q484.Upper.WeightedEval
import Q484.Upper.WeightedFiber
import Q484.Upper.WholeArray
import Q484.Upper.WholeEnvelope
import Q484.Upper.WholeFull
import Q484.Upper.WordFactors
import Q484.ZeroReceive.Analytic
import Q484.ZeroReceive.Combined
import Q484.ZeroReceive.Disk
import Q484.ZeroReceive.Fields
import Q484.ZeroReceive.Level
import Q484.ZeroReceive.Presented
import Q484.ZeroReceive.Receivers
import Q484.ZeroTower.Arch
import Q484.ZeroTower.EventualLayerArithmeticAlpha
import Q484.ZeroTower.Finite
import Q484.ZeroTower.Geometry
import Q484.ZeroTower.Points
import Q484.ZeroTower.Recv
import Q484.ZeroTower.Regular
import Q484.ZeroTower.RegularPlaces
import Q484.ZeroTower.RegularProduct
import Q484.ZeroTower.Sample
import Q484.Curve.TraceWeierstrassJointRankN7
import Q484.Eight3.Assembly
import Q484.Eight3.Field
import Q484.Eight3.IsogenySubspace
import Q484.Eight3.Omit
import Q484.Eight3.Rational
import Q484.Eight3.Scale
import Q484.Main.IntroFour
import Q484.Eight3.SignedInput
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.Upper.MovingPhysicalModel
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeCard
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeCharacter
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeCoset
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeData
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeEnvelope
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeFirst
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeGalois
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeGridTargets
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeLocal
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeMovingResolve
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeNumbers
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeOrbit
run_cmd Q484.Checker.auditModule `Q484.Upper.NodePassive
run_cmd Q484.Checker.auditModule `Q484.Upper.NodePlane
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeResolve
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeSamples
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeSelectedSide
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeSelectionScale
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeSelectionWidth
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeSelections
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeSharpDirect
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeSharpTargets
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeSizeEnvelope
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeTowerEnvelope
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeTowerEnvelopeStrong
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeTowerHeight
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeVaryEnvelope
run_cmd Q484.Checker.auditModule `Q484.Upper.NodeVaryHeight
run_cmd Q484.Checker.auditModule `Q484.Upper.Orbit
run_cmd Q484.Checker.auditModule `Q484.Upper.OrbitCharge
run_cmd Q484.Checker.auditModule `Q484.Upper.OrbitFiber
run_cmd Q484.Checker.auditModule `Q484.Upper.OrbitInstance
run_cmd Q484.Checker.auditModule `Q484.Upper.Paired
run_cmd Q484.Checker.auditModule `Q484.Upper.PairedTrace
run_cmd Q484.Checker.auditModule `Q484.Upper.PassiveCharts
run_cmd Q484.Checker.auditModule `Q484.Upper.PhasePerturbBudget
run_cmd Q484.Checker.auditModule `Q484.Upper.PhasePerturbDirect
run_cmd Q484.Checker.auditModule `Q484.Upper.PhasePerturbFinal
run_cmd Q484.Checker.auditModule `Q484.Upper.PhasePerturbScale
run_cmd Q484.Checker.auditModule `Q484.Upper.PhasePerturbThreshold
run_cmd Q484.Checker.auditModule `Q484.Upper.PhysicalCard
run_cmd Q484.Checker.auditModule `Q484.Upper.PhysicalCertificates
run_cmd Q484.Checker.auditModule `Q484.Upper.PhysicalEdges
run_cmd Q484.Checker.auditModule `Q484.Upper.PhysicalGrid
run_cmd Q484.Checker.auditModule `Q484.Upper.PhysicalHeight
run_cmd Q484.Checker.auditModule `Q484.Upper.PhysicalMass
run_cmd Q484.Checker.auditModule `Q484.Upper.PhysicalModel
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
run_cmd Q484.Checker.auditModule `Q484.Upper.WeightCard
run_cmd Q484.Checker.auditModule `Q484.Upper.Weighted
run_cmd Q484.Checker.auditModule `Q484.Upper.WeightedBounds
run_cmd Q484.Checker.auditModule `Q484.Upper.WeightedDegree
run_cmd Q484.Checker.auditModule `Q484.Upper.WeightedEval
run_cmd Q484.Checker.auditModule `Q484.Upper.WeightedFiber
run_cmd Q484.Checker.auditModule `Q484.Upper.WholeArray
run_cmd Q484.Checker.auditModule `Q484.Upper.WholeEnvelope
run_cmd Q484.Checker.auditModule `Q484.Upper.WholeFull
run_cmd Q484.Checker.auditModule `Q484.Upper.WordFactors
run_cmd Q484.Checker.auditModule `Q484.ZeroReceive.Analytic
run_cmd Q484.Checker.auditModule `Q484.ZeroReceive.Combined
run_cmd Q484.Checker.auditModule `Q484.ZeroReceive.Disk
run_cmd Q484.Checker.auditModule `Q484.ZeroReceive.Fields
run_cmd Q484.Checker.auditModule `Q484.ZeroReceive.Level
run_cmd Q484.Checker.auditModule `Q484.ZeroReceive.Presented
run_cmd Q484.Checker.auditModule `Q484.ZeroReceive.Receivers
run_cmd Q484.Checker.auditModule `Q484.ZeroTower.Arch
run_cmd Q484.Checker.auditModule `Q484.ZeroTower.EventualLayerArithmeticAlpha
run_cmd Q484.Checker.auditModule `Q484.ZeroTower.Finite
run_cmd Q484.Checker.auditModule `Q484.ZeroTower.Geometry
run_cmd Q484.Checker.auditModule `Q484.ZeroTower.Points
run_cmd Q484.Checker.auditModule `Q484.ZeroTower.Recv
run_cmd Q484.Checker.auditModule `Q484.ZeroTower.Regular
run_cmd Q484.Checker.auditModule `Q484.ZeroTower.RegularPlaces
run_cmd Q484.Checker.auditModule `Q484.ZeroTower.RegularProduct
run_cmd Q484.Checker.auditModule `Q484.ZeroTower.Sample
run_cmd Q484.Checker.auditModule `Q484.Curve.TraceWeierstrassJointRankN7
run_cmd Q484.Checker.auditModule `Q484.Eight3.Assembly
run_cmd Q484.Checker.auditModule `Q484.Eight3.Field
run_cmd Q484.Checker.auditModule `Q484.Eight3.IsogenySubspace
run_cmd Q484.Checker.auditModule `Q484.Eight3.Omit
run_cmd Q484.Checker.auditModule `Q484.Eight3.Rational
run_cmd Q484.Checker.auditModule `Q484.Eight3.Scale
run_cmd Q484.Checker.auditModule `Q484.Main.IntroFour
run_cmd Q484.Checker.auditModule `Q484.Eight3.SignedInput
