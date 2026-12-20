import Q484.Checker.Tools
import Q484.ChartPhysical.Actual
import Q484.ChartPhysical.AllPlaces
import Q484.ChartPhysical.AppliedGrid
import Q484.ChartPhysical.Canonical
import Q484.ChartPhysical.Cube
import Q484.ChartPhysical.DiscBoundsBoxes
import Q484.ChartPhysical.DiscBoxes
import Q484.ChartPhysical.DiscView
import Q484.ChartPhysical.DiscWord
import Q484.ChartPhysical.DivisionActualBox
import Q484.ChartPhysical.DivisionGridBox
import Q484.ChartPhysical.DivisionLeft
import Q484.ChartPhysical.DivisionPerm
import Q484.ChartPhysical.DivisionWave
import Q484.ChartPhysical.Envelope
import Q484.ChartPhysical.EverySample
import Q484.ChartPhysical.FullCube
import Q484.ChartPhysical.FullCubeBoxes
import Q484.ChartPhysical.Installed
import Q484.ChartPhysical.Interpolation
import Q484.ChartPhysical.MarkedTorusCosts
import Q484.ChartPhysical.MixedBalls
import Q484.ChartPhysical.MixedBudget
import Q484.ChartPhysical.MixedCut
import Q484.ChartPhysical.MixedDirections
import Q484.ChartPhysical.MixedDirectionsBlock
import Q484.ChartPhysical.MixedDirectionsGenerators
import Q484.ChartPhysical.MixedGeometrySeries
import Q484.ChartPhysical.MixedGridCenter
import Q484.ChartPhysical.MixedGridGood
import Q484.ChartPhysical.MixedGridSeries
import Q484.ChartPhysical.MixedLetterGerm
import Q484.ChartPhysical.MixedPresentedDisk
import Q484.ChartPhysical.MixedPresentedRows
import Q484.ChartPhysical.MixedPresentedWitness
import Q484.ChartPhysical.MixedRetained
import Q484.ChartPhysical.MixedShear
import Q484.ChartPhysical.MixedSourceBalls
import Q484.ChartPhysical.MixedSourceBound
import Q484.ChartPhysical.MixedSourceCut
import Q484.ChartPhysical.MixedSourceFrame
import Q484.ChartPhysical.MixedSourceGenerators
import Q484.ChartPhysical.MixedSourceGood
import Q484.ChartPhysical.MixedSourceGrid
import Q484.ChartPhysical.MixedSourceInterior
import Q484.ChartPhysical.MixedSourceKeep
import Q484.ChartPhysical.MixedSourceModes
import Q484.ChartPhysical.MixedSourceNorm
import Q484.ChartPhysical.MixedSourcePhase
import Q484.ChartPhysical.MixedSourcePhaseBound
import Q484.ChartPhysical.MixedSourceRetained
import Q484.ChartPhysical.MixedSourceSamples
import Q484.ChartPhysical.MixedSourceSites
import Q484.ChartPhysical.Order
import Q484.ChartPhysical.OriginalGrid
import Q484.ChartPhysical.OriginalRows
import Q484.ChartPhysical.PairUnique
import Q484.ChartPhysical.PaperBoxBasis
import Q484.ChartPhysical.PaperBoxBudget
import Q484.ChartPhysical.PaperBudget
import Q484.ChartPhysical.PaperLeft
import Q484.ChartPhysical.PaperOrderPair
import Q484.ChartPhysical.PaperOriginalBudget
import Q484.ChartPhysical.PaperPhase
import Q484.ChartPhysical.PaperRank31
import Q484.ChartPhysical.PaperRankReady
import Q484.ChartPhysical.PaperRankScale
import Q484.ChartPhysical.PaperShifts
import Q484.ChartPhysical.Rank31
import Q484.ChartPhysical.Shifts
import Q484.ChartPhysical.ShiftsWithBoxes
import Q484.ChartPhysical.SignedBoxGrid
import Q484.ChartPhysical.SignedBudget
import Q484.ChartPhysical.SignedRaw
import Q484.ChartPhysical.True
import Q484.ChartPhysical.UniformPresentedRows
import Q484.CompareFull.AlphabetLocalized
import Q484.CompareFull.AutoData
import Q484.CompareFull.AutoFrequency
import Q484.CompareFull.AutoGrid
import Q484.CompareFull.AutoGridComparison
import Q484.CompareFull.AutoMoving
import Q484.CompareFull.AutoOrigin
import Q484.CompareFull.ConditionedGrid
import Q484.CompareFull.ConditionedMoving
import Q484.CompareFull.DivisionGrid
import Q484.CompareFull.DivisionInput
import Q484.CompareFull.ExpandedComparison
import Q484.CompareFull.ExpandedGrid
import Q484.CompareFull.ExpandedMoving
import Q484.CompareFull.ExpandedOrbit
import Q484.CompareFull.Four
import Q484.CompareFull.Galois
import Q484.CompareFull.Grid
import Q484.CompareFull.GridComparison
import Q484.CompareFull.Height
import Q484.CompareFull.ImageGrid
import Q484.CompareFull.InstallDimension
import Q484.CompareFull.JetCost
import Q484.CompareFull.JetNorm
import Q484.CompareFull.Joint
import Q484.CompareFull.LetterGrid
import Q484.CompareFull.LiftGrid
import Q484.CompareFull.LocalModel
import Q484.CompareFull.LocalModelEval
import Q484.CompareFull.Localized
import Q484.CompareFull.LocalizedField
import Q484.CompareFull.MixedFixedNodes
import Q484.CompareFull.MixedFrame
import Q484.CompareFull.MixedModelAt
import Q484.CompareFull.MixedReceive
import Q484.CompareFull.MixedReceiveRun
import Q484.CompareFull.ModelAt
import Q484.CompareFull.ModelCount
import Q484.CompareFull.ModelDegree
import Q484.CompareFull.ModelFinite
import Q484.CompareFull.ModelGrid
import Q484.CompareFull.ModelMoving
import Q484.CompareFull.ModelTrue
import Q484.CompareFull.NodeRead
import Q484.CompareFull.Orbit
import Q484.CompareFull.Physical
import Q484.CompareFull.PhysicalField
import Q484.CompareFull.PhysicalRelabel
import Q484.CompareFull.PhysicalStation
import Q484.CompareFull.PolyGrid
import Q484.CompareFull.Principal
import Q484.CompareFull.PrincipalAssembly
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.Actual
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.AllPlaces
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.AppliedGrid
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.Canonical
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.Cube
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.DiscBoundsBoxes
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.DiscBoxes
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.DiscView
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.DiscWord
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.DivisionActualBox
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.DivisionGridBox
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.DivisionLeft
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.DivisionPerm
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.DivisionWave
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.Envelope
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.EverySample
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.FullCube
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.FullCubeBoxes
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.Installed
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.Interpolation
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MarkedTorusCosts
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedBalls
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedBudget
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedCut
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedDirections
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedDirectionsBlock
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedDirectionsGenerators
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedGeometrySeries
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedGridCenter
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedGridGood
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedGridSeries
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedLetterGerm
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedPresentedDisk
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedPresentedRows
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedPresentedWitness
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedRetained
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedShear
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedSourceBalls
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedSourceBound
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedSourceCut
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedSourceFrame
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedSourceGenerators
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedSourceGood
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedSourceGrid
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedSourceInterior
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedSourceKeep
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedSourceModes
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedSourceNorm
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedSourcePhase
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedSourcePhaseBound
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedSourceRetained
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedSourceSamples
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.MixedSourceSites
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.Order
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.OriginalGrid
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.OriginalRows
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.PairUnique
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.PaperBoxBasis
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.PaperBoxBudget
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.PaperBudget
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.PaperLeft
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.PaperOrderPair
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.PaperOriginalBudget
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.PaperPhase
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.PaperRank31
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.PaperRankReady
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.PaperRankScale
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.PaperShifts
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.Rank31
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.Shifts
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.ShiftsWithBoxes
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.SignedBoxGrid
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.SignedBudget
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.SignedRaw
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.True
run_cmd Q484.Checker.auditModule `Q484.ChartPhysical.UniformPresentedRows
run_cmd Q484.Checker.auditModule `Q484.CompareFull.AlphabetLocalized
run_cmd Q484.Checker.auditModule `Q484.CompareFull.AutoData
run_cmd Q484.Checker.auditModule `Q484.CompareFull.AutoFrequency
run_cmd Q484.Checker.auditModule `Q484.CompareFull.AutoGrid
run_cmd Q484.Checker.auditModule `Q484.CompareFull.AutoGridComparison
run_cmd Q484.Checker.auditModule `Q484.CompareFull.AutoMoving
run_cmd Q484.Checker.auditModule `Q484.CompareFull.AutoOrigin
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ConditionedGrid
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ConditionedMoving
run_cmd Q484.Checker.auditModule `Q484.CompareFull.DivisionGrid
run_cmd Q484.Checker.auditModule `Q484.CompareFull.DivisionInput
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ExpandedComparison
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ExpandedGrid
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ExpandedMoving
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ExpandedOrbit
run_cmd Q484.Checker.auditModule `Q484.CompareFull.Four
run_cmd Q484.Checker.auditModule `Q484.CompareFull.Galois
run_cmd Q484.Checker.auditModule `Q484.CompareFull.Grid
run_cmd Q484.Checker.auditModule `Q484.CompareFull.GridComparison
run_cmd Q484.Checker.auditModule `Q484.CompareFull.Height
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ImageGrid
run_cmd Q484.Checker.auditModule `Q484.CompareFull.InstallDimension
run_cmd Q484.Checker.auditModule `Q484.CompareFull.JetCost
run_cmd Q484.Checker.auditModule `Q484.CompareFull.JetNorm
run_cmd Q484.Checker.auditModule `Q484.CompareFull.Joint
run_cmd Q484.Checker.auditModule `Q484.CompareFull.LetterGrid
run_cmd Q484.Checker.auditModule `Q484.CompareFull.LiftGrid
run_cmd Q484.Checker.auditModule `Q484.CompareFull.LocalModel
run_cmd Q484.Checker.auditModule `Q484.CompareFull.LocalModelEval
run_cmd Q484.Checker.auditModule `Q484.CompareFull.Localized
run_cmd Q484.Checker.auditModule `Q484.CompareFull.LocalizedField
run_cmd Q484.Checker.auditModule `Q484.CompareFull.MixedFixedNodes
run_cmd Q484.Checker.auditModule `Q484.CompareFull.MixedFrame
run_cmd Q484.Checker.auditModule `Q484.CompareFull.MixedModelAt
run_cmd Q484.Checker.auditModule `Q484.CompareFull.MixedReceive
run_cmd Q484.Checker.auditModule `Q484.CompareFull.MixedReceiveRun
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ModelAt
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ModelCount
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ModelDegree
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ModelFinite
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ModelGrid
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ModelMoving
run_cmd Q484.Checker.auditModule `Q484.CompareFull.ModelTrue
run_cmd Q484.Checker.auditModule `Q484.CompareFull.NodeRead
run_cmd Q484.Checker.auditModule `Q484.CompareFull.Orbit
run_cmd Q484.Checker.auditModule `Q484.CompareFull.Physical
run_cmd Q484.Checker.auditModule `Q484.CompareFull.PhysicalField
run_cmd Q484.Checker.auditModule `Q484.CompareFull.PhysicalRelabel
run_cmd Q484.Checker.auditModule `Q484.CompareFull.PhysicalStation
run_cmd Q484.Checker.auditModule `Q484.CompareFull.PolyGrid
run_cmd Q484.Checker.auditModule `Q484.CompareFull.Principal
run_cmd Q484.Checker.auditModule `Q484.CompareFull.PrincipalAssembly
