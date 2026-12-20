import Q484.Checker.Tools
import Q484.Tensor.ProbeOriginalMatrix
import Q484.Tensor.ProbeOriginalPlanar
import Q484.Tensor.ProbeOriginalWeight
import Q484.Tensor.ProbePlanarData
import Q484.Tensor.ProbePlanarOfData
import Q484.Tensor.ProbePlanarSamples
import Q484.Tensor.ProbePlaneSeed
import Q484.Tensor.ProbePortData
import Q484.Tensor.ProbeReadSample
import Q484.Tensor.ProbeSelectorRange
import Q484.Tensor.ProbeSingleNormal
import Q484.Tensor.ProbeSmallComparison
import Q484.Tensor.ProbeSmallPlanar
import Q484.Tensor.ProbeTargetData
import Q484.Tensor.ProbeTargetsLimit
import Q484.Tensor.ProbeTestedSample
import Q484.Tensor.ProbeTripleCost
import Q484.Tensor.ProbeTripleWeight
import Q484.Tensor.ProductComparison
import Q484.Tensor.ProductOfFull
import Q484.Tensor.ProjectedNode
import Q484.Tensor.ProjectedNodeBounds
import Q484.Tensor.ProjectionPlanar
import Q484.Tensor.SampledLoss
import Q484.Tensor.SampledScale
import Q484.Tensor.SampledWordScale
import Q484.Tensor.SampledWordVariable
import Q484.Tensor.SignedPhysical
import Q484.Tensor.SignedSystems
import Q484.Tensor.UniformCoordinates
import Q484.Tensor.UniformGlobal
import Q484.Tensor.UniformGlobalSelected
import Q484.Tensor.UniformLattice
import Q484.Tensor.UniformSampled
import Q484.Tensor.UniformSelected
import Q484.Tensor.UniformWeighted
import Q484.Tensor.UniformWeightedR
import Q484.Tensor.UpperBase
import Q484.Tensor.WordSizeConsequences
import Q484.ThetaPlace.Arithtrace
import Q484.ThetaPlace.ComplexPaper
import Q484.ThetaPlace.FixedLetters
import Q484.ThetaPlace.FixedOperator
import Q484.ThetaPlace.FixedStation
import Q484.ThetaPlace.Ordinary
import Q484.ThetaPlace.Paper
import Q484.ThetaPlace.Selected
import Q484.ThetaPlace.SingleCompression
import Q484.ThetaPlace.SingleFixed
import Q484.ThetaPlace.SingleGrid
import Q484.ThetaPlace.SinglePresented
import Q484.ThetaPlace.SingleSize
import Q484.ThetaPlace.Spaces
import Q484.Trace25.Common
import Q484.Trace25.Crit
import Q484.TraceComplex.Arithtrace
import Q484.TraceComplex.Combine
import Q484.TraceComplex.Coordinates
import Q484.TraceComplex.Divisible
import Q484.TraceComplex.Geometry
import Q484.TraceComplex.Multiplier
import Q484.TraceComplex.Orbit
import Q484.TraceComplex.Paper
import Q484.TraceComplex.Selected
import Q484.TraceComplex.Trace
import Q484.TraceFull.AsymTerms
import Q484.TraceFull.Conclusion
import Q484.TraceFull.DirectOnePlace
import Q484.TraceFull.DirectRound
import Q484.TraceFull.Empty
import Q484.TraceFull.Final
import Q484.TraceFull.Fit
import Q484.TraceFull.LocalRing
import Q484.TraceFull.OnePlace
import Q484.TraceFull.Ordinary
import Q484.TraceFull.Original
import Q484.TraceFull.OriginalPrime
import Q484.TraceFull.Paper
import Q484.TraceFull.PlanarBase
import Q484.TraceFull.RawModel
import Q484.TraceFull.RoundObstruction
import Q484.TraceFull.Variable
import Q484.TraceFull.VariableChoose
import Q484.TraceFull.VariableObstruction
import Q484.TraceFull.Weighted
import Q484.TraceNext.ActualBoxes
import Q484.TraceNext.ActualInstall
import Q484.TraceNext.Application
import Q484.TraceNext.BasisFinal
import Q484.TraceNext.Chain
import Q484.TraceNext.ChainCap
import Q484.TraceNext.CornerFinal
import Q484.TraceNext.DimensionBox
import Q484.TraceNext.DimensionOuter
import Q484.TraceNext.DimensionPaper
import Q484.TraceNext.DimensionReal
import Q484.TraceNext.DimensionShape
import Q484.TraceNext.Directed
import Q484.TraceNext.DirectionActual
import Q484.TraceNext.DirectionBudget
import Q484.TraceNext.DirectionEuclidean
import Q484.TraceNext.DirectionFit
import Q484.TraceNext.DirectionGrid
import Q484.TraceNext.DirectionPolynomial
import Q484.TraceNext.DirectionScale
import Q484.TraceNext.GridShape
import Q484.TraceNext.Install
import Q484.TraceNext.InstallScale
import Q484.TraceNext.LiftBasis
import Q484.TraceNext.LocalBoxes
import Q484.TraceNext.LocalChain
import Q484.TraceNext.LocalGrid
import Q484.TraceNext.Node
import Q484.TraceNext.Paper
import Q484.TraceNext.PaperCompression
import Q484.TraceNext.PaperCounts
import Q484.TraceNext.PaperSlice
import Q484.TraceNext.PaperState
import Q484.TraceNext.PaperWidth
import Q484.TraceNext.Presented
import Q484.TraceNext.Rank
import Q484.TraceNext.RankScale
import Q484.TraceNext.RankWidth
import Q484.TraceNext.RealTilePadding
import Q484.TraceNext.Rectangular
import Q484.TraceNext.Reindex
import Q484.TraceNext.SingleCompression
import Q484.TraceNext.SinglePresented
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeOriginalMatrix
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeOriginalPlanar
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeOriginalWeight
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbePlanarData
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbePlanarOfData
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbePlanarSamples
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbePlaneSeed
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbePortData
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeReadSample
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeSelectorRange
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeSingleNormal
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeSmallComparison
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeSmallPlanar
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeTargetData
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeTargetsLimit
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeTestedSample
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeTripleCost
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProbeTripleWeight
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProductComparison
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProductOfFull
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProjectedNode
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProjectedNodeBounds
run_cmd Q484.Checker.auditModule `Q484.Tensor.ProjectionPlanar
run_cmd Q484.Checker.auditModule `Q484.Tensor.SampledLoss
run_cmd Q484.Checker.auditModule `Q484.Tensor.SampledScale
run_cmd Q484.Checker.auditModule `Q484.Tensor.SampledWordScale
run_cmd Q484.Checker.auditModule `Q484.Tensor.SampledWordVariable
run_cmd Q484.Checker.auditModule `Q484.Tensor.SignedPhysical
run_cmd Q484.Checker.auditModule `Q484.Tensor.SignedSystems
run_cmd Q484.Checker.auditModule `Q484.Tensor.UniformCoordinates
run_cmd Q484.Checker.auditModule `Q484.Tensor.UniformGlobal
run_cmd Q484.Checker.auditModule `Q484.Tensor.UniformGlobalSelected
run_cmd Q484.Checker.auditModule `Q484.Tensor.UniformLattice
run_cmd Q484.Checker.auditModule `Q484.Tensor.UniformSampled
run_cmd Q484.Checker.auditModule `Q484.Tensor.UniformSelected
run_cmd Q484.Checker.auditModule `Q484.Tensor.UniformWeighted
run_cmd Q484.Checker.auditModule `Q484.Tensor.UniformWeightedR
run_cmd Q484.Checker.auditModule `Q484.Tensor.UpperBase
run_cmd Q484.Checker.auditModule `Q484.Tensor.WordSizeConsequences
run_cmd Q484.Checker.auditModule `Q484.ThetaPlace.Arithtrace
run_cmd Q484.Checker.auditModule `Q484.ThetaPlace.ComplexPaper
run_cmd Q484.Checker.auditModule `Q484.ThetaPlace.FixedLetters
run_cmd Q484.Checker.auditModule `Q484.ThetaPlace.FixedOperator
run_cmd Q484.Checker.auditModule `Q484.ThetaPlace.FixedStation
run_cmd Q484.Checker.auditModule `Q484.ThetaPlace.Ordinary
run_cmd Q484.Checker.auditModule `Q484.ThetaPlace.Paper
run_cmd Q484.Checker.auditModule `Q484.ThetaPlace.Selected
run_cmd Q484.Checker.auditModule `Q484.ThetaPlace.SingleCompression
run_cmd Q484.Checker.auditModule `Q484.ThetaPlace.SingleFixed
run_cmd Q484.Checker.auditModule `Q484.ThetaPlace.SingleGrid
run_cmd Q484.Checker.auditModule `Q484.ThetaPlace.SinglePresented
run_cmd Q484.Checker.auditModule `Q484.ThetaPlace.SingleSize
run_cmd Q484.Checker.auditModule `Q484.ThetaPlace.Spaces
run_cmd Q484.Checker.auditModule `Q484.Trace25.Common
run_cmd Q484.Checker.auditModule `Q484.Trace25.Crit
run_cmd Q484.Checker.auditModule `Q484.TraceComplex.Arithtrace
run_cmd Q484.Checker.auditModule `Q484.TraceComplex.Combine
run_cmd Q484.Checker.auditModule `Q484.TraceComplex.Coordinates
run_cmd Q484.Checker.auditModule `Q484.TraceComplex.Divisible
run_cmd Q484.Checker.auditModule `Q484.TraceComplex.Geometry
run_cmd Q484.Checker.auditModule `Q484.TraceComplex.Multiplier
run_cmd Q484.Checker.auditModule `Q484.TraceComplex.Orbit
run_cmd Q484.Checker.auditModule `Q484.TraceComplex.Paper
run_cmd Q484.Checker.auditModule `Q484.TraceComplex.Selected
run_cmd Q484.Checker.auditModule `Q484.TraceComplex.Trace
run_cmd Q484.Checker.auditModule `Q484.TraceFull.AsymTerms
run_cmd Q484.Checker.auditModule `Q484.TraceFull.Conclusion
run_cmd Q484.Checker.auditModule `Q484.TraceFull.DirectOnePlace
run_cmd Q484.Checker.auditModule `Q484.TraceFull.DirectRound
run_cmd Q484.Checker.auditModule `Q484.TraceFull.Empty
run_cmd Q484.Checker.auditModule `Q484.TraceFull.Final
run_cmd Q484.Checker.auditModule `Q484.TraceFull.Fit
run_cmd Q484.Checker.auditModule `Q484.TraceFull.LocalRing
run_cmd Q484.Checker.auditModule `Q484.TraceFull.OnePlace
run_cmd Q484.Checker.auditModule `Q484.TraceFull.Ordinary
run_cmd Q484.Checker.auditModule `Q484.TraceFull.Original
run_cmd Q484.Checker.auditModule `Q484.TraceFull.OriginalPrime
run_cmd Q484.Checker.auditModule `Q484.TraceFull.Paper
run_cmd Q484.Checker.auditModule `Q484.TraceFull.PlanarBase
run_cmd Q484.Checker.auditModule `Q484.TraceFull.RawModel
run_cmd Q484.Checker.auditModule `Q484.TraceFull.RoundObstruction
run_cmd Q484.Checker.auditModule `Q484.TraceFull.Variable
run_cmd Q484.Checker.auditModule `Q484.TraceFull.VariableChoose
run_cmd Q484.Checker.auditModule `Q484.TraceFull.VariableObstruction
run_cmd Q484.Checker.auditModule `Q484.TraceFull.Weighted
run_cmd Q484.Checker.auditModule `Q484.TraceNext.ActualBoxes
run_cmd Q484.Checker.auditModule `Q484.TraceNext.ActualInstall
run_cmd Q484.Checker.auditModule `Q484.TraceNext.Application
run_cmd Q484.Checker.auditModule `Q484.TraceNext.BasisFinal
run_cmd Q484.Checker.auditModule `Q484.TraceNext.Chain
run_cmd Q484.Checker.auditModule `Q484.TraceNext.ChainCap
run_cmd Q484.Checker.auditModule `Q484.TraceNext.CornerFinal
run_cmd Q484.Checker.auditModule `Q484.TraceNext.DimensionBox
run_cmd Q484.Checker.auditModule `Q484.TraceNext.DimensionOuter
run_cmd Q484.Checker.auditModule `Q484.TraceNext.DimensionPaper
run_cmd Q484.Checker.auditModule `Q484.TraceNext.DimensionReal
run_cmd Q484.Checker.auditModule `Q484.TraceNext.DimensionShape
run_cmd Q484.Checker.auditModule `Q484.TraceNext.Directed
run_cmd Q484.Checker.auditModule `Q484.TraceNext.DirectionActual
run_cmd Q484.Checker.auditModule `Q484.TraceNext.DirectionBudget
run_cmd Q484.Checker.auditModule `Q484.TraceNext.DirectionEuclidean
run_cmd Q484.Checker.auditModule `Q484.TraceNext.DirectionFit
run_cmd Q484.Checker.auditModule `Q484.TraceNext.DirectionGrid
run_cmd Q484.Checker.auditModule `Q484.TraceNext.DirectionPolynomial
run_cmd Q484.Checker.auditModule `Q484.TraceNext.DirectionScale
run_cmd Q484.Checker.auditModule `Q484.TraceNext.GridShape
run_cmd Q484.Checker.auditModule `Q484.TraceNext.Install
run_cmd Q484.Checker.auditModule `Q484.TraceNext.InstallScale
run_cmd Q484.Checker.auditModule `Q484.TraceNext.LiftBasis
run_cmd Q484.Checker.auditModule `Q484.TraceNext.LocalBoxes
run_cmd Q484.Checker.auditModule `Q484.TraceNext.LocalChain
run_cmd Q484.Checker.auditModule `Q484.TraceNext.LocalGrid
run_cmd Q484.Checker.auditModule `Q484.TraceNext.Node
run_cmd Q484.Checker.auditModule `Q484.TraceNext.Paper
run_cmd Q484.Checker.auditModule `Q484.TraceNext.PaperCompression
run_cmd Q484.Checker.auditModule `Q484.TraceNext.PaperCounts
run_cmd Q484.Checker.auditModule `Q484.TraceNext.PaperSlice
run_cmd Q484.Checker.auditModule `Q484.TraceNext.PaperState
run_cmd Q484.Checker.auditModule `Q484.TraceNext.PaperWidth
run_cmd Q484.Checker.auditModule `Q484.TraceNext.Presented
run_cmd Q484.Checker.auditModule `Q484.TraceNext.Rank
run_cmd Q484.Checker.auditModule `Q484.TraceNext.RankScale
run_cmd Q484.Checker.auditModule `Q484.TraceNext.RankWidth
run_cmd Q484.Checker.auditModule `Q484.TraceNext.RealTilePadding
run_cmd Q484.Checker.auditModule `Q484.TraceNext.Rectangular
run_cmd Q484.Checker.auditModule `Q484.TraceNext.Reindex
run_cmd Q484.Checker.auditModule `Q484.TraceNext.SingleCompression
run_cmd Q484.Checker.auditModule `Q484.TraceNext.SinglePresented
