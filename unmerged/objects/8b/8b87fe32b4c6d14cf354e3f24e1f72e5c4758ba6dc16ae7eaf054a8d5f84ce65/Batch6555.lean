import Q484.Checker.Tools
import Q484.General.RankWordRegister
import Q484.General.RawWordRegister
import Q484.General.ReceivingPolynomialChain
import Q484.General.ResidualGridRegister
import Q484.General.ResolvedFiber
import Q484.General.ResolvedRegisterData
import Q484.General.SampledCosetFamily
import Q484.General.SampledPolynomialChain
import Q484.General.SampledWordRegister
import Q484.General.SharedPolynomialLetter
import Q484.General.SharedRegister
import Q484.General.SharedShiftSum
import Q484.General.SharedWordRegister
import Q484.General.ShearedWordRegister
import Q484.General.SmallLiftRegister
import Q484.General.SmallLiftWordRegister
import Q484.General.Upper
import Q484.General.UpperRational
import Q484.General.VaryingBox
import Q484.General.VaryingCoset
import Q484.General.VaryingSampledRegisters
import Q484.General.WeightedApprox
import Q484.General.WeightedCosetFiber
import Q484.General.WeightedGrid
import Q484.General.WeightedGridRegister
import Q484.General.WeightedJetFiber
import Q484.General.WeightedRegisterFiber
import Q484.General.WholeWordRegister
import Q484.General.WordRegister
import Q484.Geometry.BostGrowth
import Q484.HeightComplex.ApproxFamily
import Q484.HeightComplex.BadAxes
import Q484.HeightComplex.BadDyadic
import Q484.HeightComplex.BadEventually
import Q484.HeightComplex.BadLift
import Q484.HeightComplex.BadOpen
import Q484.HeightComplex.ChartBudget
import Q484.HeightComplex.ChartBudgetScale
import Q484.HeightComplex.ChartScaled
import Q484.HeightComplex.DyadicActual
import Q484.HeightComplex.DyadicFamily
import Q484.HeightComplex.DyadicFrame
import Q484.HeightComplex.DyadicGeometry
import Q484.HeightComplex.DyadicMarked
import Q484.HeightComplex.DyadicModel
import Q484.HeightComplex.DyadicOutput
import Q484.HeightComplex.DyadicRescale
import Q484.HeightComplex.FactorMode
import Q484.HeightComplex.FactorModeBasis
import Q484.HeightComplex.FactorModeColumns
import Q484.HeightComplex.FactorModeElliptic
import Q484.HeightComplex.FactorModeGrid
import Q484.HeightComplex.FactorModeMatrix
import Q484.HeightComplex.FactorModePeriod
import Q484.HeightComplex.FactorModeSplit
import Q484.HeightComplex.FactorModeStopped
import Q484.HeightComplex.FactorModeTwist
import Q484.HeightComplex.FamilyDegree
import Q484.HeightComplex.FrameChain
import Q484.HeightComplex.FrameManyModel
import Q484.HeightComplex.FrameModel
import Q484.HeightComplex.GridNodeMass
import Q484.HeightComplex.GridSplitKer
import Q484.HeightComplex.JetAtChart
import Q484.HeightComplex.LaurentFamily
import Q484.HeightComplex.MarkedArchAddition
import Q484.HeightComplex.MarkedArchAdditionFull
import Q484.HeightComplex.MarkedArchDirection
import Q484.HeightComplex.MarkedArchLegendre
import Q484.HeightComplex.MarkedArchOneVariable
import Q484.HeightComplex.MarkedArchOrientation
import Q484.HeightComplex.MarkedCauchyDisc
import Q484.HeightComplex.MarkedCauchyGlobal
import Q484.HeightComplex.MarkedChartAdd
import Q484.HeightComplex.MarkedChartDeriv
import Q484.HeightComplex.MarkedChartDouble
import Q484.HeightComplex.MarkedChartLog
import Q484.HeightComplex.MarkedChartPackage
import Q484.HeightComplex.MarkedChartZeta
import Q484.HeightComplex.MarkedDlmfZeta
import Q484.HeightComplex.MarkedEllipticChart
import Q484.HeightComplex.MarkedFixedBetti
import Q484.HeightComplex.MarkedFixedKerJoint
import Q484.HeightComplex.MarkedOrdinary
import Q484.HeightComplex.MarkedPack
import Q484.HeightComplex.MarkedPhysicalGalois
import Q484.HeightComplex.MarkedPoly
import Q484.HeightComplex.MarkedRainerCompact
import Q484.HeightComplex.MarkedSelfArchBase
import Q484.HeightComplex.MarkedSelfArchCoords
import Q484.HeightComplex.MarkedSelfKernel
import Q484.HeightComplex.MarkedSigmaAdd
import Q484.HeightComplex.MarkedTaylorCoeff
import Q484.HeightComplex.MarkedTaylorUniform
import Q484.HeightComplex.MarkedTorBase
import Q484.HeightComplex.MarkedWpGlobal
import Q484.HeightComplex.MarkedZetaPrincipal
import Q484.HeightComplex.MarkedZetaRegular
import Q484.HeightComplex.ModeDataActual
import Q484.HeightComplex.ModeIdeal
import Q484.HeightComplex.ModeJet
import Q484.HeightComplex.ModeMatrix
import Q484.HeightComplex.ModeRows
import Q484.HeightComplex.PeriodDomain
import Q484.HeightComplex.PeriodTruncation
import Q484.HeightComplex.PointModel
import Q484.HeightComplex.PoleAxes
import Q484.HeightComplex.PoleFixedKtor
import Q484.HeightComplex.PoleGap
import Q484.HeightComplex.PoleGridGood
import Q484.HeightComplex.PoleMarks
import Q484.HeightComplex.PoleOrbit
import Q484.HeightComplex.PoleOrbitGood
import Q484.HeightComplex.PoleRootBaseDatum
import Q484.HeightComplex.PoleRootBasis
import Q484.HeightComplex.PoleRootBasisKer
import Q484.HeightComplex.PoleRootCenter
import Q484.HeightComplex.PoleRootDatum
import Q484.HeightComplex.PoleRootDatumKer
import Q484.HeightComplex.PoleRootFibre
import Q484.HeightComplex.PoleRootGlobalDatum
import Q484.HeightComplex.PoleRootKtor
import Q484.HeightComplex.PoleSectionSame
import Q484.HeightComplex.PoleTorAllChord
import Q484.HeightComplex.PoleTorChord
import Q484.HeightComplex.PoleTorGauss
import Q484.HeightComplex.PoleTorGaussFirst
import Q484.HeightComplex.PoleTorReceive
set_option maxHeartbeats 0
run_cmd Q484.Checker.auditModule `Q484.General.RankWordRegister
run_cmd Q484.Checker.auditModule `Q484.General.RawWordRegister
run_cmd Q484.Checker.auditModule `Q484.General.ReceivingPolynomialChain
run_cmd Q484.Checker.auditModule `Q484.General.ResidualGridRegister
run_cmd Q484.Checker.auditModule `Q484.General.ResolvedFiber
run_cmd Q484.Checker.auditModule `Q484.General.ResolvedRegisterData
run_cmd Q484.Checker.auditModule `Q484.General.SampledCosetFamily
run_cmd Q484.Checker.auditModule `Q484.General.SampledPolynomialChain
run_cmd Q484.Checker.auditModule `Q484.General.SampledWordRegister
run_cmd Q484.Checker.auditModule `Q484.General.SharedPolynomialLetter
run_cmd Q484.Checker.auditModule `Q484.General.SharedRegister
run_cmd Q484.Checker.auditModule `Q484.General.SharedShiftSum
run_cmd Q484.Checker.auditModule `Q484.General.SharedWordRegister
run_cmd Q484.Checker.auditModule `Q484.General.ShearedWordRegister
run_cmd Q484.Checker.auditModule `Q484.General.SmallLiftRegister
run_cmd Q484.Checker.auditModule `Q484.General.SmallLiftWordRegister
run_cmd Q484.Checker.auditModule `Q484.General.Upper
run_cmd Q484.Checker.auditModule `Q484.General.UpperRational
run_cmd Q484.Checker.auditModule `Q484.General.VaryingBox
run_cmd Q484.Checker.auditModule `Q484.General.VaryingCoset
run_cmd Q484.Checker.auditModule `Q484.General.VaryingSampledRegisters
run_cmd Q484.Checker.auditModule `Q484.General.WeightedApprox
run_cmd Q484.Checker.auditModule `Q484.General.WeightedCosetFiber
run_cmd Q484.Checker.auditModule `Q484.General.WeightedGrid
run_cmd Q484.Checker.auditModule `Q484.General.WeightedGridRegister
run_cmd Q484.Checker.auditModule `Q484.General.WeightedJetFiber
run_cmd Q484.Checker.auditModule `Q484.General.WeightedRegisterFiber
run_cmd Q484.Checker.auditModule `Q484.General.WholeWordRegister
run_cmd Q484.Checker.auditModule `Q484.General.WordRegister
run_cmd Q484.Checker.auditModule `Q484.Geometry.BostGrowth
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.ApproxFamily
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.BadAxes
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.BadDyadic
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.BadEventually
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.BadLift
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.BadOpen
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.ChartBudget
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.ChartBudgetScale
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.ChartScaled
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.DyadicActual
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.DyadicFamily
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.DyadicFrame
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.DyadicGeometry
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.DyadicMarked
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.DyadicModel
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.DyadicOutput
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.DyadicRescale
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.FactorMode
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.FactorModeBasis
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.FactorModeColumns
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.FactorModeElliptic
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.FactorModeGrid
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.FactorModeMatrix
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.FactorModePeriod
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.FactorModeSplit
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.FactorModeStopped
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.FactorModeTwist
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.FamilyDegree
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.FrameChain
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.FrameManyModel
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.FrameModel
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.GridNodeMass
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.GridSplitKer
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.JetAtChart
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.LaurentFamily
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedArchAddition
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedArchAdditionFull
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedArchDirection
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedArchLegendre
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedArchOneVariable
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedArchOrientation
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedCauchyDisc
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedCauchyGlobal
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedChartAdd
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedChartDeriv
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedChartDouble
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedChartLog
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedChartPackage
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedChartZeta
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedDlmfZeta
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedEllipticChart
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedFixedBetti
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedFixedKerJoint
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedOrdinary
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedPack
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedPhysicalGalois
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedPoly
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedRainerCompact
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedSelfArchBase
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedSelfArchCoords
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedSelfKernel
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedSigmaAdd
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedTaylorCoeff
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedTaylorUniform
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedTorBase
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedWpGlobal
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedZetaPrincipal
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.MarkedZetaRegular
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.ModeDataActual
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.ModeIdeal
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.ModeJet
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.ModeMatrix
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.ModeRows
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PeriodDomain
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PeriodTruncation
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PointModel
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleAxes
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleFixedKtor
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleGap
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleGridGood
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleMarks
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleOrbit
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleOrbitGood
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleRootBaseDatum
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleRootBasis
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleRootBasisKer
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleRootCenter
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleRootDatum
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleRootDatumKer
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleRootFibre
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleRootGlobalDatum
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleRootKtor
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleSectionSame
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleTorAllChord
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleTorChord
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleTorGauss
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleTorGaussFirst
run_cmd Q484.Checker.auditModule `Q484.HeightComplex.PoleTorReceive
