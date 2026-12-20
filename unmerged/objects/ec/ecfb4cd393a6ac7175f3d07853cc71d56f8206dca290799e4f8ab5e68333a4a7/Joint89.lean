import Q484.Curve.TraceRankDifferenceN7
import Q484.Curve.TraceStablePeriodRankN7
import Q484.Curve.TraceWeierstrassStableRankN7
import Q484.Eight3.ActualCharacters
import Q484.Eight3.ActualField
import Q484.Eight3.ActualIso
import Q484.Eight3.ActualIsoInput
import Q484.Eight3.ActualSigned
import Q484.Eight3.ActualSlope
import Q484.Eight3.AllCharacters
import Q484.Eight3.EntrySigned
import Q484.Eight3.EntrySlope
import Q484.Eight3.GeometricEndpoint
import Q484.Eight3.MatrixEntryEndpoint
import Q484.Eight3.PhysicalEndpoint
import Q484.Eight3.PhysicalFamily
import Q484.Eight3.PhysicalFrame
import Q484.Eq4Actual
import Q484.Eq4Orbit
import Q484.Eq4Period
import Q484.Eq4Stop
import Q484.MixedCostNew
import Q484.MixedJointNew
import Q484.MixedNormNew
import Q484.MixedThresholdNew
import Q484.MoveBudget
import Q484.MoveGrid
import Q484.MoveOperator
import Q484.MovePrecision
import Q484.MoveSpace
import Q484.Boundary25.Angles
import Q484.Boundary25.Errors
import Q484.Boundary25.Flux
import Q484.Boundary25.Words
import Q484.CMGrid25.Budget
import Q484.CMGrid25.Geometry
import Q484.CMGrid25.GeometryKummer
import Q484.CMGrid25.GeometryRows
import Q484.CMGrid25.JetExclusion
import Q484.CMGrid25.Physical
import Q484.CMGrid25.Stability
import Q484.CMGrid25.StoppedCM
import Q484.CMGrid25.Trace
import Q484.Charts25.CutoffBounds
import Q484.Charts25.Denom
import Q484.Charts25.Tubes
import Q484.Curve25.RankEvaluation
import Q484.Eight3.EntryIrr
import Q484.Eight3.PadicEntryEndpoint
import Q484.Eq4Basis
import Q484.FineBernardiIntegralRegulator
import Q484.FineIntegralGram
import Q484.FineTensorIntegralRegulator
import Q484.GoodModel25.Common
import Q484.GoodModel25.Connection
import Q484.GoodModel25.Cover
import Q484.GoodModel25.DetAffine
import Q484.GoodModel25.Functor
import Q484.GoodModel25.Inverse
import Q484.GoodModel25.Sections
import Q484.Local25.FactorEval
import Q484.Main.AllPlacesRank25
import Q484.Main.Introduction25
import Q484.Main.JointLogarithmsRank25
import Q484.Main.LogarithmsRankFromATG25
import Q484.MarkedActionJoint
import Q484.N7IntegralVector
import Q484.PencilCoordinates
import Q484.Rank.ClosurePositionActual
import Q484.Rank.HullCriterionActual
import Q484.Rank.LiftChoiceActual
import Q484.Rank.ProjectedActual
import Q484.Rank64IntegralBernardi
import Q484.Rank65BernardiVector
import Q484.Refs25.Isogeny
import Q484.Refs25.Normalization
import Q484.Refs25.Periods
import Q484.SamplingIncrement
import Q484.SamplingNode
import Q484.Spectral.ATGTriangle25
import Q484.Trace25.Common
import Q484.Trace25.Crit
import Q484.Unnumbered20.ExtensionActualNext
import Q484.Unnumbered20.FWScaleNext
import Q484.Unnumbered20.LatticeActualNext
import Q484.Unnumbered20.MinusActualNext
import Q484.Unnumbered20.RectIndexNext
import Q484.Unnumbered20.StructuralZeroNext
import Q484.Unnumbered20.SubActualNext
#print axioms Q484.Spectral.boundary25Vector_unit
#print axioms Q484.Spectral.boundary25Direction_apply
#print axioms Q484.Spectral.boundary25Vector_surj
#print axioms Q484.Spectral.boundary25Incoming_mem
#print axioms Q484.Spectral.boundary25Incoming_eq
#print axioms Q484.Spectral.boundary25Incoming_chamber
#print axioms Q484.Spectral.sjErrorsOnPorts
#print axioms Q484.Spectral.sjErrorsFixedExponent
#print axioms Q484.Spectral.sjATG71_of_plane25
#print axioms Q484.Crystal.NeroFirstCopy.firstSpectrumBoundary25
#print axioms Q484.Spectral.sjPortWordsBijective
#print axioms Q484.Scales.marked_node_budget
#print axioms Q484.Signed.cm_scaled_characters
#print axioms Q484.JointCrystal.cm_bertrand_kummer
#print axioms Q484.JointCrystal.cm_bertrand_rows
#print axioms Q484.Signed.cm_trace_of_jet_exclusion
#print axioms Q484.Signed.cm_physical_residual_grids
#print axioms Q484.Height.stopped_stable_of_nodes
#print axioms Q484.Signed.cm_residuals_of_stopped
#print axioms Q484.Signed.trace_iff_grid_exclusion
#print axioms Q484.PositiveSection.cutoff_uniform_bounds
#print axioms Q484.Charts25.chart_common_denominator
#print axioms Q484.Charts25.chartapprox_tubes
#print axioms Q484.Curve.rankEvaluationOfInverse
#print axioms Q484.Signed.cm_entry_irr
#print axioms Q484.Signed.cm_padic_entry_endpoint
#print axioms Q484.Main.eq4_basis_from_flat_cost
#print axioms Q484.Height.fineBernardiIntegralRegulator
#print axioms Q484.Height.fineIntegralGram
#print axioms Q484.Height.fineTensorIntegralRegulator
#print axioms Q484.Crystal.NeroFirstCopy.jointModelBasis25
#print axioms Q484.GoodModel25.shortConnection_trace
#print axioms Q484.GoodModel25.shortComparison_det
#print axioms Q484.Crystal.GoodModel25.powerLiftSquare
#print axioms Q484.Crystal.goodModel25_det_affine
#print axioms Q484.Crystal.GoodModel25.liftSquare
#print axioms Q484.Crystal.goodModel25_inverse_affine
#print axioms Q484.Crystal.NeroFirstCopy.firstManyJointBasis25
#print axioms Q484.Local.commonRightFactor_specialize
#print axioms Q484.Main.logarithmsRankFromATG25
#print axioms Q484.Main.introduction25
#print axioms Q484.Main.jointLogarithmsRank25
#print axioms Q484.Spectral.inputsFromATG25
#print axioms Q484.Height.markedActionJoint_scale
#print axioms Q484.Height.markedActionJoint
#print axioms Q484.HeightFull.n7IntegralVector
#print axioms Q484.Height.rank65DeRhamVector
#print axioms Q484.Main.closurePositionActual
#print axioms Q484.Rank.rational_rank_iff_conjugate_bound
#print axioms Q484.Rank.rational_tuple_conjugate_hull
#print axioms Q484.Rank.extension_lift_choice_actual
#print axioms Q484.Rank.waldschmidtAllSubgroups.intrinsic_projection
#print axioms Q484.HeightFull.rank64IntegralBernardi
#print axioms Q484.HeightFull.rank65BernardiVector
#print axioms Q484.Rank.d11MilneIsogenyFromSections25
#print axioms Q484.Refs25.normalization_iff_etaleAt
#print axioms Q484.Refs25.periods_of_compatible_embedding
#print axioms Q484.Height.ComplexFactor.samplingCorrection_apply
#print axioms Q484.Height.ComplexFactor.samplingIncrement
#print axioms Q484.Height.ComplexFactor.samplingNode
#print axioms Q484.Spectral.catOfTriangle25
#print axioms Q484.Spectral.extensionFromATG25
#print axioms Q484.Trace25.commonSamples
#print axioms Q484.CompareFull.jointComparison
#print axioms Q484.Main.heterogeneous_actual_next
#print axioms Q484.Unnumbered20.fwScaleNext
#print axioms Q484.Height.actual_integral_regulator_next
#print axioms Q484.Tensor.minusActualNext
#print axioms Q484.Tensor.rectIndexActualNext
#print axioms Q484.Rank.structural_zero_next
#print axioms Q484.Tensor.subActualNext

#print axioms Q484.Curve.rationalPointFiniteOfDescentN7
#print axioms Q484.Curve.traceStablePeriodRankN7
#print axioms Q484.Curve.trace_weierstrass_stable_rank_n7
#print axioms Q484.Signed.cm_actual_characters
#print axioms Q484.Signed.cm_pull_of_special_fibre
#print axioms Q484.Signed.cm_log_injective_mod_torsion
#print axioms Q484.Signed.cm_actual_iso_subspace
#print axioms Q484.Signed.cm_actual_iso_regulator
#print axioms Q484.Signed.cm_chart_torsion_kernel
#print axioms Q484.Signed.cm_actual_iso_chart_subspace
#print axioms Q484.Signed.cm_actual_signed_family
#print axioms Q484.Signed.cm_actual_slope_inputs
#print axioms Q484.Signed.cm_all_characters
#print axioms Q484.Signed.cm_entry_signed_family
#print axioms Q484.Signed.cm_entry_slope_inputs
#print axioms Q484.Signed.cm_geometric_endpoint
#print axioms Q484.Signed.cm_matrix_entry_endpoint
#print axioms Q484.Signed.cm_physical_endpoint
#print axioms Q484.Signed.cm_physical_finite_marks
#print axioms Q484.Signed.cm_physical_frame
#print axioms Q484.Main.eq4_actual_logarithms
#print axioms Q484.OneEquation.orbit_of_coordinate_bounds
#print axioms Q484.OneEquation.nonzero_of_sample_readout
#print axioms Q484.Main.period_real_coordinates
#print axioms Q484.Main.period_dual_readout
#print axioms Q484.NodeVary.eq4_stopped_orbit
#print axioms Q484.ReceivingFull.mixedCostOfComplexPlane
#print axioms Q484.Rank.jointFinalFromSpectrum
#print axioms Q484.QuantTheta.uniformNormDegreeBudget
#print axioms Q484.ReceivingFull.mixed_logarithm_degree_budget
#print axioms Q484.CompareFull.moving_joint_budget
#print axioms Q484.OnePlaceFull.moveGridSize
#print axioms Q484.OnePlaceFull.moveGridError
#print axioms Q484.Local.moving_corrected_operator
#print axioms Q484.CompareFull.moving_uniform_precision
#print axioms Q484.MovingCompare.moving_index_floor
#print axioms Q484.MovingCompare.moving_card_zero
