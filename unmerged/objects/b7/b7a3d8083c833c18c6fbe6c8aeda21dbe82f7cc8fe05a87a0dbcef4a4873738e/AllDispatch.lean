import Q484.CMGrid25.Budget
import Q484.CMGrid25.Empty
import Q484.CMGrid25.ExcludeApprox
import Q484.CMGrid25.ExcludeApproxBudget
import Q484.CMGrid25.ExcludeDen
import Q484.CMGrid25.ExcludeDenominator
import Q484.CMGrid25.ExcludeMarked
import Q484.CMGrid25.ExcludePhysical
import Q484.CMGrid25.ExcludePolynomial
import Q484.CMGrid25.ExcludeRadii
import Q484.CMGrid25.ExcludeRegister
import Q484.CMGrid25.ExcludeSampled
import Q484.CMGrid25.ExcludeScaledStation
import Q484.CMGrid25.ExcludeSeries
import Q484.CMGrid25.ExcludeStation
import Q484.CMGrid25.FamilyModel
import Q484.CMGrid25.Geometry
import Q484.CMGrid25.GeometryKummer
import Q484.CMGrid25.GeometryRows
import Q484.CMGrid25.JetExclusion
import Q484.CMGrid25.ModelAction
import Q484.CMGrid25.ModelActualAction
import Q484.CMGrid25.ModelCoeffs
import Q484.CMGrid25.ModelDivisibleAction
import Q484.CMGrid25.ModelField
import Q484.CMGrid25.ModelFrame
import Q484.CMGrid25.ModelImage
import Q484.CMGrid25.ModelPhysical
import Q484.CMGrid25.ModelPoint
import Q484.CMGrid25.ModelReceive
import Q484.CMGrid25.OrbitChoice
import Q484.CMGrid25.OrbitCutoff
import Q484.CMGrid25.OrbitFieldCost
import Q484.CMGrid25.OrbitFieldWindow
import Q484.CMGrid25.OrbitGraph
import Q484.CMGrid25.OrbitParameters
import Q484.CMGrid25.OrbitRam
import Q484.CMGrid25.OrbitRank
import Q484.CMGrid25.OrbitScale
import Q484.CMGrid25.OrbitSelected
import Q484.CMGrid25.OrbitSelectedField
import Q484.CMGrid25.OrbitStopped
import Q484.CMGrid25.OrbitTotal
import Q484.CMGrid25.OrbitWindow
import Q484.CMGrid25.PadicModel
import Q484.CMGrid25.Physical
import Q484.CMGrid25.Stability
import Q484.CMGrid25.StoppedCM
import Q484.CMGrid25.Trace
import Q484.CMGrid25.Unified
import Q484.CMGrid25.UnifiedOrbit
import Q484.Moving25.ActualGrid
import Q484.Moving25.BaseWeight
import Q484.Moving25.FixedOperator
import Q484.Moving25.Grid
import Q484.Moving25.NodeHeight
import Q484.Moving25.Operator
import Q484.Moving25.Parameters
import Q484.Moving25.ParametersATG
import Q484.Moving25.Principal
import Q484.Moving25.Probe
import Q484.Moving25.Space
#print axioms Q484.Scales.marked_node_budget
#print axioms Q484.Signed.cm_empty_aeval
#print axioms Q484.Signed.cm_empty_pair_grids
#print axioms Q484.HeightGrid.approximate_grid_exclude_residual
#print axioms Q484.HeightGrid.approximate_grid_exclude
#print axioms Q484.HeightGrid.approximate_grid_exclude_budget_residual
#print axioms Q484.HeightGrid.approximate_grid_exclude_budget
#print axioms Q484.HeightGrid.station_prime_denominator
#print axioms Q484.HeightGrid.denominator_grid_exclude
#print axioms Q484.HeightGrid.marked_grid_exclude
#print axioms Q484.HeightGrid.physical_grid_exclude
#print axioms Q484.HeightGrid.polynomial_grid_exclude
#print axioms Q484.HeightGrid.gridRadii_nonneg
#print axioms Q484.HeightGrid.gridRadii_inl
#print axioms Q484.HeightGrid.gridRadii_inr
#print axioms Q484.HeightGrid.register_grid_exclude
#print axioms Q484.HeightGrid.sampled_station_grid_exclude
#print axioms Q484.HeightGrid.scaled_station_grid_exclude_residual
#print axioms Q484.HeightGrid.scaled_station_grid_exclude
#print axioms Q484.HeightGrid.marked_grid_exclude_budget
#print axioms Q484.HeightGrid.station_grid_exclude_residual
#print axioms Q484.HeightGrid.station_grid_exclude
#print axioms Q484.Signed.cm_family_model_grids
#print axioms Q484.Signed.cm_scaled_characters
#print axioms Q484.JointCrystal.cm_bertrand_kummer
#print axioms Q484.JointCrystal.cm_bertrand_rows
#print axioms Q484.Signed.cm_trace_of_jet_exclusion
#print axioms Q484.JointCrystal.cmPointEmbedding_injective
#print axioms Q484.JointCrystal.cmPointEmbedding_smul
#print axioms Q484.JointCrystal.cm_bertrand_end_action
#print axioms Q484.JointCrystal.cmActualPoint_smul
#print axioms Q484.JointCrystal.cm_bertrand_actual_action
#print axioms Q484.JointCrystal.cm_coeffs_mem
#print axioms Q484.JointCrystal.cm_bertrand_divisible_action
#print axioms Q484.JointCrystal.cm_finite_field
#print axioms Q484.Signed.cm_model_residual_grids
#print axioms Q484.Signed.cm_isog_coeffs
#print axioms Q484.Signed.cm_physical_model
#print axioms Q484.Signed.cm_model_elliptic
#print axioms Q484.Signed.cm_model_points
#print axioms Q484.Signed.cm_model_support
#print axioms Q484.Signed.cmModelReceive_apply
#print axioms Q484.Signed.cm_model_independent
#print axioms Q484.Height.orbit_choice
#print axioms Q484.Scales.cm_preceding_cutoff
#print axioms Q484.Height.cm_nodes_of_unramified
#print axioms Q484.Height.markedStage_stable_of_window_field
#print axioms Q484.Height.orbit_graph_bounds
#print axioms Q484.Height.orbit_window_parameters
#print axioms Q484.Height.nodes_of_ramification
#print axioms Q484.Height.orbit_rank
#print axioms Q484.Scales.orbit_pool_budget
#print axioms Q484.Scales.orbit_pool_budget_time
#print axioms Q484.Height.orbit_selected_sequence
#print axioms Q484.Height.cm_selected_field
#print axioms Q484.Height.stopped_stable_of_charts
#print axioms Q484.Height.orbit_total_sequence
#print axioms Q484.Height.stopped_stable_of_window_charts
#print axioms Q484.Signed.cm_padic_model_endpoint
#print axioms Q484.Signed.cm_physical_residual_grids
#print axioms Q484.Height.stopped_stable_of_nodes
#print axioms Q484.Signed.cm_residuals_of_stopped
#print axioms Q484.Signed.trace_iff_grid_exclusion
#print axioms Q484.Signed.cm_window_preceding
#print axioms Q484.Signed.cm_window_residual
#print axioms Q484.Signed.cm_residuals_at_paper_scale
#print axioms Q484.OnePlaceFull.fixedLettersActualGrid
#print axioms Q484.OnePlaceFull.eventualFixedBaseWeight
#print axioms Q484.OnePlaceFull.fixedMovingOperatorComparison
#print axioms Q484.OnePlaceFull.fixedMovingGridComparison
#print axioms Q484.OnePlaceFull.movingNodeHeight
#print axioms Q484.OnePlaceFull.movingAllNodeOperator
#print axioms Q484.OnePlaceFull.eventualFixedGridParameters
#print axioms Q484.OnePlaceFull.eventualFixedGridParametersATG
#print axioms Q484.CompareFull.principalMovingFromATG25
#print axioms Q484.Moving25.probeInputs25
#print axioms Q484.MovingCompare.selected_node_space_tests
