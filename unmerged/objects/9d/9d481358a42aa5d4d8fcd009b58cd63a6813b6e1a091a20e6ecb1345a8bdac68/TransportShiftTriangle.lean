import Q484.Crystal.TraceTransportGauge
import Q484.Crystal.TraceTransportEvaluate
namespace Q484.Crystal
open MvPowerSeries
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
local notation "Mat" => Matrix (Fin 2) (Fin 2)
noncomputable def transportShiftFrame (P B : Mat (MvPowerSeries (Fin 5) K)) (g : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1} → K)
    (s t : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1}) :=
  traceGauge (g s) * P.map (traceTransportValue s.val) *
    B.map (traceTransportValue t.val) * traceGauge (-g t)
variable (q : ℕ) (P B : Mat (MvPowerSeries (Fin 5) K))
    (pb : P * B = 1) (bp : B * P = 1)
    (bnd : ∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 ((q:ℝ) * d.degree) ∧
      ‖coeff d (B i j)‖ ≤ max 1 ((q:ℝ) * d.degree))
    (g : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1} → K)

include bnd in
theorem transport_shift_values (t : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1}) :
    (P * B = 1 → P.map (traceTransportValue t.val) * B.map (traceTransportValue t.val) = 1) ∧
    (B * P = 1 → B.map (traceTransportValue t.val) * P.map (traceTransportValue t.val) = 1) := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun i => ‖t.val i‖) Finset.univ_nonempty
  have ht (i) : ‖t.val i‖ ≤ ‖t.val a‖ := ha i (Finset.mem_univ _)
  have ps (i j : Fin 2) : Summable (traceTransportTerm t.val (P i j)) :=
    trace_transport_summable q _ (fun d => (bnd i j d).1) _ _ (t.property a) ht
  have bs (i j : Fin 2) : Summable (traceTransportTerm t.val (B i j)) :=
    trace_transport_summable q _ (fun d => (bnd i j d).2) _ _ (t.property a) ht
  unfold traceTransportValue
  constructor
  · intro h
    rw [← trace_transport_matrix_mul P B t.val ps bs,h,trace_transport_matrix_one]
  · intro h
    rw [← trace_transport_matrix_mul B P t.val bs ps,h,trace_transport_matrix_one]

include pb bp bnd in
theorem transport_shift_triangle (s t u : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1}) :
    transportShiftFrame P B g s t * transportShiftFrame P B g t u = transportShiftFrame P B g s u := by
  have h := (transport_shift_values q P B bnd t).2 bp
  unfold transportShiftFrame
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (traceGauge (-g t)),trace_gauge_neg_mul,Matrix.mul_one]
  rw [Matrix.mul_assoc _ (B.map (traceTransportValue t.val)),h,Matrix.mul_one]

include pb bp bnd in
theorem transport_shift_frame_inv (s t : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1}) :
    (transportShiftFrame P B g s t)⁻¹ = transportShiftFrame P B g t s := by
  apply Matrix.inv_eq_right_inv
  rw [transport_shift_triangle q P B pb bp bnd g s t s]
  unfold transportShiftFrame
  rw [Matrix.mul_assoc _ (P.map _), (transport_shift_values q P B bnd s).1 pb,
    Matrix.mul_one, trace_gauge_mul_neg]

include pb bp bnd in
theorem transport_shift_conjugate (s t u : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1}) (M N : Mat K)
    (eq : M * transportShiftFrame P B g s t = transportShiftFrame P B g s t * N) :
    (transportShiftFrame P B g s u)⁻¹ * M * transportShiftFrame P B g s u =
      (transportShiftFrame P B g t u)⁻¹ * N * transportShiftFrame P B g t u := by
  rw [transport_shift_frame_inv q P B pb bp bnd g s u,transport_shift_frame_inv q P B pb bp bnd g t u,
    ← transport_shift_triangle q P B pb bp bnd g s t u,Matrix.mul_assoc,
    ← Matrix.mul_assoc M,eq,← Matrix.mul_assoc,← Matrix.mul_assoc,
    transport_shift_triangle q P B pb bp bnd g u s t]
#print axioms transport_shift_triangle
#print axioms transport_shift_conjugate
end Q484.Crystal
