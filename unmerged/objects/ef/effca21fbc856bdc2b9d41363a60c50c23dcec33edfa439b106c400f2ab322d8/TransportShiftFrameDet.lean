import Q484.CrystalFull.TransportShiftTriangle
import Q484.Crystal.TraceTransportEndpoints
namespace Q484.Crystal
open MvPowerSeries
variable {K : Type} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
theorem transport_shift_frame_det (q : ℕ)
    (M : Fin 5 → Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K))
    (P B : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K))
    (tr : ∀ i, (M i).trace = 0)
    (p0 : P.map constantCoeff = 1) (pb : P * B = 1)
    (dp : ∀ i, P.map (pderiv i) = M i * P)
    (bnd : ∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 ((q:ℝ) * d.degree) ∧
      ‖coeff d (B i j)‖ ≤ max 1 ((q:ℝ) * d.degree))
    (g : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1} → K)
    (s t : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1}) :
    (transportShiftFrame P B g s t).det = 1 := by
  have d (z : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1}) : (P.map (traceTransportValue z.val)).det = 1 := by
    obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun i => ‖z.val i‖) Finset.univ_nonempty
    exact trace_transport_det_value P z.val (fun i j => trace_transport_summable q _
      (fun l => (bnd i j l).1) _ _ (z.property a) (fun i => ha i (Finset.mem_univ _)))
      (trace_transport_det_mv M P dp p0 tr)
  have db := congrArg Matrix.det ((transport_shift_values q P B bnd t).1 pb)
  rw [Matrix.det_mul,d t,one_mul,Matrix.det_one] at db
  unfold transportShiftFrame
  simp only [Matrix.det_mul,trace_gauge_det,d s,db,one_mul]
#print axioms transport_shift_frame_det
end Q484.Crystal
