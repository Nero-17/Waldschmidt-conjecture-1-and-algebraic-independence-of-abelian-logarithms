import Q484.Crystal.TraceTransportSolution
import Q484.Crystal.TraceTransportDet
import Q484.Crystal.TraceTransportDetValue

namespace Q484.Crystal
open MvPowerSeries

theorem n22_transport_on_ball {σ K : Type*} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [Fintype σ] (q : ℕ) (hq : 1 < q)
    (M : σ → Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (F : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (V : Matrix (Fin 2) (Fin 2) K)
    (prod : V * F.map constantCoeff = (q : K) • (1 : Matrix (Fin 2) (Fin 2) K))
    (hv : ∀ i j, ‖V i j‖ ≤ 1) (bound : ‖(q : K)⁻¹‖ ≤ (q : ℝ))
    (integral : ∀ i j d, ‖coeff d (F i j)‖ ≤ 1)
    (hM : ∀ i, (M i).trace = 0)
    (hF : ∀ i : σ, F.map (pderiv i) =
      (((q : MvPowerSeries σ K) * X i^(q-1)) • (M i).map (expand (σ := σ) (R := K) q (by omega))) * F - F * M i) :
    ∃ P R : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K),
      P.map constantCoeff = 1 ∧ R.map constantCoeff = 1 ∧ P * R = 1 ∧ R * P = 1 ∧
      (∀ i, P.map (pderiv i) = M i * P) ∧ (∀ i, R.map (pderiv i) = -(R * M i)) ∧
      F * P = P.map (expand (σ := σ) (R := K) q (by omega)) * (F.map constantCoeff).map C ∧
      P.det = 1 ∧
      ∀ (t : σ → K) (r : ℝ), r < 1 → (∀ i, ‖t i‖ ≤ r) →
        (∀ i j, Summable (traceTransportTerm t (P i j))) ∧
        (∀ i j, Summable (traceTransportTerm t (R i j))) ∧
        (P.map (fun f => ∑' d, traceTransportTerm t f d)).det = 1 := by
  obtain ⟨P, R, p0, r0, pr, rp, dp, dr, eqF, bounds⟩ :=
    trace_transport_solution q hq M F V prod hv bound integral hM hF
  have detP := trace_transport_det_mv M P dp p0 hM
  refine ⟨P, R, p0, r0, pr, rp, dp, dr, eqF, detP, ?_⟩
  intro t r hr ht
  have hp : ∀ i j, Summable (traceTransportTerm t (P i j)) :=
    fun i j => trace_transport_summable q (P i j) (fun d => (bounds i j d).1) t r hr ht
  exact ⟨hp, fun i j => trace_transport_summable q (R i j)
    (fun d => (bounds i j d).2) t r hr ht, trace_transport_det_value P t hp detP⟩

end Q484.Crystal
