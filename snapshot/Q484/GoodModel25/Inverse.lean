import Q484.Crystal.TraceTransportSolution
import Q484.Crystal.TraceTransportMatrix

namespace Q484.Crystal
open MvPowerSeries

set_option maxHeartbeats 2500000

/-- One formal pair works on all affine paths of integral slope.
Both evaluated products are identities, including away from the centre. -/
theorem goodModel25_inverse_affine {σ K : Type*} [Fintype σ]
    [NormedField K] [CompleteSpace K] [CharZero K] [IsUltrametricDist K]
    (q : ℕ) (hq : 1 < q)
    (M : σ → Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (F : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (V : Matrix (Fin 2) (Fin 2) K)
    (prod : V * F.map constantCoeff = (q : K) • (1 : Matrix (Fin 2) (Fin 2) K))
    (hv : ∀ i j, ‖V i j‖ ≤ 1) (bound : ‖(q : K)⁻¹‖ ≤ (q : ℝ))
    (integral : ∀ i j d, ‖coeff d (F i j)‖ ≤ 1)
    (hM : ∀ i, (M i).trace = 0)
    (hF : ∀ i : σ, F.map (pderiv i) =
      (((q : MvPowerSeries σ K) * X i^(q-1)) •
        (M i).map (expand (σ := σ) (R := K) q (by omega))) * F - F * M i) :
    ∃ P R : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K),
      P.map constantCoeff = 1 ∧ R.map constantCoeff = 1 ∧
      (∀ i, P.map (pderiv i) = M i * P) ∧ (∀ i, R.map (pderiv i) = -(R * M i)) ∧
      ∀ (a s : σ → K) (r : ℝ), r < 1 → (∀ i, ‖a i‖ ≤ r) → (∀ i, ‖s i‖ ≤ 1) →
      ∀ u : K, ‖u‖ < 1 →
        let t := fun i => a i + u * s i
        let ev := fun f : MvPowerSeries σ K => ∑' d, traceTransportTerm t f d
        (∀ i j, Summable (traceTransportTerm t (P i j))) ∧
        (∀ i j, Summable (traceTransportTerm t (R i j))) ∧
        P.map ev * R.map ev = 1 ∧ R.map ev * P.map ev = 1 := by
  obtain ⟨P,R,p0,r0,pr,rp,dp,dr,_,hb⟩ :=
    trace_transport_solution q hq M F V prod hv bound integral hM hF
  refine ⟨P,R,p0,r0,dp,dr,?_⟩
  intro a s r hr ha hs u hu
  let t := fun i => a i + u * s i
  have ht : ∀ i, ‖t i‖ ≤ max r ‖u‖ := by
    intro i
    apply (IsUltrametricDist.norm_add_le_max (a i) (u * s i)).trans
    rw [norm_mul]
    exact max_le_max (ha i) (mul_le_of_le_one_right (norm_nonneg _) (hs i))
  have hp : ∀ i j, Summable (traceTransportTerm t (P i j)) :=
    fun i j => trace_transport_summable q (P i j) (fun d => (hb i j d).1)
      t _ (max_lt hr hu) ht
  have hR : ∀ i j, Summable (traceTransportTerm t (R i j)) :=
    fun i j => trace_transport_summable q (R i j) (fun d => (hb i j d).2)
      t _ (max_lt hr hu) ht
  refine ⟨hp,hR,?_,?_⟩
  · exact (trace_transport_matrix_mul P R t hp hR).symm.trans
      (by rw [pr, trace_transport_matrix_one])
  · exact (trace_transport_matrix_mul R P t hR hp).symm.trans
      (by rw [rp, trace_transport_matrix_one])

end Q484.Crystal
