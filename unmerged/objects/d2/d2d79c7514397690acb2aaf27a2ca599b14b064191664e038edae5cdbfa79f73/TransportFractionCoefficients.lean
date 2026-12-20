import Q484.SingleCrystal.TransportPowerKillPoly
import Q484.CrystalFull.TransportChartFractions
namespace Q484.Crystal
open Filter MvPolynomial
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  {ι σ : Type*} {p r : ℕ}
theorem transport_fraction_coefficients [Finite ι] (hp : p.Prime) (hq : 1 < p^r)
    (u v : ι → MvPolynomial σ (traceTransportBall K))
    (h : ∀ i j, ‖((u i).coeff j : K) - ((v i).coeff j : K)‖ < 1)
    (hv : ∀ i j, (v i).coeff j ^ (p^r) - (v i).coeff j ∈ Ideal.span {(p:traceTransportBall K)}) :
    ∀ᶠ n : ℕ in atTop, ∀ i j, (v i).coeff j - (u i).coeff j ^ (p^(r*n)) ∈
      Ideal.span {(p:traceTransportBall K)} := by
  classical
  let T := Σ i : ι, ↥((u i).support ∪ (v i).support)
  have ht := Q484.SingleCrystal.transportPowerKillFinite (ι := T) hp hq
    (fun t => (u t.1).coeff t.2.val) (fun t => (v t.1).coeff t.2.val)
    (fun t => h t.1 t.2.val)
  filter_upwards [ht] with n hn i j
  let π := Ideal.Quotient.mk (Ideal.span {(p:traceTransportBall K)})
  have fixed : π ((v i).coeff j) ^ (p^r) = π ((v i).coeff j) := by
    rw [← map_pow]
    exact Ideal.Quotient.eq.mpr (hv i j)
  have all (m : ℕ) : π ((v i).coeff j) ^ ((p^r)^m) = π ((v i).coeff j) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,pow_mul,ih,fixed]
  rw [pow_mul]
  by_cases hj : j ∈ (u i).support ∪ (v i).support
  · apply Ideal.Quotient.eq.mp
    exact (all n).symm.trans ((map_pow π _ _).symm.trans (Ideal.Quotient.eq.mpr (hn ⟨i,j,hj⟩)).symm)
  · simp only [Finset.mem_union,not_or,mem_support_iff,not_not] at hj
    rw [hj.1,hj.2,zero_pow (pow_pos (by omega : 0 < p^r) n).ne',sub_zero]
    exact Ideal.zero_mem _
#print axioms transport_fraction_coefficients
end Q484.Crystal
