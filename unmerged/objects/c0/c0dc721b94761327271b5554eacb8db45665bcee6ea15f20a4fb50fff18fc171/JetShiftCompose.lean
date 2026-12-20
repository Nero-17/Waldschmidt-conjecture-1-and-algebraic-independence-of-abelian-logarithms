import Q484.HeightFull.HValueReceiveLaw
namespace Q484.HeightDisk
open Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
set_option maxHeartbeats 1800000

omit [CharZero K] [CompleteSpace K] [IsUltrametricDist K] in
theorem jetShift_zero_xyz (x y b : ℕ → K) (v : K) :
    jetShift x 0 = x ∧ jetShift y 0 = y ∧ jetShiftB b 0 v 0 = b 0 + v := by
  simp [jetShiftB,jetShift_at_zero]

private theorem sum_diag (f : ℕ × ℕ → K) (h : Summable f) :
    ∑' i, ∑' j, f (i,j) = ∑' n : ℕ, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, f ij := by
  let e : (Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  rw [← h.tsum_prod,← e.tsum_eq f]
  refine (h.comp_injective e.injective).tsum_sigma.trans ?_
  apply tsum_congr
  intro n
  rw [tsum_fintype]
  exact Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal n) f

private theorem major (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {u : K} (hu : ‖u‖ ≤ ((p:ℝ)^6)⁻¹) :
    Summable (fun j : ℕ => ((p:ℝ)^3)^j / ‖(j.factorial : K)‖ * ‖u‖^j) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hlt : (p:ℝ)^3 / (p:ℝ)⁻¹ * ‖u‖ < 1 := by
    rw [div_inv_eq_mul]
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (p : ℝ)^3 * p)).trans_lt ?_
    rw [← pow_succ, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ hp1 (by decide)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (summable_geometric_of_lt_one (by positivity) hlt)
  intro j
  rw [mul_pow,div_pow]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (hJet_factorial p K j)) (by positivity)
#print axioms jetShift_zero_xyz
end Q484.HeightDisk


