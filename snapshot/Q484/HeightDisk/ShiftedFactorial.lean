import Q484.HeightDisk.LongX
import Q484.Local.Factorial

namespace Q484.HeightDisk
open PowerSeries
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]

theorem shiftedFactorial (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K] (n : ℕ) :
    ‖((n+1).factorial : K)⁻¹‖ ≤ (p:ℝ)^n := by
  rw [Q484.Local.local_inverse_factorial_norm p K (n+1)]
  apply pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le)
  have h := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (Nat.succ_ne_zero n)
  have h1 : 0 < p - 1 := by have := hp.out.two_le; omega
  exact Nat.le_of_lt_succ ((Nat.le_mul_of_pos_left _ h1).trans_lt h)

theorem flowCoeff (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (T : PowerSeries K) (h0 : constantCoeff T = 1)
    (h : ∀ n : ℕ, ‖((n+1).factorial : K) * coeff n T‖ ≤ 1) :
    UnitBound (p:ℝ) T := by
  refine ⟨h0,fun n => ?_⟩
  have hn : ((n+1).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n+1)
  have he := mul_le_mul (shiftedFactorial (K := K) p n) (h n) (norm_nonneg _) (by positivity)
  rwa [← norm_mul, inv_mul_cancel_left₀ hn,mul_one] at he

theorem inverseW (W : PowerSeries K) (a₁ : K) (hw : UnitBound 1 W)
    (hw1 : coeff 1 W = a₁) :
    constantCoeff W⁻¹ = 1 ∧ (∀ n, ‖coeff n W⁻¹‖ ≤ 1) ∧ coeff 1 W⁻¹ = -a₁ := by
  have hi := hw.inv le_rfl
  refine ⟨hi.1,fun n => by simpa using hi.2 n,?_⟩
  have he : coeff 1 (W * W⁻¹) = 0 := by
    rw [PowerSeries.mul_inv_cancel W (by rw [hw.1]; exact one_ne_zero)]
    simp
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (f := fun i j => coeff i W * coeff j W⁻¹)] at he
  simp [Finset.sum_range_succ,coeff_zero_eq_constantCoeff_apply,hw.1,hi.1,hw1] at he
  linear_combination he

#print axioms flowCoeff
#print axioms inverseW
end Q484.HeightDisk
