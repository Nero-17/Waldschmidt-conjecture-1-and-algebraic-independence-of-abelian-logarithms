import Q484.Unnumbered20.SecondNormJointN7
namespace Q484.Unnumbered20
theorem secondNormLocalBudgetN7 {K : Type*} [NormedField K]
    (p a j u : ℕ) (hp : 1 < p) (ha : a = p ^ j * u)
    (hpNorm : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (huNorm : ‖(u : K)‖ = 1)
    (scale : ℝ) (hj : (j : ℝ) * Real.logb 2 (p : ℝ) ≤ scale) :
    1 ≤ ‖(a : K)‖ * (2 : ℝ) ^ scale := by
  have hp₀ : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hp)
  have hpow : (p : ℝ) ^ j ≤ (2 : ℝ) ^ scale := by
    calc
      (p : ℝ) ^ j = (2 : ℝ) ^ ((j : ℝ) * Real.logb 2 (p : ℝ)) := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_natCast, Real.rpow_logb (by norm_num : (0 : ℝ) < 2)
            (by norm_num : (2 : ℝ) ≠ 1) hp₀]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hj
  rw [ha, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hpNorm, huNorm, mul_one, inv_pow]
  exact (inv_mul_cancel₀ (pow_ne_zero j hp₀.ne')).symm.le.trans
    (mul_le_mul_of_nonneg_left hpow (by positivity))
#print axioms secondNormLocalBudgetN7
end Q484.Unnumbered20
