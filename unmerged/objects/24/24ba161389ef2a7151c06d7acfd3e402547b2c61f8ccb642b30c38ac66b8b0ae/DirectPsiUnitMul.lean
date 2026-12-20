import Mathlib

namespace Q484.Signed.Direct

theorem psiUnitMul {K : Type*} [Field K] (φ : K →+* ℂ) (A B : PowerSeries K)
    {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ h, ‖φ (PowerSeries.coeff h A)‖ ≤ R^h)
    (hb : ∀ h, ‖φ (PowerSeries.coeff h B)‖ ≤ R^h) (h : ℕ) :
    ‖φ (PowerSeries.coeff h (A * B))‖ ≤ (2*R)^h := by
  rw [PowerSeries.coeff_mul, map_sum, mul_pow]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.Nat.antidiagonal h, R^h := by
      refine Finset.sum_le_sum fun ij hij => ?_
      rw [map_mul, norm_mul]
      refine (mul_le_mul (ha ij.1) (hb ij.2) (norm_nonneg _) (pow_nonneg hR _)).trans ?_
      rw [← pow_add, Finset.mem_antidiagonal.mp hij]
    _ = ((h:ℝ)+1)*R^h := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show h+1 ≤ 2^h from Nat.lt_two_pow_self)) (pow_nonneg hR _)

#print axioms psiUnitMul
end Q484.Signed.Direct
