import Mathlib

namespace Q484.Signed.Direct

theorem psiUnitMul {K : Type*} [Field K] (φ : K →+* ℂ) (A B : PowerSeries K)
    {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ h, ‖φ (PowerSeries.coeff h A)‖ ≤ R^h)
    (hb : ∀ h, ‖φ (PowerSeries.coeff h B)‖ ≤ R^h) (h : ℕ) :
    ‖φ (PowerSeries.coeff h (A * B))‖ ≤ (2*R)^h := by
  rw [PowerSeries.coeff_mul, map_sum, mul_pow]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => R^h) ?_).trans ?_
  · intro ij hij
    have he : ij.1 + ij.2 = h := by simpa using hij
    rw [map_mul, norm_mul]
    refine (mul_le_mul (ha ij.1) (hb ij.2) (norm_nonneg _) (pow_nonneg hR _)).trans ?_
    rw [← pow_add, he]
  · have hcard : (h:ℝ)+1 ≤ (2:ℝ)^h := by
      exact_mod_cast (show h+1 ≤ 2^h from Nat.lt_two_pow_self)
    simpa using mul_le_mul_of_nonneg_right hcard (pow_nonneg hR h)

#print axioms psiUnitMul
end Q484.Signed.Direct
