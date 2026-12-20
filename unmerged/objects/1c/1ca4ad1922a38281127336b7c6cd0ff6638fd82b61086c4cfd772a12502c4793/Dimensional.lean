import Q484.Unnumbered.Budget
import Mathlib.Analysis.Real.Sqrt

namespace Q484.Unnumbered

noncomputable def dimensionalCost (b : ℕ) : ℝ :=
  max ((max 1 (Real.sqrt b)) ^ b) ((max 1 (2 / Real.sqrt 3)) ^ (b * b))

lemma dimensional_bounds {w b : ℕ} (h : w ≤ b) :
    (Real.sqrt b)^w ≤ dimensionalCost b ∧
    (2 / Real.sqrt 3)^(w*(w-1)/2) ≤ dimensionalCost b := by
  constructor
  · exact le_max_of_le_left ((pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right 1 _) _).trans
      (pow_le_pow_right₀ (le_max_left 1 _) h))
  · apply le_max_of_le_right
    have e : w*(w-1)/2 ≤ b*b :=
      (Nat.div_le_self _ _).trans (Nat.mul_le_mul h ((Nat.sub_le _ _).trans h))
    exact (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2 / Real.sqrt 3)
      (le_max_right 1 _) _).trans (pow_le_pow_right₀ (le_max_left 1 _) e)

#print axioms dimensional_bounds
end Q484.Unnumbered
