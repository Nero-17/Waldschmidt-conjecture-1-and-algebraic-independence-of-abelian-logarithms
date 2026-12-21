import Mathlib
namespace Q484.OneEquation
theorem jPShiftDecayCast (R D : ℕ) (hd : 0 < D)
    (h : (R : ℝ) / D < 1 / 3) : R * 3 < D := by
  have hd' : (0 : ℝ) < D := by exact_mod_cast hd
  have h' := (div_lt_div_iff₀ hd' (by norm_num : (0 : ℝ) < 3)).mp h
  rw [one_mul] at h'
  exact_mod_cast h'
theorem jPShiftDecayBudget (T L c M G : ℕ) (hg : 0 < G)
    (h : (T : ℝ) * (L : ℝ)^c * ((M : ℝ) / G)^c < 1 / 3) :
    T * (L.choose c * M^c) * 3 < G^c := by
  apply jPShiftDecayCast _ _ (pow_pos hg c)
  have hc : (L.choose c : ℝ) ≤ (L : ℝ)^c := by
    exact_mod_cast Nat.choose_le_pow L c
  push_cast
  rw [div_pow, ← mul_div_assoc, mul_assoc] at h
  refine lt_of_le_of_lt ?_ h
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)) (by positivity)
end Q484.OneEquation
#print axioms Q484.OneEquation.jPShiftDecayBudget
