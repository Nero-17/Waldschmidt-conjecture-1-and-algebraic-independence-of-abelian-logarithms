import Mathlib

namespace Q484.Katz

/-- The Legendre vector field has invertible coefficient in the field,
including at dyadic places. -/
theorem entry77_D_unit26 {K : Type*} [NormedField K] [CharZero K]
    {a : K} (ha : a ≠ 0) (ha' : a ≠ 1) :
    0 < min ‖a‖ ‖a - 1‖ ∧
    ∀ x : K, ‖x - a‖ < min ‖a‖ ‖a - 1‖ →
      x ≠ 0 ∧ x ≠ 1 ∧ 2 * x * (x - 1) ≠ 0 ∧ IsUnit (2 * x * (x - 1)) := by
  refine ⟨lt_min (norm_pos_iff.mpr ha) (norm_pos_iff.mpr (sub_ne_zero.mpr ha')), ?_⟩
  intro x hx
  have h0 : x ≠ 0 := by
    intro e
    have h := lt_of_lt_of_le hx (min_le_left _ _)
    rw [e, zero_sub, norm_neg] at h
    exact lt_irrefl _ h
  have h1 : x ≠ 1 := by
    intro e
    have h := lt_of_lt_of_le hx (min_le_right _ _)
    rw [e, norm_sub_rev (1 : K) a] at h
    exact lt_irrefl _ h
  have hd : 2 * x * (x - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero h0) (sub_ne_zero.mpr h1)
  exact ⟨h0, h1, hd, isUnit_iff_ne_zero.mpr hd⟩

#print axioms entry77_D_unit26

end Q484.Katz
