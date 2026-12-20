import Mathlib

namespace Q484.HeightDisk
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem chartNonzero (E : WeierstrassCurve K) (x y : K)
    (h3 : ‖E.a₃‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (he : y^2 + E.a₁*x*y + E.a₃*y = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆)
    (hw : ‖(-1 : K)/y‖ < 1) (hy : y ≠ 0) : -x/y ≠ 0 := by
  refine div_ne_zero (neg_ne_zero.mpr ?_) hy
  intro hx
  subst x
  simp at he
  rw [norm_div, norm_neg, norm_one, div_lt_iff₀ (norm_pos_iff.mpr hy), one_mul] at hw
  have ht := IsUltrametricDist.norm_add_le_max E.a₆ (-(E.a₃ * y))
  rw [← sub_eq_add_neg, ← he, add_sub_cancel_right, norm_pow, norm_neg, norm_mul] at ht
  exact (show ‖y‖ < ‖y‖ ^ 2 by nlinarith).not_ge
    (ht.trans (max_le (h6.trans hw.le) (mul_le_of_le_one_left (norm_nonneg _) h3)))

end Q484.HeightDisk
