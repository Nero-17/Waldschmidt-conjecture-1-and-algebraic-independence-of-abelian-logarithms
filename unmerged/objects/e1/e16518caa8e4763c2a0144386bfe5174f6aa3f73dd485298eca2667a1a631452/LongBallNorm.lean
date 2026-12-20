import Mathlib

namespace Q484.Height
variable {L : Type} [NormedField L] [IsUltrametricDist L]

private theorem long_ball_dom {a b : L} (h : ‖b‖ < ‖a‖) : ‖a+b‖ = ‖a‖ := by
  refine le_antisymm ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl h.le)) ?_
  have t := IsUltrametricDist.norm_add_le_max (a+b) (-b)
  rw [add_neg_cancel_right,norm_neg] at t
  exact (le_max_iff.mp t).resolve_right (not_le.mpr h)

theorem long_ball_norm (E : WeierstrassCurve L)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (x y : L) (he : E.toAffine.Equation x y) (hx : 1 < ‖x‖) :
    y ≠ 0 ∧ 0 < ‖x/y‖ ∧ ‖x/y‖ < 1 ∧ ‖1/y‖ = ‖x/y‖^3 ∧ ‖x‖*‖x/y‖^2 = 1 := by
  have hx0 := zero_lt_one.trans hx
  have hx2 : ‖x‖ < ‖x‖^2 := by nlinarith
  have hx3 : ‖x‖^2 < ‖x‖^3 := by rw [pow_succ]; exact lt_mul_of_one_lt_right (by positivity) hx
  have eq : y^2 + (E.a₁*x + E.a₃)*y = x^3 + (E.a₂*x^2 + E.a₄*x + E.a₆) := by
    linear_combination (E.toAffine.equation_iff ..).mp he
  have small : ‖E.a₂*x^2 + E.a₄*x + E.a₆‖ < ‖x^3‖ := by
    rw [norm_pow]
    refine lt_of_le_of_lt ?_ hx3
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) (h6.trans (hx.trans hx2).le))
    · rw [norm_mul,norm_pow]
      exact mul_le_of_le_one_left (by positivity) h2
    · rw [norm_mul]
      exact (mul_le_of_le_one_left hx0.le h4).trans hx2.le
  have hb : ‖E.a₁*x+E.a₃‖ ≤ ‖x‖ := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (h3.trans hx.le))
    rw [norm_mul]
    exact mul_le_of_le_one_left hx0.le h1
  have val := congrArg norm eq
  rw [long_ball_dom small,norm_pow] at val
  have hy : ‖x‖ < ‖y‖ := by
    by_contra! h
    have t := IsUltrametricDist.norm_add_le_max (y^2) ((E.a₁*x+E.a₃)*y)
    rw [val,norm_pow,norm_mul] at t
    exact hx3.not_ge (t.trans (max_le (pow_le_pow_left₀ (norm_nonneg _) h 2)
      (by rw [sq]; exact mul_le_mul hb h (norm_nonneg _) hx0.le)))
  have hy0 := hx0.trans hy
  have low : ‖(E.a₁*x+E.a₃)*y‖ < ‖y^2‖ := by
    rw [norm_mul,norm_pow,sq]
    exact mul_lt_mul_of_pos_right (hb.trans_lt hy) hy0
  rw [long_ball_dom low,norm_pow] at val
  rw [norm_div,norm_div,norm_one]
  refine ⟨norm_pos_iff.mp hy0,div_pos hx0 hy0,(div_lt_one hy0).mpr hy,?_,?_⟩
  · rw [div_pow,← val]
    field_simp
  · rw [div_pow,val]
    field_simp
#print axioms long_ball_norm
end Q484.Height
