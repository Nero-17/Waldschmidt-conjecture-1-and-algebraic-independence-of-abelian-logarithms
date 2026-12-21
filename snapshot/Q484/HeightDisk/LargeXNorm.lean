import Mathlib

namespace Q484.HeightDisk
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem largeXNorm (E : WeierstrassCurve K) (x y : K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (h : y^2 + E.a₁*x*y + E.a₃*y = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆)
    (hx : 1 < ‖x‖) : ‖y‖^2 = ‖x‖^3 := by
  have hx2 : ‖x‖ < ‖x‖^2 := by simpa using pow_lt_pow_right₀ hx (show 1 < (2:ℕ) by decide)
  have hx3 : ‖x‖^2 < ‖x‖^3 := pow_lt_pow_right₀ hx (by decide)
  have small {a b : K} (ha : ‖a‖ ≤ 1) : ‖a*b‖ ≤ ‖b‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg b) ha
  have hr : ‖E.a₂*x^2 + E.a₄*x + E.a₆‖ < ‖x^3‖ := by
    rw [norm_pow]
    apply lt_of_le_of_lt _ hx3
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    refine max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ?_ ((small h4).trans hx2.le))) (h6.trans (hx.trans hx2).le)
    exact (small h2).trans (norm_pow x 2).le
  have he : ‖y * (y + (E.a₁*x + E.a₃))‖ = ‖x‖^3 := by
    rw [show y * (y + (E.a₁*x + E.a₃)) = x^3 + (E.a₂*x^2 + E.a₄*x + E.a₆) by
      linear_combination h, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hr.ne',
      max_eq_left hr.le, norm_pow]
  rw [norm_mul] at he
  have hb := (IsUltrametricDist.norm_add_le_max (E.a₁*x) E.a₃).trans
    (max_le (small h1) (h3.trans hx.le))
  have hy : ‖x‖ < ‖y‖ := by
    by_contra! hy
    apply hx3.not_ge
    rw [← he, sq]
    exact mul_le_mul hy ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hy hb)) (norm_nonneg _) (norm_nonneg _)
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hb.trans_lt hy).ne',
      max_eq_left (hb.trans_lt hy).le] at he
  exact (sq _).trans he

#print axioms largeXNorm
end Q484.HeightDisk
