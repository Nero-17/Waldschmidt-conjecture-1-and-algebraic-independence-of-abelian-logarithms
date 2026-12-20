import Q484.Scales.Paper
import Q484.PositiveSection.LetterAbsorb

namespace Q484.Height
open Q484.Scales Q484.PositiveSection Filter

theorem markedArchScale {m deg : ℕ → ℕ} (D : ℝ) (hD : 1 ≤ D) (h : PaperScale m deg) :
    ∀ a : ℕ, ∀ᶠ n in atTop, ∀ w : ℕ, 2 ≤ w →
      4*(D + Real.log (D * ((m n ^ a : ℕ):ℝ)^2)) ≤ smoothR (m n)^w := by
  intro a
  filter_upwards [h.m_top.eventually letterLogSmooth,
    h.m_top.eventually (eventually_gt_atTop 0),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop (8*D + 8*(a:ℝ)))]
    with n hl hm hr
  intro w hw
  change 8*D + 8*(a:ℝ) ≤ smoothR (m n) at hr
  have hR : 1 ≤ smoothR (m n) := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hd : 0 < D := by linarith
  have hx : 0 < (m n:ℝ) := Nat.cast_pos.mpr hm
  refine le_trans ?_ (pow_le_pow_right₀ hR hw)
  rw [Nat.cast_pow, Real.log_mul hd.ne' (by positivity),Real.log_pow,Real.log_pow]
  norm_num
  nlinarith only [Real.log_le_sub_one_of_pos hd,
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_right hr (smoothR_pos (m n)).le,
    mul_le_mul_of_nonneg_left hR hd.le]

#print axioms markedArchScale
end Q484.Height
