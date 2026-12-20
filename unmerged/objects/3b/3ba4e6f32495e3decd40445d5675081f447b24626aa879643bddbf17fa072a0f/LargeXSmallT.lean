import Mathlib

namespace Q484.HeightDisk

theorem largeXSmallT {K : Type*} [NormedField K] {p : ℝ} (x y : K)
    (hp : 1 < p) (he : ‖y‖^2 = ‖x‖^3) (hx : p^12 ≤ ‖x‖) :
    y ≠ 0 ∧ ‖(-1 : K)/y‖ < 1 ∧ ‖-x/y‖ ≤ (p^6)⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hx1 : 1 < ‖x‖ := (one_lt_pow₀ hp (by decide : 12 ≠ 0)).trans_le hx
  have hy2 : 1 < ‖y‖^2 := he.symm ▸ one_lt_pow₀ hx1 (by decide : 3 ≠ 0)
  have hy : 1 < ‖y‖ := by nlinarith [norm_nonneg y]
  have hy0 := zero_lt_one.trans hy
  refine ⟨norm_pos_iff.mp hy0, ?_, ?_⟩
  · rwa [norm_div, norm_neg, norm_one, div_lt_iff₀ hy0, one_mul]
  rw [norm_div, norm_neg, ← one_div, div_le_div_iff₀ hy0 (by positivity), one_mul]
  have hs : (‖x‖ * p^6)^2 ≤ ‖y‖^2 := calc
    _ = ‖x‖^2 * p^12 := by ring
    _ ≤ ‖x‖^2 * ‖x‖ := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    _ = ‖y‖^2 := by rw [he]; ring
  exact le_of_sq_le_sq hs (norm_nonneg _)

end Q484.HeightDisk
