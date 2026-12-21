import JSGeoArchError
open NumberField
namespace Q484.Refs25

theorem unit_disk_product_re_error (z T : ℂ) (r : ℝ)
    (h : ‖z - 1‖ ≤ r) : |(z * T).re - T.re| ≤ r * ‖T‖ := by
  have he : (z * T).re - T.re = ((z - 1) * T).re := by rw [sub_mul, one_mul, Complex.sub_re]
  rw [he]
  simpa only [one_mul] using
    (Complex.abs_re_le_norm ((z - 1) * T)).trans
      ((norm_mul (z - 1) T).le.trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg T)))

theorem real_place_multiplier_nonzero {K : Type} [Field K] [NumberField K]
    (w₀ : InfinitePlace K) (hm : w₀.mult = 1)
    (ξ : K) (T : InfinitePlace K → ℂ) (r : InfinitePlace K → ℝ)
    (h₀ : ‖w₀.embedding ξ - 1‖ ≤ r w₀)
    (h : ∀ w : InfinitePlace K, w ≠ w₀ → ‖w.embedding ξ‖ ≤ r w)
    (gap : (∑ w : InfinitePlace K, (w.mult : ℝ) * r w * ‖T w‖) < |(T w₀).re|) :
    (∑ w : InfinitePlace K, (w.mult : ℝ) * (w.embedding ξ * T w).re) ≠ 0 := by
  have err : |(∑ w : InfinitePlace K, (w.mult : ℝ) * (w.embedding ξ * T w).re) -
      (T w₀).re| ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * r w * ‖T w‖ := by
    apply JSGeoArch_sum w₀
    · simpa only [hm, Nat.cast_one, one_mul] using
        unit_disk_product_re_error (w₀.embedding ξ) (T w₀) (r w₀) h₀
    · intro w hw
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h w hw) (norm_nonneg _)
  intro hz
  rw [hz, zero_sub, abs_neg] at err
  exact (not_lt_of_ge err) gap

end Q484.Refs25

