import JQGeoIdealMultiplier
open NumberField
namespace Q484.Refs25

theorem half_disk_product_re (z T : ℂ) (r : ℝ)
    (h : ‖z - 1 / 2‖ ≤ r) :
    |2 * (z * T).re - T.re| ≤ 2 * r * ‖T‖ := by
  have he : 2 * (z * T).re - T.re =
      2 * ((z - 1 / 2) * T).re := by
    rw [sub_mul, Complex.sub_re]
    norm_num [Complex.mul_re, div_eq_mul_inv] <;> ring
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * ‖(z - 1 / 2) * T‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ = 2 * ‖z - 1 / 2‖ * ‖T‖ := by rw [norm_mul, mul_assoc]
    _ ≤ 2 * r * ‖T‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (by norm_num)) (norm_nonneg _)

theorem JSGeoArch_sum {ι : Type*} [Fintype ι]
    (i₀ : ι) (a b : ι → ℝ) (T : ℝ)
    (h₀ : |a i₀ - T| ≤ b i₀)
    (h : ∀ i ≠ i₀, |a i| ≤ b i) :
    |(∑ i, a i) - T| ≤ ∑ i, b i := by
  classical
  have he : (∑ i, a i) - T = ∑ i, (a i - if i = i₀ then T else 0) := by
    rw [Finset.sum_sub_distrib]
    simp
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  by_cases hi : i = i₀
  · subst i
    simpa using h₀
  · simpa [hi] using h i hi

theorem multiplier_real_part_error {K : Type} [Field K] [NumberField K]
    (w₀ : InfinitePlace K) (hm : w₀.mult = 2)
    (ξ : K) (T : InfinitePlace K → ℂ) (r : InfinitePlace K → ℝ)
    (h₀ : ‖w₀.embedding ξ - 1 / 2‖ ≤ r w₀)
    (h : ∀ w : InfinitePlace K, w ≠ w₀ → ‖w.embedding ξ‖ ≤ r w) :
    |(∑ w : InfinitePlace K, (w.mult : ℝ) * (w.embedding ξ * T w).re) - (T w₀).re| ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * r w * ‖T w‖ := by
  apply JSGeoArch_sum w₀
  · simpa only [hm, Nat.cast_ofNat] using half_disk_product_re (w₀.embedding ξ) (T w₀) (r w₀) h₀
  · intro w hw
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h w hw) (norm_nonneg _)
#print axioms multiplier_real_part_error
end Q484.Refs25
