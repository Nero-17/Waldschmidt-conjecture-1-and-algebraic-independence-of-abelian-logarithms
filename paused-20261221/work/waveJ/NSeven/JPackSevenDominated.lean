import JPackSevenKernel
open MeasureTheory Filter
namespace Q484.PackSeven

theorem bounded_convolution_deriv (ν : Measure ℝ) (φ φ' f : ℝ → ℝ)
    (x M M' : ℝ) (hφ : ∀ z, HasDerivAt φ (φ' z) z)
    (hc : Continuous φ') (hM : ∀ z, ‖φ z‖ ≤ M)
    (hM' : ∀ z, ‖φ' z‖ ≤ M') (hf : Integrable f ν) :
    HasDerivAt (fun t => ∫ y, φ (t - y) * f y ∂ν)
      (∫ y, φ' (x - y) * f y ∂ν) x := by
  have hcφ : Continuous φ :=
    continuous_iff_continuousAt.mpr (fun z => (hφ z).continuousAt)
  have hm (t : ℝ) : AEStronglyMeasurable (fun y => φ (t - y) * f y) ν :=
    (hcφ.comp ((continuous_const (y := t)).sub continuous_id)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun y => φ' (x - y) * f y) ν :=
    (hc.comp ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  have hi : Integrable (fun y => φ (x - y) * f y) ν := by
    apply (hf.norm.const_mul M).mono' (hm x)
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  refine convolution_deriv ν φ φ' f x 1 (fun y => M' * ‖f y‖) zero_lt_one hφ
    (Eventually.of_forall hm) hi hm' ?_ (hf.norm.const_mul M')
  filter_upwards with y
  intro t _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM' _) (norm_nonneg _)

end Q484.PackSeven
