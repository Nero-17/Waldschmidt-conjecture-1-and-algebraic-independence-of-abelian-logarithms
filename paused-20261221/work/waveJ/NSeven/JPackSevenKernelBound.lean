import JPackSevenCompact
open MeasureTheory
namespace Q484.PackSeven

theorem compact_deriv_bound (φ f : ℝ → ℝ) (x B : ℝ)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hint : Integrable f)
    (hf : ∀ y, ‖f y‖ ≤ 1) (hB : (∫ y, ‖deriv φ y‖) ≤ B) :
    ‖deriv (fun t => ∫ y, φ (t-y) * f y) x‖ ≤ B := by
  rw [(compact_convolution_deriv volume φ f x hφ hc hint).deriv]
  have hi : Integrable (fun y => ‖deriv φ y‖) :=
    ((hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv).norm
  have he := integral_sub_left_eq_self (fun y => deriv φ (x-y) * f y) volume x
  rw [← he]
  simp only [sub_sub_cancel]
  refine (norm_integral_le_of_norm_le hi ?_).trans hB
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hf _)

end Q484.PackSeven
