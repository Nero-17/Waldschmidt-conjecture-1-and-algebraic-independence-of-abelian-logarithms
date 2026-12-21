import JPackSevenCompact
open MeasureTheory
namespace Q484.PackSeven

theorem scaled_compact_deriv_bound (φ f : ℝ → ℝ) (x B A : ℝ)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hint : Integrable f)
    (hA : 0 ≤ A) (hf : ∀ y, ‖f y‖ ≤ A) (hB : (∫ y, ‖deriv φ y‖) ≤ B) :
    ‖deriv (fun t => ∫ y, φ (t-y) * f y) x‖ ≤ B * A := by
  rw [(compact_convolution_deriv volume φ f x hφ hc hint).deriv]
  have hi : Integrable (fun y => ‖deriv φ y‖) :=
    ((hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv).norm
  have he := integral_sub_left_eq_self (fun y => deriv φ (x-y) * f y) volume x
  rw [← he]
  simp only [sub_sub_cancel]
  refine (norm_integral_le_of_norm_le (hi.mul_const A) ?_).trans ?_
  · filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hB hA

theorem mixed_kernel_bound (φ : ℝ → ℝ) (G : ℕ → ℝ → ℝ) (q : ℕ) (C η : ℝ)
    (hC : 0 ≤ C) (hη : 0 < η)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hB : (∫ y, ‖deriv φ y‖) ≤ C*q/η)
    (hinit : ∀ x, ‖G 0 x‖ ≤ 1)
    (hint : ∀ k, k < q → Integrable (G k))
    (hrec : ∀ k, k < q → ∀ x,
      G (k+1) x = deriv (fun t => ∫ y, φ (t-y) * G k y) x) :
    ∀ k ≤ q, ∀ x, ‖G k x‖ ≤ (C*q/η)^k := by
  intro k
  induction k with
  | zero => intro _ x; simpa using hinit x
  | succ k ih =>
    intro hk x
    rw [hrec k hk x, pow_succ' (C*(q : ℝ)/η) k]
    exact scaled_compact_deriv_bound φ (G k) x (C*q/η) ((C*q/η)^k) hφ hc
      (hint k hk) (by positivity) (ih (Nat.le_of_succ_le hk)) hB

end Q484.PackSeven
