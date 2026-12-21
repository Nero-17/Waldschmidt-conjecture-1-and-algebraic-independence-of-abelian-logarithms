import JPackSevenMixedKernel
open MeasureTheory
namespace Q484.PackSeven
noncomputable section

def smoothOp (φ f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ y, φ (t-y) * f y

theorem smoothOp_swap (φ g : ℝ → ℝ) (t : ℝ) :
    smoothOp φ g t = smoothOp g φ t := by
  unfold smoothOp
  rw [← integral_sub_left_eq_self (fun y : ℝ => φ (t-y) * g y) volume t]
  apply integral_congr_ae
  filter_upwards with y
  rw [sub_sub_cancel, mul_comm]

theorem smoothOp_deriv (φ f : ℝ → ℝ) (hφ : Integrable φ)
    (hf : ContDiff ℝ 1 f) (hcf : HasCompactSupport f) :
    deriv (smoothOp φ f) = smoothOp φ (deriv f) := by
  rw [show smoothOp φ f = smoothOp f φ from funext (smoothOp_swap φ f)]
  funext x
  rw [smoothOp_swap φ (deriv f) x]
  exact (compact_convolution_deriv volume f φ x hf hcf hφ).deriv

theorem smoothOp_contract (φ g : ℝ → ℝ) (hφ : Integrable φ)
    (hm : (∫ y, ‖φ y‖) ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) (x : ℝ) :
    ‖smoothOp φ g x‖ ≤ 1 := by
  rw [smoothOp_swap]
  unfold smoothOp
  refine (norm_integral_le_of_norm_le hφ.norm ?_).trans hm
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hg _)

theorem smoothOp_iterate_bound (φ f : ℝ → ℝ) (q : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hm : (∫ y, ‖φ y‖) ≤ 1) (hD : (∫ y, ‖deriv φ y‖) ≤ B)
    (hf : ∀ x, ‖f x‖ ≤ 1)
    (hint : ∀ j < q, ∀ k ≤ j, Integrable (iteratedDeriv k ((smoothOp φ)^[j] f)))
    (hs : ∀ j < q, ∀ k < j, ContDiff ℝ 1 (iteratedDeriv k ((smoothOp φ)^[j] f)) ∧
      HasCompactSupport (iteratedDeriv k ((smoothOp φ)^[j] f))) :
    ∀ j ≤ q, ∀ k ≤ j, ∀ x, ‖iteratedDeriv k ((smoothOp φ)^[j] f) x‖ ≤ B^k := by
  have hi : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hc
  have hcomm (j : ℕ) (hj : j < q) : ∀ k ≤ j,
      iteratedDeriv k ((smoothOp φ)^[j+1] f) =
        smoothOp φ (iteratedDeriv k ((smoothOp φ)^[j] f)) := by
    intro k
    induction k with
    | zero => intro _; simp only [iteratedDeriv_zero, Function.iterate_succ_apply']
    | succ k ih =>
      intro hk
      rw [iteratedDeriv_succ, ih (Nat.le_of_succ_le hk), iteratedDeriv_succ]
      exact smoothOp_deriv φ _ hi (hs j hj k hk).1 (hs j hj k hk).2
  intro j
  induction j with
  | zero =>
    intro _ k hk x
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simpa using hf x
  | succ j ih =>
    intro hj k hk x
    have hprev := ih (Nat.le_of_succ_le hj)
    cases k with
    | zero =>
      rw [iteratedDeriv_zero, pow_zero, Function.iterate_succ_apply']
      exact smoothOp_contract φ _ hi hm
        (fun y => by simpa only [iteratedDeriv_zero, pow_zero] using hprev 0 (Nat.zero_le j) y) x
    | succ k =>
      have hkj := Nat.le_of_succ_le_succ hk
      rw [iteratedDeriv_succ, hcomm j hj k hkj, pow_succ' B k]
      exact scaled_compact_deriv_bound φ _ x B (B^k) hφ hc (hint j hj k hkj)
        (pow_nonneg hB k) (hprev k hkj) hD

end
end Q484.PackSeven

