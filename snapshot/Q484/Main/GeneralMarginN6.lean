import Q484.Unnumbered.Common
import Q484.Unnumbered.Second

namespace Q484.Unnumbered
open Filter Topology

/-- Both budgets hold uniformly over all admissible dimensions and boxes.
The chosen length dominates every axis in the corresponding box. -/
theorem generalMarginN6 {D y row H : ℕ → ℝ} {A q L C₁ C₂ : ℝ} {u : ℕ}
    (hA : 1 ≤ A) (hsize : 4*(u:ℝ) ≤ A*(Real.log 2/40))
    (hq : 0 ≤ q) (hL : q < L)
    (hd : Tendsto D atTop atTop) (hy : Tendsto y atTop atTop)
    (hr : Tendsto (fun n => row n / Real.log (D n)) atTop (𝓝 0))
    (hs : Tendsto (fun n => Real.log (D n) / y n) atTop (𝓝 0))
    (hh : ∀ᶠ n in atTop, A * Real.log (H n) ≤ y n) :
    ∀ᶠ n in atTop, ∀ w : ℕ, w ≤ u → ∀ length : Fin w → ℝ,
      (∀ i, 1 ≤ length i) →
      ∃ B : ℝ, 1 ≤ B ∧ (∀ i, length i ≤ B) ∧ B ≤ ∏ i, length i ∧
        (Real.log (∏ i, length i) ≤ C₁*(1+row n) →
          (⌈D n⌉₊ : ℝ)^q * B^w ≤ Real.exp (L * Real.log (D n))) ∧
        (Real.log (∏ i, length i) ≤ C₂*(1+row n) + Real.log (H n) →
          (⌈D n⌉₊ : ℝ)^q * B^w ≤ Real.exp ((Real.log 2/40)*y n)) := by
  have hlim := Q484.Quant.side_limit (h := fun n => Real.log (H n))
    C₁ C₂ hA (Nat.cast_nonneg u) hsize hq hL hd hy hr hs hh
  filter_upwards [hlim, hd.eventually (eventually_gt_atTop 0)] with n hb hn
  intro w hw length hone
  have hp : 0 < (⌈D n⌉₊ : ℝ) := hn.trans_le (Nat.le_ceil _)
  have hprod : 1 ≤ ∏ i, length i := Finset.one_le_prod₀ (fun i _ => hone i)
  have hpos := zero_lt_one.trans_le hprod
  refine ⟨∏ i, length i, hprod, ?_, le_rfl, ?_, ?_⟩
  · intro i
    simpa only [one_mul] using common_length_bound (C := 1)
      (volume := ∏ j, length j) hone (by rw [one_mul]) i
  · intro h
    apply Q484.Quant.budget_of_log hp (pow_pos hpos w) (Real.exp_pos _)
    rw [Real.log_exp, Real.log_pow]
    apply le_trans _ hb.1
    rw [mul_assoc (u : ℝ) C₁]
    exact add_le_add le_rfl (mul_le_mul (Nat.cast_le.mpr hw) h
      (Real.log_nonneg hprod) (Nat.cast_nonneg _))
  · intro h
    apply Q484.Quant.budget_of_log hp (pow_pos hpos w) (Real.exp_pos _)
    rw [Real.log_exp, Real.log_pow]
    apply le_trans _ hb.2
    exact add_le_add le_rfl (mul_le_mul (Nat.cast_le.mpr hw) h
      (Real.log_nonneg hprod) (Nat.cast_nonneg _))

#print axioms generalMarginN6
end Q484.Unnumbered
