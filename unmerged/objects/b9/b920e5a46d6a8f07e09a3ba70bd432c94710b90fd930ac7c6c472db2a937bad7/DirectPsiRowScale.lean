import Q484.Scales.Simultaneous
namespace Q484.Signed.Direct
open Q484.Scales Filter
set_option maxRecDepth 12000

theorem psiRowScale : ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
    (smoothR m)^200 ≤ (m:ℝ) ∧ ⌈(smoothR m)^31⌉₊^2 ≤ m^(2*r) ∧ 2 ≤ smoothR m := by
  have ho := exp_little (F := smoothR) (G := fun m => (m:ℝ))
    (Eventually.of_forall smoothR_pos) tendsto_natCast_atTop_atTop smooth_log_nat
    ((200 : ℕ) : ℝ) zero_lt_one
  filter_upwards [ho.def zero_lt_one, smooth_top.eventually (eventually_ge_atTop 2),
    eventually_gt_atTop 0] with m hm hr hm0
  have h1 : 1 ≤ smoothR m := by linarith
  have h200 : (smoothR m)^200 ≤ (m:ℝ) := by
    simpa only [Real.rpow_natCast,Real.rpow_one,one_mul,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (smoothR_pos m).le 200),abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)] using hm
  have hc : ⌈(smoothR m)^31⌉₊ ≤ m :=
    Nat.ceil_le.mpr ((pow_le_pow_right₀ h1 (by decide : 31 ≤ 200)).trans h200)
  intro r hr'
  exact ⟨h200,(Nat.pow_le_pow_left hc 2).trans (Nat.pow_le_pow_right hm0 (by omega)),hr⟩

#print axioms psiRowScale
end Q484.Signed.Direct

