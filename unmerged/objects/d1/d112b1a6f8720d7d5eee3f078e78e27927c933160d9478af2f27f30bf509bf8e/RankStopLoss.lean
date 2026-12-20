import Q484.Scales.Base

namespace Q484.HeightFull
open Filter Asymptotics Q484.Scales

theorem rankStopLoss {b : ℕ} (hb : 0 < b) (j : ℕ → ℕ) :
    (∀ᶠ t in atTop, 1 ≤ (2:ℝ)^Scales.count b t (j t)) ∧
    ((fun t => Real.log ((2:ℝ)^Scales.count b t (j t))) =o[atTop]
      (fun t => Real.log (degree b t (j t):ℝ))) := by
  refine ⟨Eventually.of_forall (fun _ => one_le_pow₀ (by norm_num)), ?_⟩
  have hw : Tendsto (fun r => window b r (j r)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hs := step_pos hb (j r)
    simpa [window] using Nat.pow_le_pow_right hr (show 1 ≤ 4*b*step b (j r) from Nat.mul_pos (Nat.mul_pos (by decide) hb) hs)
  have hl : Tendsto (fun r => Real.log (window b r (j r) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hw)
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [tendsto_atTop.1 hl (Real.log 2 / ε)] with r hr
  have hy : Real.log 2 ≤ ε * Real.log (window b r (j r) : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hr
  simp only [degree, Nat.cast_pow, Real.log_pow, Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))]
  calc
    _ ≤ (Scales.count b r (j r) : ℝ) * (ε * Real.log (window b r (j r) : ℝ)) :=
      mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
    _ = ε * ((Scales.count b r (j r) : ℝ) * Real.log (window b r (j r) : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) hε.le

#print axioms rankStopLoss
end Q484.HeightFull
