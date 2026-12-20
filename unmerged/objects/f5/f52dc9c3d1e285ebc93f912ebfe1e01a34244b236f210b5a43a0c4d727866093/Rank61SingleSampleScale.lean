import Q484.SignedFull.DirectPsiRowFieldSize
import Q484.Scales.CriterionBudget

namespace Q484.Signed.Direct
open Filter Q484.Scales Q484.Local Q484.Division

theorem rank61SingleSampleScale {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (k b a eF : ℕ) (BF : ℝ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    1 + Real.log ((m^k : ℕ) : ℝ) ≤ R ∧
    ∀ (F : Type) [Field F] [NumberField F],
      (Module.finrank ℚ F : ℝ) + rootDiscr F ≤ BF*(m:ℝ)^eF →
      ballThreshold F / Real.log 2 ≤ (m:ℝ)*R^(b+(a+1)+200) := by
  filter_upwards [scale.m_top.eventually (grid_size (k:=1) zero_lt_one k),
    (scale.U_R 1 1 zero_lt_one).def (show (0:ℝ) < 1/2 by norm_num),
    scale.m_top.eventually psiRowScale, scale.m_top.eventually (eventually_ge_atTop 1),
    psiRowFieldSize scale eF BF (le_refl 0)] with i size hu hs hm field
  intro m R
  have hr : 2 ≤ R := (hs 1 le_rfl).2.2
  constructor
  · have hU : (auxU 1 m:ℝ) ≤ 1/2*R := by
      simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_pos (smoothR_pos (seq i)),
        abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (auxU 1 (seq i)))] using hu
    have hm' : 0 < m := hm
    have hlog := Real.log_le_log (show 0 < ((m^k : ℕ):ℝ) by positivity)
      (Nat.cast_le (α:=ℝ) |>.mpr size)
    rw [Nat.cast_pow 2, Real.log_pow] at hlog
    have htwo : Real.log ((2:ℕ):ℝ) ≤ 1 := by
      norm_num
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have h := hlog.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) htwo)
    change Real.log ((m^k : ℕ):ℝ) ≤ (auxU 1 m:ℝ) at h
    linarith
  · intro F _ _ hf
    have h : ballThreshold F / Real.log 2 ≤ (m:ℝ) := by
      simpa only [precision,mul_zero,Real.rpow_zero,mul_one] using (field F hf).1
    exact h.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (one_le_two.trans hr)))

#print axioms rank61SingleSampleScale
end Q484.Signed.Direct
