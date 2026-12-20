import Q484.Main.WordFieldSize
import Q484.SignedFull.DirectPsiRowScale

namespace Q484.Signed.Direct
open Filter Q484.Scales Q484.Local Q484.Division

theorem psiRowFieldSize {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (eF : ℕ) (BF : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ∀ᶠ i in atTop,
    let m := seq i
    let P := precision α m (Δ i)
    ∀ (F : Type) [Field F] [NumberField F],
      (Module.finrank ℚ F : ℝ) + rootDiscr F ≤ BF*(m:ℝ)^eF →
      ballThreshold F / Real.log 2 ≤ P ∧
      ∀ a : ℝ, 0 ≤ a → ballThreshold F / Real.log 2 ≤ P*(smoothR m)^a := by
  filter_upwards [Q484.Main.word_field_size scale (k:=1) zero_lt_one eF BF,
    (scale.U_R 1 1 zero_lt_one).def zero_lt_one,
    scale.m_top.eventually psiRowScale, scale.D_top.eventually (eventually_ge_atTop 1)]
    with i field hu hs hΔ
  intro m P F _ _ hf
  obtain ⟨h200,_,hr⟩ := hs 1 le_rfl
  have h1 : 1 ≤ smoothR m := one_le_two.trans hr
  have hu' : (auxU 1 m:ℝ) ≤ smoothR m := by
    simpa only [Real.rpow_one,one_mul,Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg (auxU 1 (seq i)) : (0:ℝ) ≤ _),abs_of_pos (smoothR_pos (seq i))] using hu
  have hm : (m:ℝ) ≤ P := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (Nat.one_le_cast.mpr hΔ) (show 0 ≤ 2*α by positivity))
  have hrm : smoothR m ≤ (m:ℝ) := (by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ 200) :
      smoothR m ≤ smoothR m ^ 200).trans h200
  have h : ballThreshold F / Real.log 2 ≤ P := by
    rw [ballThreshold_binary]
    exact (field F hf).2.trans (hu'.trans (hrm.trans hm))
  exact ⟨h,fun a ha => h.trans (le_mul_of_one_le_right ((Nat.cast_nonneg m).trans hm)
    (Real.one_le_rpow h1 ha))⟩

#print axioms psiRowFieldSize
end Q484.Signed.Direct

