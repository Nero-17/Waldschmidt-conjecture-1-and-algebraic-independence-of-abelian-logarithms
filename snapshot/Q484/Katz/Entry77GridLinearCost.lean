import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Q484.Katz

theorem entry77GridLinearCost {C T : ℝ} (hC : 1 ≤ C) (hT : 0 ≤ T) :
    ∃ T' : ℝ, 0 ≤ T' ∧ ∀ (J₀ Dmax bits : ℕ) (P height : ℝ),
    0 ≤ P → 0 ≤ height → ∀ H : ℕ, (H:ℝ) ≤ C*(1+P+bits+J₀+Dmax) →
    ∀ B' z : ℕ, 1 ≤ B' → 0 < z → ∀ costT : ℝ,
    costT ≤ T*(1+(bits:ℝ)+height+(H:ℝ)+Dmax+J₀)*
        (1+Real.log (2+(H:ℝ)+Dmax+J₀)+Real.log z+Real.log B') →
    costT ≤ T'*(1+P+bits+height+Dmax+J₀)*
        (1+Real.log (2+P+bits+Dmax+J₀)+Real.log z+Real.log B') := by
  have hc : 0 < C := by linarith
  refine ⟨T*(C+1)*(C+2), by positivity, ?_⟩
  intro J₀ Dmax bits P height hP ht H hH B' z hB hz costT price
  have h₁ : 1+(bits:ℝ)+height+(H:ℝ)+Dmax+J₀ ≤
      (C+1)*(1+P+bits+height+Dmax+J₀) := by
    nlinarith [mul_nonneg hc.le ht]
  have h₂ : 2+(H:ℝ)+Dmax+J₀ ≤ (C+1)*(2+P+bits+Dmax+J₀) := by
    linarith
  have hz' := Real.log_nonneg (show (1:ℝ) ≤ z by exact_mod_cast (show 1 ≤ z from hz))
  have hb' := Real.log_nonneg (show (1:ℝ) ≤ B' by exact_mod_cast hB)
  have hp' := Real.log_nonneg (show (1:ℝ) ≤ 2+P+bits+Dmax+J₀ by linarith)
  have hh' := Real.log_nonneg (show (1:ℝ) ≤ 2+(H:ℝ)+Dmax+J₀ by linarith)
  have h₃ : 1+Real.log (2+(H:ℝ)+Dmax+J₀)+Real.log z+Real.log B' ≤
      (C+2)*(1+Real.log (2+P+bits+Dmax+J₀)+Real.log z+Real.log B') := by
    have hl := Real.log_le_log (by positivity) h₂
    rw [Real.log_mul (by positivity) (by positivity)] at hl
    have ha := Real.log_le_sub_one_of_pos (show 0 < C+1 by positivity)
    nlinarith [mul_nonneg hc.le hp', mul_nonneg hc.le hz', mul_nonneg hc.le hb']
  apply price.trans
  calc
    _ ≤ T*((C+1)*(1+P+bits+height+Dmax+J₀))*
        ((C+2)*(1+Real.log (2+P+bits+Dmax+J₀)+Real.log z+Real.log B')) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₁ hT) h₃ (by positivity) (by positivity)
    _ = _ := by ring

#print axioms entry77GridLinearCost
end Q484.Katz

