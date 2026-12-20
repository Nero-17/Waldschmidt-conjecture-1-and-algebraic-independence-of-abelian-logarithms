import Q484.SignedFull.DirectPsiRawTailBudget
namespace Q484.Signed.Direct
open Q484.Scales Filter

theorem psiRowM (m : ℕ) (R : ℝ) (b a : ℕ) (hr : 2 ≤ R) (hm : 1 ≤ m) :
    let recv := (m:ℝ)*R^(b+200)
    let cost := (m:ℝ)*R^(b+a+200)*R^70
    let M := (m:ℝ)*R^(b+a+271)
    0 ≤ recv ∧ 0 ≤ M ∧ cost ≤ M ∧ recv+R^192 ≤ M := by
  intro recv cost M
  have hr1 : 1 ≤ R := by linarith
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn : 0 ≤ recv := by unfold recv; positivity
  refine ⟨hn,by unfold M; positivity,?_,?_⟩
  · unfold cost M
    rw [mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega)) (by positivity)
  · have h : R^192 ≤ recv := (pow_le_pow_right₀ hr1 (show 192 ≤ b+200 by omega)).trans
      (le_mul_of_one_le_left (by positivity) hm1)
    calc
      _ ≤ recv * R := by nlinarith only [h,mul_le_mul_of_nonneg_left hr hn]
      _ = (m:ℝ)*R^(b+200+1) := by unfold recv; rw [pow_succ R (b+200),mul_assoc]
      _ ≤ M := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega)) (by positivity)

theorem psiRowM_precision {m Δ : ℕ → ℕ} (scale : PaperScale m Δ) (b a : ℕ)
    {α : ℝ} (hα : 0 < α) :
    ∀ᶠ i in atTop, (m i:ℝ)*smoothR (m i)^(b+a+271) ≤ precision α (m i) (Δ i) :=
  psiRawTailPrecision scale (b+a+71) hα

#print axioms psiRowM
#print axioms psiRowM_precision
end Q484.Signed.Direct
