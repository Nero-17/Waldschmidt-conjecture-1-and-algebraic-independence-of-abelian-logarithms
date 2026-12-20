import Q484.SignedFull.DirectPsiRawTailBudget
namespace Q484.Signed.Direct
open Filter Q484.Scales

theorem psiRawTailBudgetWide (p : ℕ) [Fact p.Prime] (b A : ℕ) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let recv := (m:ℝ)*R^(b+200)
    ∀ (D J bits : ℕ) (G : ℝ), G ≤ (9+(A:ℝ))*Real.log p →
    (D:ℝ) ≤ m*R^(b+7) → (J:ℝ) ≤ m*R^(b+7) → bits*Real.log 2 ≤ m*R^(b+7) →
    bits*Real.log 2 + (6*Real.log p)*D + J*(G+2*(6*Real.log p)+Real.log p) ≤
      recv*Real.log 2 := by
  filter_upwards [psiRawBudgetScale b 0,smooth_top.eventually (eventually_ge_atTop 1),
    smooth_top.eventually (eventually_ge_atTop ((22+(A:ℝ))*Real.log p))] with m h hr hR
  intro R recv D J bits G hg hd hj ht
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have hr0 : 0 < R := smoothR_pos m
  have hY : 0 ≤ recv := by unfold recv; positivity
  have hb : (m:ℝ)*R^(b+10) ≤ recv/16 :=
    (h D J bits 0 le_rfl hd hj (by rw [zero_add]; exact ht)).1
  have h₁ : (m:ℝ)*R^(b+7) ≤ (m:ℝ)*R^(b+10) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) (by positivity)
  have h₂ : (m:ℝ)*R^(b+7)*R ≤ (m:ℝ)*R^(b+10) := by
    rw [mul_assoc,← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) (by positivity)
  change (22+(A:ℝ))*Real.log p ≤ R at hR
  have hA := mul_nonneg (Nat.cast_nonneg A) hl
  have hd' := mul_le_mul (show 6*Real.log p ≤ R by linarith) hd (Nat.cast_nonneg _) hr0.le
  have hj' := (mul_le_mul_of_nonneg_left
    (show G+2*(6*Real.log p)+Real.log p ≤ R by linarith) (Nat.cast_nonneg J)).trans
    (mul_le_mul_of_nonneg_right hj hr0.le)
  have hh := mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) hY
  linarith only [hh,hY,hd',hj',ht,h₁,h₂,hb]


#print axioms psiRawTailBudgetWide
end Q484.Signed.Direct
