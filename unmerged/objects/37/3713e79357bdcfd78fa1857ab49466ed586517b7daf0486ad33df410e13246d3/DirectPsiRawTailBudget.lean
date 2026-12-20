import Q484.SignedFull.DirectPsiRawBudgetScale
import Q484.Scales.Paper

namespace Q484.Signed.Direct
open Filter Q484.Scales

theorem psiRawTailSlope (p : ℕ) [Fact p.Prime] :
    (Real.log 24 + 6*Real.log p) + 2*(6*Real.log p) ≤ 24*Real.log p := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 24)
    (show (24:ℝ) ≤ (p:ℝ)^6 from (by norm_num : (24:ℝ) ≤ 2^6).trans
      (pow_le_pow_left₀ (by norm_num) hp _))
  rw [Real.log_pow] at h
  norm_num at h
  linarith

theorem psiRawTailBudget (p : ℕ) [Fact p.Prime] (b : ℕ) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let recv := (m:ℝ)*R^(b+200)
    ∀ (D J bits : ℕ) (G : ℝ), G ≤ 9*Real.log p →
    (D:ℝ) ≤ m*R^(b+7) → (J:ℝ) ≤ m*R^(b+7) → bits*Real.log 2 ≤ m*R^(b+7) →
    bits*Real.log 2 + (6*Real.log p)*D + J*(G+2*(6*Real.log p)+Real.log p) ≤
      recv*Real.log 2 := by
  filter_upwards [psiRawBudgetScale b 0,smooth_top.eventually (eventually_ge_atTop 1),
    smooth_top.eventually (eventually_ge_atTop (22*Real.log p))] with m h hr hR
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
  change 22*Real.log p ≤ R at hR
  have hd' := mul_le_mul (show 6*Real.log p ≤ R by linarith) hd (Nat.cast_nonneg _) hr0.le
  have hj' := (mul_le_mul_of_nonneg_left
    (show G+2*(6*Real.log p)+Real.log p ≤ R by linarith) (Nat.cast_nonneg J)).trans
    (mul_le_mul_of_nonneg_right hj hr0.le)
  have hh := mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) hY
  linarith only [hh,hY,hd',hj',ht,h₁,h₂,hb]

theorem psiRawTailPrecision {m Δ : ℕ → ℕ} (scale : PaperScale m Δ) (b : ℕ)
    {α : ℝ} (hα : 0 < α) :
    ∀ᶠ i in atTop, (m i:ℝ)*smoothR (m i)^(b+200) ≤ precision α (m i) (Δ i) := by
  filter_upwards [(scale.R_D ((b+200:ℕ):ℝ) (show 0 < 2*α by positivity)).def
    (show (0:ℝ) < 1 by norm_num)] with i hi
  have hr := smoothR_pos (m i)
  simp only [Real.rpow_natCast,Real.norm_eq_abs,one_mul,
    abs_of_nonneg (pow_nonneg hr.le (b+200)),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (Δ i)) (2*α))] at hi
  exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)

#print axioms psiRawTailSlope
#print axioms psiRawTailBudget
#print axioms psiRawTailPrecision
end Q484.Signed.Direct
