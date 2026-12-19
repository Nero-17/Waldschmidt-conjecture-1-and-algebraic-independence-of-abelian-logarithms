import Q484.HeightComplex.FamilyHeight

namespace Q484.Height
open Filter Q484.Scales
set_option maxHeartbeats 1800000

theorem hpChartBudget_eventually (p c b : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hb : max c 1 + 1 ≤ b) :
    ∀ᶠ m : ℕ in atTop, ∀ W : ℝ, 1 ≤ W → W ≤ (m:ℝ)^p →
      8 * (m:ℝ) * C * smoothR m^c ≤ (⌈(m:ℝ) * smoothR m^(b+2)⌉₊ : ℝ) ∧
      Real.exp ((m:ℝ) * C * (smoothR m^c + Real.log W)) ≤
        Real.exp ((m:ℝ) * smoothR m^b) := by
  filter_upwards [eventually_ge_atTop 1, smooth_top.eventually (eventually_ge_atTop 1),
    smooth_top.eventually (eventually_ge_atTop (C * ((p:ℝ)+8))),
    Q484.PositiveSection.letterLogSmooth] with m hm h₁ h₂ hlog
  intro W hw hp
  let R := smoothR m
  let k := max c 1
  have hr : 1 ≤ R := h₁
  have hr₀ : 0 < R := zero_lt_one.trans_le hr
  have hc : R^c ≤ R^k := pow_le_pow_right₀ hr (le_max_left _ _)
  have hR : R ≤ R^k := by
    simpa using pow_le_pow_right₀ hr (show 1 ≤ k from le_max_right _ _)
  have hW : Real.log W ≤ (p:ℝ) * R^k := by
    refine (Real.log_le_log (zero_lt_one.trans_le hw) hp).trans ?_
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left (hlog.trans hR) (Nat.cast_nonneg _)
  have ht : C * ((p:ℝ) + 8) ≤ R := h₂
  have hs : (m:ℝ) * (C * ((p:ℝ) + 8)) * R^k ≤ (m:ℝ) * R^b := by
    calc
      _ ≤ (m:ℝ) * R * R^k := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)) (by positivity)
      _ = (m:ℝ) * R^(k+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hb) (Nat.cast_nonneg _)
  constructor
  · refine le_trans ?_ (Nat.le_ceil _)
    refine le_trans (b := (m:ℝ) * R^b) ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr (Nat.le_add_right _ 2)) (Nat.cast_nonneg _))
    refine le_trans ?_ hs
    exact mul_le_mul (by nlinarith [show 0 ≤ (m:ℝ)*C*p by positivity]) hc
      (by positivity) (by positivity)
  · apply Real.exp_le_exp.mpr
    refine le_trans ?_ hs
    calc
      _ ≤ (m:ℝ)*C*(R^k + (p:ℝ)*R^k) :=
        mul_le_mul_of_nonneg_left (add_le_add hc hW) (by positivity)
      _ ≤ _ := by linarith only [show 0 ≤ (m:ℝ)*C*R^k by positivity]

#print axioms hpChartBudget_eventually
end Q484.Height
