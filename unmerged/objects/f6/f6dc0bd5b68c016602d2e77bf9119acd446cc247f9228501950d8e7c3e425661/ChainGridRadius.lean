import Q484.Readout.LetterRadius
namespace Q484.Readout
open Filter
theorem chainGridRadius (b m₀ r₃ n : ℕ) {B₃ T₃ M₁ : ℝ}
    (hB : 1 ≤ B₃) (hT : 1 ≤ T₃) (hM : 1 ≤ M₁)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∀ᶠ w : ℕ in atTop, ∀ᶠ u : ℕ in atTop, ∀ᶠ j in atTop,
      let W := R j ^ w
      let r := 1 / R j ^ u
      let eta := (R j ^ b)⁻¹
      0 < r ∧ r ≤ 1 ∧ 1 ≤ W ∧ r ≤ 1 / (2 * M₁ * W ^ m₀) ∧
      r < eta / T₃ ∧ max 2 (B₃ * ((8 * eta)^r₃)⁻¹) * 2 ^ n ≤ W := by
  filter_upwards [eventually_ge_atTop (b*r₃+1)] with w hw
  filter_upwards [eventually_ge_atTop (w*m₀+b+2)] with u hu
  filter_upwards [letterRadius b m₀ r₃ n hB hT hM hR, hR.eventually (eventually_ge_atTop 1),
    hR.eventually (eventually_ge_atTop (2*M₁))] with j hj h₁ h₂
  have hr := zero_lt_one.trans_le h₁
  obtain ⟨_,_,_,_,ht,hbound⟩ := hj
  dsimp only
  refine ⟨by positivity,div_le_self (by norm_num) (one_le_pow₀ h₁),one_le_pow₀ h₁,?_,?_,
    hbound.trans (pow_le_pow_right₀ h₁ hw)⟩
  · apply one_div_le_one_div_of_le (by have := zero_lt_one.trans_le hM; positivity)
    rw [← pow_mul,mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left h₂ (by positivity)) ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ h₁ (by omega)
  · apply lt_of_le_of_lt _ ht
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h₁
      (le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right m₀ hw) b) 2) hu))
#print axioms chainGridRadius
end Q484.Readout
