import Q484.Scales.LogScale

namespace Q484.Signed.Direct
open Q484.Scales Filter

theorem rank61SingleSmallPrices (b a : ℕ) (ha : 2 ≤ a) (M Crow Caway Carch : ℝ) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let Y := (m:ℝ)*R^(b+(a+1)+200)
    ∀ N : ℕ, 1 + Real.log N ≤ R →
      2 ≤ R ∧ R^200 ≤ Y ∧ M ≤ R^(a+1) ∧
      Crow*(1+Real.log N) ≤ R^a ∧ Caway*(1+Real.log N) ≤ R^a ∧
      Carch*(1+Real.log N) ≤ R^a ∧ Carch ≤ R^a := by
  filter_upwards [eventually_ge_atTop 1, smooth_top.eventually (eventually_ge_atTop 2),
    smooth_top.eventually (eventually_ge_atTop M), smooth_top.eventually (eventually_ge_atTop Crow),
    smooth_top.eventually (eventually_ge_atTop Caway), smooth_top.eventually (eventually_ge_atTop Carch)]
    with m hm hR hM hrow haway harch
  intro R Y N hN
  have hr : 1 ≤ R := le_trans (by norm_num : (1:ℝ) ≤ 2) hR
  have ht : 0 ≤ R := zero_le_one.trans hr
  have hx : 0 ≤ 1 + Real.log N := by
    by_cases h : N = 0
    · simp [h]
    exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
  have bound (C : ℝ) (hc : C ≤ R) : C*(1+Real.log N) ≤ R^a := by
    calc
      _ ≤ R*R := mul_le_mul hc hN hx ht
      _ = R^2 := (sq R).symm
      _ ≤ _ := pow_le_pow_right₀ hr ha
  refine ⟨hR,?_,?_,bound _ hrow,bound _ haway,bound _ harch,?_⟩
  · exact (pow_le_pow_right₀ hr (show 200 ≤ b+(a+1)+200 by omega)).trans
      (le_mul_of_one_le_left (pow_nonneg ht _) (by exact_mod_cast hm))
  · exact hM.trans (show R ≤ R^(a+1) by
      simpa only [pow_one] using pow_le_pow_right₀ hr (show 1 ≤ a+1 by omega))
  · exact harch.trans (show R ≤ R^a by
      simpa only [pow_one] using pow_le_pow_right₀ hr (show 1 ≤ a by omega))

#print axioms rank61SingleSmallPrices
end Q484.Signed.Direct
