import Q484.JointCrystal.ManyPairJetNorm
namespace Q484.JointCrystal
set_option maxHeartbeats 1200000

theorem manyPairJetIdealPrice {D e J : ℕ} {price R T C : ℝ}
    (hr : 5 ≤ R) (ht : 0 ≤ T) (hp : price ≤ T)
    (hd : (D:ℝ) ≤ T) (hj : (J:ℝ) ≤ T) (he : (e:ℝ) ≤ R)
    (hc : C ≤ R) (hl : Real.log J ≤ R) :
    price + (D + (e:ℝ)*J)*R^132 + J*C + J*Real.log J ≤ T*R^135 := by
  have hr1 : 1 ≤ R := by linarith
  have hr0 := zero_le_one.trans hr1
  have hpow (n : ℕ) (hn : n ≤ 133) : T*R^n ≤ T*R^133 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 hn) ht
  have h0 := hpow 0 (by decide)
  have h1 := hpow 1 (by decide)
  rw [pow_zero,mul_one] at h0
  rw [pow_one] at h1
  have h2 := hpow 132 (by decide)
  have h3 := mul_le_mul_of_nonneg_right hd (show 0 ≤ R^132 by positivity)
  have h4 := mul_le_mul_of_nonneg_right
    (mul_le_mul he hj (Nat.cast_nonneg _) hr0) (show 0 ≤ R^132 by positivity)
  have h5 := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) J)
  have h6 := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) J)
  have h7 := mul_le_mul_of_nonneg_right hj hr0
  have h8 := mul_le_mul_of_nonneg_left hr (show 0 ≤ T*R^133 by positivity)
  refine le_trans (b := T*R^134) ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hr1 (by decide : 134 ≤ 135)) ht)
  linarith only [hp,h0,h1,h2,h3,h4,h5,h6,h7,h8]

#print axioms manyPairJetIdealPrice
end Q484.JointCrystal
