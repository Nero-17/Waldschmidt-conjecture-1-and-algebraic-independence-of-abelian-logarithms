import Q484.SingleCrystal.StreamPrincipalLoss
namespace Q484.SingleCrystal
set_option maxHeartbeats 900000
theorem streamPrincipalLossBound {bits waves dim p t n : ℕ}
    {large gap scale r δ : ℝ}
    (hs : 0 ≤ scale) (hr : 0 ≤ r)
    (hlg : 0 ≤ large) (hg : 0 ≤ gap) (hlarge : large ≤ 2^t)
    (hw : (waves:ℝ) ≤ 2^t) (hd : (dim:ℝ) ≤ 2^t)
    (hgap : gap ≤ (2:ℝ)^(-(scale*r^δ) -
      (((t:ℝ)+((t*4:ℕ):ℝ))*((n:ℝ)+1)+n+t+2+p+((t:ℝ)+t)*p))) :
    (waves:ℝ)*((1+2/(2:ℝ)^bits)*((p:ℝ)*((dim:ℝ)*large)^p*gap)) ≤ 2^t := by
  have hb : 1+2/(2:ℝ)^bits ≤ (2:ℝ)^(2:ℝ) := by
    have h := div_le_self (show (0:ℝ) ≤ 2 by norm_num)
      (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=bits))
    norm_num
    linarith
  have hp : (p:ℝ) ≤ (2:ℝ)^(p:ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (show p ≤ 2^p from Nat.lt_two_pow_self.le)
  have ht : (0:ℝ) < 2 := by norm_num
  rw [← Real.rpow_natCast (2:ℝ) t] at hw hd hlarge ⊢
  calc
    _ ≤ (2:ℝ)^(t:ℝ) * (2^(2:ℝ) * (2^(p:ℝ) * (2^(t:ℝ)*2^(t:ℝ))^p *
        2^(-(scale*r^δ)-(((t:ℝ)+((t*4:ℕ):ℝ))*((n:ℝ)+1)+n+t+2+p+((t:ℝ)+t)*p)))) := by
          gcongr
    _ ≤ _ := by
      simp only [← Real.rpow_add ht, ← Real.rpow_mul_natCast ht.le]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      linarith only [show 0 ≤ scale*r^δ by positivity,
        show (0:ℝ) ≤ ((t:ℝ)+((t*4:ℕ):ℝ))*((n:ℝ)+1)+n+t by positivity]
#print axioms streamPrincipalLossBound
end Q484.SingleCrystal
