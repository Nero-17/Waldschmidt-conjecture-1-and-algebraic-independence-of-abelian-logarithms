import Q484.Local.ReceivingCost
namespace Q484.ReceivingFull
open Q484.Local NumberField IsDedekindDomain
theorem chosenGoodRowsCost {bits d J : ℕ} {H δ recvHeight : ℝ} (hd : 0 < δ)
    (hc : bits * Real.log 2 + d * Real.log (max 1 H) + 2 * J * Real.log (1/δ) ≤
      recvHeight * Real.log 2) :
    (2:ℝ)^bits * (max 1 H)^d / δ^J * (1/δ)^J ≤ (2:ℝ)^recvHeight := by
  have hH : 0 < max 1 H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [show (2:ℝ)^bits * (max 1 H)^d / δ^J =
    (2:ℝ)^bits * (max 1 H)^d * (1/δ)^J by rw [div_pow,one_pow]; ring]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow,Real.log_pow,Real.log_pow,
      Real.log_rpow (by norm_num)]
  linarith

theorem chosenGoodRowsRate {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] {v : FinitePlace F} {cost raw recvHeight : ℝ}
    (hrate : cost ≤ receivingCost p raw v) (hle : raw ≤ recvHeight) :
    cost ≤ receivingCost p recvHeight v := by
  have h := receivingCost_nonneg p (sub_nonneg.mpr hle) v
  unfold receivingCost at *
  rw [mul_sub] at h
  exact hrate.trans (sub_nonneg.mp h)

#print axioms chosenGoodRowsRate
#print axioms chosenGoodRowsCost
end Q484.ReceivingFull
