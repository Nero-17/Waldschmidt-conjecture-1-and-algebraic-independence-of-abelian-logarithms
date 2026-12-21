import JSTorArch

namespace Q484.Local

theorem fwThickenedSublevelRate {N : ℕ} (hN : 0 < N)
    {C L D ε : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hD : 0 ≤ D) :
    C * (1 / (N : ℝ) + L * (D / N)) ^ ε =
      C * (1 + L * D) ^ ε * (N : ℝ) ^ (-ε) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [← mul_div_assoc, ← add_div, Real.div_rpow (by positivity) hn.le,
    Real.rpow_neg hn.le, div_eq_mul_inv, mul_assoc]

theorem fwThickenedSublevelCount {N G M : ℕ} (hN : 0 < N)
    {C L D ε : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (h : (M : ℝ) ≤ C * (1 / (N : ℝ) + L * (D / N)) ^ ε * G) :
    (M : ℝ) ≤ C * (1 + L * D) ^ ε * (N : ℝ) ^ (-ε) * G := by
  rw [← fwThickenedSublevelRate hN hC hL hD]
  exact h

end Q484.Local
