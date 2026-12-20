import Q484.SingleCrystal.ChainShiftJetCoeffs

namespace Q484.HeightFull

theorem chainShiftJetQPrice {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {bits : ℕ} (hc : (bits:ℝ) * Real.log 2 ≤ C) :
    Real.log (max 1 (Real.exp a * Real.exp b + 2)) + bits * Real.log 2 ≤
      a + b + 2 + C := by
  apply add_le_add _ hc
  rw [← Real.exp_add]
  have h := Real.one_le_exp (x := a+b) (add_nonneg ha hb)
  have hl : 1 ≤ Real.exp (a+b) + 2 := by linarith
  rw [max_eq_right hl, Real.log_le_iff_le_exp (by positivity), Real.exp_add (a+b) 2]
  have h2 := Real.add_one_le_exp 2
  nlinarith

#print axioms chainShiftJetQPrice
end Q484.HeightFull
