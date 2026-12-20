import Q484.SignedFull.SingleTowerLift43

namespace Q484.CompareFull.Split

/-- A correction factoring through the charged coordinates pays only
their cardinality, independently of the coefficients on either side. -/
theorem towerCorrectionRank {I E F : Type} [Fintype I] [DecidableEq I]
    [Fintype E] [Field F] (L : Matrix I E F) (P : Matrix E I F)
    {R : ℝ} (hr : 8 ≤ R) (c : ℕ)
    (budget : (Fintype.card E : ℝ) * R^31 ≤
      (Fintype.card I : ℝ) * (2 * (c : ℝ))) :
    ((1 - (1 - L * P)).rank : ℝ) * R^31 ≤
      (Fintype.card I : ℝ) * (2 * (c : ℝ)) := by
  rw [sub_sub_cancel]
  have h : (L * P).rank ≤ Fintype.card E :=
    (Matrix.rank_mul_le_left L P).trans (Matrix.rank_le_card_width L)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
    (pow_nonneg (by linarith : 0 ≤ R) 31)).trans budget

end Q484.CompareFull.Split
