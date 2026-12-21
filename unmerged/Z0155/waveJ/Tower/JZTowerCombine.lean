import JYTowerRank

namespace Q484.HeightGrid

theorem towerGroupedChangeRank60 {I D F : Type} [Fintype I] [DecidableEq I]
    [Fintype D] [Field F] (r : ℝ) (hr : 8 ≤ r) (N c : ℕ)
    (idx : I ≃ Σ j : Fin (N / ⌈r^60⌉₊), Fin (towerBlockLength N ⌈r^60⌉₊ j) × D)
    (P A B U : Matrix I I F)
    (h : (1 - U).rank ≤ ∑ _ : Fin (N / ⌈r^60⌉₊), c * Fintype.card D) :
    P * (A * U - B) = P * A * (U - 1) + P * (A - B) ∧
    ((P * A * (U - 1)).rank : ℝ) * r^60 ≤ (Fintype.card I : ℝ) * (c : ℝ) := by
  constructor
  · rw [mul_sub, mul_sub, mul_sub, mul_one, mul_assoc]
    abel
  · have hRank : (P * A * (U - 1)).rank ≤ (1 - U).rank := by
      rw [← neg_sub 1 U, mul_neg, ← neg_mul]
      exact Matrix.rank_mul_le_right _ _
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hRank)
      (pow_nonneg (by linarith : 0 ≤ r) 60)).trans
      (towerGroupedRankBudget60 r hr N c idx U h)

end Q484.HeightGrid
