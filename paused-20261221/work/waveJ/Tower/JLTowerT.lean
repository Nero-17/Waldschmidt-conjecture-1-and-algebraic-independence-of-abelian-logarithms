import Q484.SignedFull.SingleTowerLift43

namespace Q484.CompareFull.Split

theorem towerCommonCorrectionBudget {I W F : Type} [Fintype I] [DecidableEq I]
    [Field F] (C : Matrix I I F) (order : W → Equiv.Perm I)
    (r : ℝ) (hr : 8 ≤ r) (s : ℕ) (K : ℝ)
    (common : ((1-C).rank : ℝ) * r^60 ≤ (Fintype.card I : ℝ) * K)
    (threshold : K ≤ 2*(s:ℝ) * r^29) :
    ∀ v, ((1 - Matrix.reindex (order v) (order v) C).rank : ℝ) * r^31 ≤
      (Fintype.card I : ℝ) * (2*(s:ℝ)) := by
  intro v
  have he : 1 - Matrix.reindex (order v) (order v) C =
      Matrix.reindex (order v) (order v) (1-C) := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [he, Matrix.rank_reindex]
  have hp : 0 < r := by linarith
  apply le_of_mul_le_mul_right _ (pow_pos hp 29)
  rw [mul_assoc, ← pow_add, mul_assoc]
  exact common.trans (mul_le_mul_of_nonneg_left threshold (Nat.cast_nonneg _))

end Q484.CompareFull.Split
