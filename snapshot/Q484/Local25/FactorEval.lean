import Q484.Local.GroupRankBinary

namespace Q484.Local

variable {F I S : Type} [Field F] [Fintype I] [DecidableEq I]

/-- A single rank loss controls every specialization of a finite family,
including the specialization of a matrix polynomial at any point. -/
theorem commonRightFactor_specialize (A : S → Matrix I I F) (C : Matrix I I F)
    (s : Finset S) (x : S → F) :
    ((∑ u ∈ s, x u • A u) - ∑ u ∈ s, x u • (A u * C)).rank ≤ (1 - C).rank := by
  have h : (∑ u ∈ s, x u • A u) * (1 - C) =
      (∑ u ∈ s, x u • A u) - ∑ u ∈ s, x u • (A u * C) := by
    rw [mul_sub, mul_one, Finset.sum_mul]
    simp only [smul_mul_assoc]
  rw [← h]
  exact Matrix.rank_mul_le_right _ _

end Q484.Local
