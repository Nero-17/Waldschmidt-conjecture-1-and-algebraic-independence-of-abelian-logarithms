import Q484.ExtensionsFull.CorrectionRankRows

namespace Q484.Katz
open Q484.ExtensionsFull Q484.Local Q484.MovingCompare Q484.Upper

/-- The common right correction contributes once to the lift and once
to the model error. The two charges use the same grouped matrix. -/
theorem actualCorrection22 {I G D K V U : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D]
    {n c d deleted : ℕ} {R : ℝ} {t : G → ℕ}
    (idx : I ≃ Σ g, Fin (t g) × D)
    (rows : ∀ g, Matrix (Fin d) (Fin (t g)) K)
    (hR : 1 ≤ R) (hn : R^31 ≤ (n:ℝ)) (hg : Fintype.card G * n ≤ 2 * ∑ g, t g)
    (left : Matrix I I K) (lift : V → U → Matrix I I K)
    (hl : ((1-left).rank:ℝ)*R^31 ≤ (Fintype.card I:ℝ)*(2*(c:ℝ)))
    (hd : (deleted:ℝ)*R^31 ≤ Fintype.card I)
    (hs : 2+2*(c:ℝ)+4*(d:ℝ) ≤ R) :
    let corr := sumGrid idx (fun g => reindexedCorrection (Equiv.refl _) (rows g))
    (∀ v u, (lift v u).rank ≤ deleted + (1-left).rank + (1-corr).rank) →
    ((1-corr).rank:ℝ)*R^31 ≤ (Fintype.card I:ℝ)*(2*(d:ℝ)) ∧
    (∀ v u, ((lift v u).rank:ℝ)*R^31 ≤ (deleted:ℝ)*R^31 +
      (Fintype.card I:ℝ)*(2*(c:ℝ)+2*(d:ℝ))) ∧
    ∀ v u, ((deleted + (lift v u).rank + (1-corr).rank : ℕ):ℝ)*R^31 ≤
      (Fintype.card I:ℝ)*R := by
  intro corr rank
  have ht : ((1-corr).rank:ℝ)*R^31 ≤ (Fintype.card I:ℝ)*(2*(d:ℝ)) :=
    (groupedCorrectionBounds idx rows hR hn hg).2.1
  have h₀ : 0 ≤ R := zero_le_one.trans hR
  have bound (v : V) (u : U) : ((lift v u).rank:ℝ)*R^31 ≤ (deleted:ℝ)*R^31 +
      (Fintype.card I:ℝ)*(2*(c:ℝ)+2*(d:ℝ)) := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (rank v u)) (pow_nonneg h₀ 31)).trans ?_
    simp only [Nat.cast_add, add_mul, mul_add]
    linarith only [hl, ht]
  refine ⟨ht, bound, ?_⟩
  intro v u
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (Fintype.card I)))
  simp only [Nat.cast_add, add_mul]
  linarith only [bound v u, hd, ht]

#print axioms actualCorrection22
end Q484.Katz
