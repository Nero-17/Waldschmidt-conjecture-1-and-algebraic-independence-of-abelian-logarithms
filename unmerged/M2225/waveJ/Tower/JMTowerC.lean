import Q484.Local.ReindexCorrection

namespace Q484.HeightGrid
open Q484.Local

theorem towerInterpolationRankBudget {I D F W : Type} [Field F]
    [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] {t s : ℕ}
    (order : W → I ≃ Fin t × D) (V : Matrix (Fin s) (Fin t) F)
    (r : ℝ) (hr : 8 ≤ r) (length : r^31 ≤ 2 * (t : ℝ)) :
    ∀ v, ((1 - reindexedCorrection (order v) V).rank : ℝ) * r^31 ≤
      (Fintype.card I : ℝ) * (2*(s:ℝ)) := by
  intro v
  have card := Fintype.card_congr (order v)
  rw [Fintype.card_prod, Fintype.card_fin] at card
  have h : ((1 - reindexedCorrection (order v) V).rank : ℝ) ≤
      (s : ℝ) * (Fintype.card D : ℝ) := by
    exact_mod_cast reindexedCorrection_rank (order v) V
  have hp : 0 ≤ r := by linarith
  refine (mul_le_mul h length (pow_nonneg hp _) (by positivity)).trans ?_
  rw [card, Nat.cast_mul]
  exact le_of_eq (by ring)

end Q484.HeightGrid
