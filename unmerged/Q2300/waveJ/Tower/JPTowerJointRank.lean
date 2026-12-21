import JMTowerC
import JLTowerBudget

namespace Q484.HeightGrid
open Q484.Local Q484.CompareFull.Split

theorem towerInterpolatedJointRank {J G D F W Z : Type} [Fintype J] [Fintype G]
    [DecidableEq (J × G)] [Field F] [Fintype D] [DecidableEq D] {t c s : ℕ}
    (order : W → (J × G) ≃ Fin t × D) (V : Matrix (Fin s) (Fin t) F)
    (r : ℝ) (hr : 8 ≤ r) (length : r^31 ≤ 2 * (t : ℝ))
    (hc : 2 + 2*(c:ℝ) + 4*(s:ℝ) ≤ r)
    (lift : W → Z → Matrix (J × G) (J × G) F)
    (hl : ∀ v z, ((lift v z).rank : ℝ)*r^31 ≤
      ((Fintype.card J * (Fintype.card G / ⌊r⌋₊^40) : ℕ) : ℝ)*r^31 +
      (Fintype.card (J × G) : ℝ)*(2*(c:ℝ)+2*(s:ℝ))) :
    ∀ v z, ((lift v z).rank : ℝ) + ((1 - reindexedCorrection (order v) V).rank : ℝ) +
      ((Fintype.card J * (Fintype.card G / ⌊r⌋₊^40) : ℕ) : ℝ) ≤
      (Fintype.card (J × G) : ℝ) / r^30 := by
  have ht := towerInterpolationRankBudget order V r hr length
  intro v z
  exact (singleTowerBudgetWithReserve hr hc (lift v z)
    (reindexedCorrection (order v) V) (hl v z) (ht v)).2

end Q484.HeightGrid
