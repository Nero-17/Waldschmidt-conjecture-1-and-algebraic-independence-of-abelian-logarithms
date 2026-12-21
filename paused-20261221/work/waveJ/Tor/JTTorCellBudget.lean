import JTTorThick
import JTTorCoset

namespace Q484.Local

theorem fwCellSublevel {X : Type} [PseudoMetricSpace X] (f : X → ℝ)
    {N : ℕ} {L D : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, f y - f x ≤ L * dist y x)
    {x y : X} (hx : f x ≤ 1 / (N : ℝ)) (hy : dist y x ≤ D / N) :
    f y ≤ 1 / (N : ℝ) + L * (D / N) := by
  have h := (hlip x y).trans (mul_le_mul_of_nonneg_left hy hL)
  linarith

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
theorem fwCosetThickBudget {K L : Type} [Field K] [Field L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (N : ℕ)
    [Fintype (fwPointKernel A s N)] (hN : 0 < N)
    {Idx : Type} (b : Idx → (Over.mk s ⟶ A.variety))
    (f : Idx → (Over.mk s ⟶ A.variety) → ℝ)
    {C M D ε : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (h : ∀ j, ((fwCosetLow A s N (b j) (f j)).card : ℝ) ≤
      C * (1 / (N : ℝ) + M * (D / N)) ^ ε * Fintype.card (fwPointKernel A s N)) :
    ∃ P : ℕ, (∀ j, (fwArchBad A s N (b j) (f j)).card ≤ P) ∧
      (P : ℝ) / Fintype.card (fwPointKernel A s N) ≤
        C * (1 + M * D) ^ ε * (N : ℝ) ^ (-ε) := by
  apply fwCosetLow_bound A s N b f _ (by positivity)
  intro j
  exact fwThickenedSublevelCount hN hC hM hD (h j)

end Q484.Local
