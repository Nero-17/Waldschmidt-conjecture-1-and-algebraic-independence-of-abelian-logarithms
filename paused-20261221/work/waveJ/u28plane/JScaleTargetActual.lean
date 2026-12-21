import JScaleTargetComplete
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor

theorem scaleTargetBound1606 {S : Type} [Fintype S]
    (p : S → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ)
    {M : ℝ}
    (bound : ∀ T ∈ completeOrdinaryTargetsN6, ∀ y : S → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      T.cost S y D V ≤ M) :
    ∀ T ∈ completeOrdinaryTargetsN6, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D V ≤ M := by
  intro T ht a ha y h
  exact bound (scaleTarget1606 T a) (scaleTargetComplete1606 T ht ha) y h

theorem completePositiveScaleActual1606 {S : Type} [Fintype S]
    (p : S → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ)
    {M c : ℝ} (hc : 0 < c)
    (bound : ∀ T ∈ completeOrdinaryTargetsN6, ∀ y : S → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      T.cost S y D V ≤ M) :
    ∀ T ∈ completeOrdinaryTargetsN6, ∀ y : S → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ cartesianLength (c • p i) (c • p j)) →
      T.cost S y D V ≤ c * M := by
  intro T ht y h
  simpa only [one_mul] using completePositiveScale1606 p D V hc
    (scaleTargetBound1606 p D V bound) T ht 1 zero_lt_one y (by simpa only [one_mul] using h)
end Q484.Unnumbered20
