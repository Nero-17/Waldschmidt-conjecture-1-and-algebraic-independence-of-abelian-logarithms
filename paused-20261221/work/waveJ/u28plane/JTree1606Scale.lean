import U28ActualBoundary
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor

theorem completePositiveScale1606 {S : Type} [Fintype S]
    (p : S → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ)
    {M c : ℝ} (hc : 0 < c)
    (bound : ∀ T ∈ completeOrdinaryTargetsN6, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D V ≤ M) :
    ∀ T ∈ completeOrdinaryTargetsN6, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (c • p i) (c • p j)) →
      a * T.cost S y D V ≤ c * M := by
  intro T ht a ha y h
  have hs (i j : S) : cartesianLength (c • p i) (c • p j) =
      c * cartesianLength (p i) (p j) := by
    unfold cartesianLength
    change Real.sqrt ((c * (p i).1 - c * (p j).1)^2 + (c * (p i).2 - c * (p j).2)^2) = _
    rw [← mul_sub, ← mul_sub, mul_pow, mul_pow, ← mul_add,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hu := bound T ht (a / c) (div_pos ha hc) y (by
    intro i j
    rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm _ c]
    exact (h i j).trans_eq (hs i j))
  rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm M c] at hu
  exact hu
end Q484.Unnumbered20
