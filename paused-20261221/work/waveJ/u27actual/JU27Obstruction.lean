import JU27LargeActual
import JU27Growth

namespace Q484.U27Actual
open Filter

theorem sample_obstruction :
    ∀ᶠ m : ℕ in atTop,
    let k := ⌊(19/20 : ℝ) * (Real.log m / Real.log 2)⌋₊
    let H := (2 : ℕ)^k - 1
    let B := ⌊(m : ℝ) ^ (9/10 : ℝ)⌋₊
    ∀ z u₁ u₂ u₃ u₄ u₅ : ℤ,
      |u₂| ≤ (B : ℤ) → |u₄| ≤ (B : ℤ) → |u₅| ≤ (B : ℤ) →
      z * u₁ = ((2 : ℤ)^k - 1 + 1 + z) * u₂ →
      z * (((2 : ℤ)^k - 1) * u₃ + u₄) = ((2 : ℤ)^k - 1 + 1 + z) * u₅ →
      ¬ (u₁ = 0 ∧ u₂ = 0 ∧ u₃ = 0 ∧ u₄ = 0 ∧ u₅ = 0) →
      z ∈ exceptional H B := by
  filter_upwards [sample_height_eventually] with m h
  intro k H B z u₁ u₂ u₃ u₄ u₅ h₂ h₄ h₅ he hf hn
  by_contra hz
  obtain ⟨a, b, c, _, d⟩ :=
    (sample_two_relations m).2 z u₁ u₂ u₃ u₄ u₅ hz h₂ h₄ h₅ he hf
  exact hn ⟨c, a, (d h).1, (d h).2, b⟩

end Q484.U27Actual
