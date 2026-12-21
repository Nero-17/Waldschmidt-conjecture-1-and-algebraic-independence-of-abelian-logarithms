import Q484.MixedSlots.ThreeShiftModel

namespace Q484.Crystal.NeroFirstCopy

theorem fixedUniqueModelBudget (k : ℕ) (budget : ℝ) (hu : 45 ≤ budget) :
    let c₁ := ((2 * (k + 1 + 65) : ℕ) : ℝ)
    let z := max (10 * c₁) (budget + 3)
    let E₁ := 2 * (2 * (z + 1) + 1)
    ∀ E₀ : ℝ, 2 * (2 * (budget + 4) + 1) ≤ E₀ →
      2 * (2 * (10 * c₁ + 1) + 1) ≤ E₀ →
      budget + 3 ≤ z ∧ 10 * c₁ ≤ z ∧ 43 ≤ budget - 2 ∧
      budget - 2 + 5 ≤ z ∧ budget - 2 + 2 ≤ budget ∧ E₁ ≤ E₀ := by
  intro c₁ z E₁ E₀ hbudget hdegree
  have hb : budget + 3 ≤ z := le_max_right _ _
  refine ⟨hb, le_max_left _ _, by linarith, by linarith, by linarith, ?_⟩
  dsimp only [E₁, z]
  rcases le_total (10 * c₁) (budget + 3) with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    exact hdegree

#print axioms fixedUniqueModelBudget

end Q484.Crystal.NeroFirstCopy
