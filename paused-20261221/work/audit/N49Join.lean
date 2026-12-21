import Q484.Curve25.JetExceptional

namespace Q484.Curve

/-- At a double hit, the positive total defect selects the row without
requiring a preselected deficient block. -/
theorem double_hit_select_block {ι K E : Type*} [Fintype ι] [Field K]
    [AddCommGroup E] [Module K E] {V : Submodule K E} {c : ℕ → E}
    (r a s : ι → ℕ) (hs : ∀ j, r j < a j → 0 < s j)
    (positive : 0 < ∑ j, s j * (a j - r j))
    (simple : 2 ≤ ∑ j, s j * (a j - r j) → ExactIntegralOrder V c 1)
    (double : ExactIntegralOrder V c 2) :
    ∃ i, s i = 1 ∧ a i = r i + 1 ∧ ∀ j, r j < a j → j = i := by
  have deficient : ∃ i, r i < a i := by
    by_contra! h
    have zero : (∑ j, s j * (a j - r j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [Nat.sub_eq_zero_of_le (h j), mul_zero]
    exact (Nat.ne_of_gt positive) zero
  obtain ⟨i, hi⟩ := deficient
  exact ⟨i, double_hit_unique_block r a s hs i hi simple double⟩

end Q484.Curve
