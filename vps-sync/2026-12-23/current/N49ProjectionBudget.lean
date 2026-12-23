import Mathlib

namespace Q484

theorem n49ProjectionBudget {ι : Type*} (blocks : Finset ι) (s r a : ι → ℕ)
    (hs : ∀ j ∈ blocks, s j ≤ r j) (_hr : ∀ j ∈ blocks, r j ≤ a j)
    (cost : 2 ≤ ∑ j ∈ blocks, s j * (a j - r j)) :
    1 + (∑ j ∈ blocks, (r j - s j) * (a j - r j)) <
      ∑ j ∈ blocks, r j * (a j - r j) := by
  have split : (∑ j ∈ blocks, s j * (a j - r j)) +
      (∑ j ∈ blocks, (r j - s j) * (a j - r j)) =
      ∑ j ∈ blocks, r j * (a j - r j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← add_mul, Nat.add_sub_of_le (hs j hj)]
  rw [← split]
  exact Nat.add_lt_add_right (show 1 < ∑ j ∈ blocks, s j * (a j - r j) from cost) _

end Q484
