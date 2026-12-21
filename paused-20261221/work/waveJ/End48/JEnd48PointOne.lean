import Mathlib
namespace Q484.End48
theorem pointOne_descent {K : Type*} [Field K] (θ : K) (h : θ ^ 5 = θ ^ 3 + 1) :
    (θ⁻¹) ^ 2 = θ ^ 3 - θ ∧ θ ≠ 0 ∧ θ - 1 ≠ 0 := by
  have hn : θ ≠ 0 := by
    intro hz
    simp [hz] at h
  refine ⟨?_, hn, ?_⟩
  · have hi : θ⁻¹ = θ ^ 4 - θ ^ 2 := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination h
    rw [hi]
    linear_combination (θ ^ 3 - θ) * h
  · intro hz
    simp [sub_eq_zero.mp hz] at h
end Q484.End48
