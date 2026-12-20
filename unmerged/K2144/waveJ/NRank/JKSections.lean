import Q484.Charts25.Character

open scoped TensorProduct
namespace Q484.PositiveSection

/-- Assemble a corrected finite expansion before applying cutoff_uniform_bounds.
The bound is on the corrected function itself, independent of the expansion. -/
theorem correctedSectionOfExpansion {F B I J : Type} [Field F] [Algebra F ℂ]
    [CommRing B] [Algebra F B] [Fintype I] (z : I → B)
    (f cut v : (B →ₐ[F] ℂ) → ℂ) (M g : ℕ) (C U V : ℝ)
    (indices : Finset J) (a : J → B ⊗[F] ℂ)
    (expansion : ∀ x : B →ₐ[F] ℂ,
      ∑ j ∈ indices, chartEval x (a j) * frame z x ^ M =
        cut x * f x * frame z x ^ M - v x)
    (bound : ∀ x, ‖cut x * f x * frame z x ^ M - v x‖ ≤ C * (M : ℝ) ^ g * (U + V)) :
    ∃ s : B ⊗[F] ℂ, (∀ x, chartEval x s * frame z x ^ M =
      cut x * f x * frame z x ^ M - v x) ∧
      ∀ x, ‖chartEval x s * frame z x ^ M‖ ≤ C * (M : ℝ) ^ g * (U + V) := by
  have evaluate : ∀ x : B →ₐ[F] ℂ,
      chartEval x (∑ j ∈ indices, a j) * frame z x ^ M =
        cut x * f x * frame z x ^ M - v x := by
    intro x
    rw [map_sum, Finset.sum_mul]
    exact expansion x
  refine ⟨_, evaluate, ?_⟩
  intro x
  rw [evaluate x]
  exact bound x

end Q484.PositiveSection
