import JKSections

open scoped TensorProduct
namespace Q484.PositiveSection

/-- Restrict a global algebraic section in the trivialization by h^M.
The basis belongs to the space of sections, before the function-field
trace construction in the following paragraph of the manuscript. -/
theorem correctedSectionOfFiniteBasis {F B I S J : Type} [Field F] [Algebra F ℂ]
    [CommRing B] [Algebra F B] [Fintype I] [AddCommGroup S] [Module ℂ S]
    [Fintype J] (basis : Module.Basis J ℂ S)
    (restrict : J → ℂ → B ⊗[F] ℂ) (sectionValue : S)
    (z : I → B) (f cut v : (B →ₐ[F] ℂ) → ℂ) (M g : ℕ) (C U V : ℝ)
    (evaluate : (B →ₐ[F] ℂ) → S →ₗ[ℂ] ℂ)
    (basisValue : ∀ x j c, chartEval x (restrict j c) * frame z x ^ M =
      c • evaluate x (basis j))
    (localValue : ∀ x, evaluate x sectionValue =
      cut x * f x * frame z x ^ M - v x)
    (bound : ∀ x, ‖cut x * f x * frame z x ^ M - v x‖ ≤ C * (M : ℝ) ^ g * (U + V)) :
    ∃ s : B ⊗[F] ℂ, (∀ x, chartEval x s * frame z x ^ M =
      cut x * f x * frame z x ^ M - v x) ∧
      ∀ x, ‖chartEval x s * frame z x ^ M‖ ≤ C * (M : ℝ) ^ g * (U + V) := by
  classical
  refine correctedSectionOfExpansion z f cut v M g C U V Finset.univ
    (fun j => restrict j (basis.repr sectionValue j)) ?_ bound
  intro x
  calc
    _ = ∑ j, evaluate x (basis.repr sectionValue j • basis j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      exact basisValue x j _
    _ = evaluate x sectionValue := by rw [← map_sum, basis.sum_repr]
    _ = _ := localValue x

end Q484.PositiveSection
