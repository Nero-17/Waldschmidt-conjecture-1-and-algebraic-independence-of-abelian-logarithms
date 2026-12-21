import Q484.Crystal.ExceptionNeroSquareTrue

namespace Q484.Crystal

theorem exceptionNeroSquareField {E : Type} [Field E] [NumberField E] [Algebra E ℂ]
    (α : Fin 3 → ℂ) (ha : ∀ i, IsAlgebraic ℚ (α i)) :
    ∃ F : IntermediateField E ℂ, NumberField F ∧ Complex.I ∈ F ∧
      (∀ i, α i ∈ F) ∧
      ∀ D : IntermediateField E ℂ, Complex.I ∈ D → (∀ i, α i ∈ D) → F ≤ D := by
  classical
  let S : Finset ℂ := insert Complex.I (Finset.univ.image α)
  let F := IntermediateField.adjoin E (S : Set ℂ)
  have hI : IsIntegral E Complex.I := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (-1 : E), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)
    · simp [Complex.I_sq]
  have hS (x : ℂ) (hx : x ∈ S) : x = Complex.I ∨ ∃ i, α i = x := by
    simpa [S] using hx
  letI : FiniteDimensional E F := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    rcases hS x hx with rfl | ⟨i,rfl⟩
    · exact hI
    · exact (ha i).isIntegral.tower_top
  refine ⟨F, NumberField.of_module_finite E F, ?_, ?_, ?_⟩
  · exact IntermediateField.subset_adjoin E (S : Set ℂ) (by simp [S])
  · intro i
    apply IntermediateField.subset_adjoin E (S : Set ℂ)
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  · intro D hi h
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases hS x hx with rfl | ⟨i,rfl⟩
    · exact hi
    · exact h i

#print axioms exceptionNeroSquareField
end Q484.Crystal
