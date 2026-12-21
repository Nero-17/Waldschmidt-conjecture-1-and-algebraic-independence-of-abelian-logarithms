import Q484.Crystal.ExceptionNeroSquareField

namespace Q484.Crystal

theorem exceptionNeroSquareLift {E : Type} [Field E] [NumberField E] [Algebra E ℂ]
    (x y w : E) (hw : w^2 = -3) (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∃ F : IntermediateField E ℂ, NumberField F ∧
      ∃ (imag : F) (α : Fin 3 → F), imag^2 = -1 ∧
        algebraMap F ℂ imag = Complex.I ∧
        LinearIndependent ℚ (algebraMap F ℂ ∘ α) ∧
        let v := fun i j => algebraMap E F ((neroSquareTrueMatrices w i).mulVec ![x,y] j)
        ∀ δ : ℂ, ∑ i, algebraMap F ℂ (α i) *
          (δ * algebraMap F ℂ (v i 0)) * (δ * algebraMap F ℂ (v i 1)) = 0 := by
  obtain ⟨a,ha,hi,hz⟩ := exceptionNeroSquareTrue x y w hw hxy
  obtain ⟨F,hF,hI,hm,_⟩ := exceptionNeroSquareField (E := E) a ha
  refine ⟨F,hF,⟨Complex.I,hI⟩,fun i => ⟨a i,hm i⟩,?_,rfl,hi,?_⟩
  · apply (algebraMap F ℂ).injective
    rw [map_pow, map_neg, map_one]
    exact Complex.I_sq
  · exact hz

#print axioms exceptionNeroSquareLift
end Q484.Crystal
