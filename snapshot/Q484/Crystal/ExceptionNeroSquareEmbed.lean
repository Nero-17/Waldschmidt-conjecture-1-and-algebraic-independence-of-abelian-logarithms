import Mathlib

namespace Q484.Crystal

theorem exceptionNeroSquareEmbed {E L : Type} [Field E] [NumberField E] [Algebra E ℂ]
    [Field L] [IsAlgClosed L] (τ₀ : E →+* L)
    (F : IntermediateField E ℂ) [NumberField F] :
    ∃ τ : F →+* L, ∀ a : E, τ (algebraMap E F a) = τ₀ a := by
  letI : Algebra E L := τ₀.toAlgebra
  letI : FiniteDimensional E F := FiniteDimensional.right ℚ E F
  let τ : F →ₐ[E] L := IsAlgClosed.lift
  exact ⟨τ.toRingHom, fun a => τ.commutes a⟩

#print axioms exceptionNeroSquareEmbed
end Q484.Crystal
