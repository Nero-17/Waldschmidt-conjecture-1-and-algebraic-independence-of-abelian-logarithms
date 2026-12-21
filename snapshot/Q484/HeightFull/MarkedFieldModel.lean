import Q484.HeightFull.MarkedLiftChange
namespace Q484.HeightFull
open Q484.Height
open scoped Classical
set_option maxHeartbeats 1400000
variable {L F Ω : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    [Algebra L F] [Field Ω] [IsAlgClosed Ω]

theorem markedFieldModel (g₂ g₃ : L) (l : L →+* Ω) :
    ∃ f : F →+* Ω, (∀ x, f (algebraMap L F x) = l x) ∧
      (((markedShort g₂ g₃).baseChange F).map f).toAffine = markedShort (l g₂) (l g₃) := by
  letI : Algebra L Ω := l.toAlgebra
  letI : FiniteDimensional L F := Module.Finite.of_restrictScalars_finite ℚ L F
  let f : F →ₐ[L] Ω := IsAlgClosed.lift
  have tower : ∀ x, f.toRingHom (algebraMap L F x) = l x := fun x => f.commutes x
  refine ⟨f.toRingHom,tower,?_⟩
  rw [vectorGridShort,markedShort_map,tower,tower]

#print axioms markedFieldModel
end Q484.HeightFull
