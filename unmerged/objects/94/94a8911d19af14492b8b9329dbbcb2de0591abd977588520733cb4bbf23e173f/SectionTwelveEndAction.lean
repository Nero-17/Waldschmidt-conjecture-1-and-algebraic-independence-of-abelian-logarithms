import Q484.Curve.SectionTwelveOneHom
import Q484.Curve.FieldEndAction
namespace Q484.Curve
open CategoryTheory Q484.Geometry Module
open scoped CategoryTheory.MonObj
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]

/-- Pass from actual geometric morphisms to their actions, preserving
finite generation and an upper bound for the integral rank. -/
theorem sectionTwelveEndAction (A : AbelianVariety F)
    [Module.Finite ℤ (sectionTwelveOneHom A A)] :
    Module.Finite ℤ ↥(fieldEndRing A F) ∧
      finrank ℤ ↥(fieldEndRing A F) ≤ finrank ℤ (sectionTwelveOneHom A A) := by
  let ev : sectionTwelveOneHom A A →+ ↥(fieldEndRing A F) :=
    { toFun := fun u => @fieldEnd F _ A F _ _ u.val.toMul u.property
      map_zero' := by
        apply Subtype.ext
        apply AddMonoidHom.ext
        intro x
        exact map_zero (restrictPoints A.variety x.toMul)
      map_add' := by
        intro u v
        apply Subtype.ext
        apply AddMonoidHom.ext
        intro x
        exact map_add (restrictPoints A.variety x.toMul) u.val v.val }
  have sur : Function.Surjective ev.toIntLinearMap := by
    intro u
    obtain ⟨f,hf,h⟩ := u.property
    refine ⟨⟨Additive.ofMul f,hf⟩,Subtype.ext ?_⟩
    exact AddMonoidHom.ext fun x => (h x).symm
  exact ⟨Module.Finite.of_surjective _ sur,LinearMap.finrank_le_finrank_of_surjective sur⟩

#print axioms sectionTwelveEndAction
end Q484.Curve
