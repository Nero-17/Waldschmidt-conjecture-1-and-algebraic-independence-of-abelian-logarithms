import Q484.HeightFull.ActionBostClass

namespace Q484.HeightFull
open CategoryTheory Q484.Geometry Q484.Geometry.VectorExtension
open scoped CategoryTheory.MonObj
variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}

/-- Bost §2.3.5 over a characteristic-zero field supplies the universal
object. For an elliptic curve its vector kernel has dimension one.
No classification of arbitrary pushout representatives is used here. -/
theorem picIdealBostUniversal (E : VectorExtension A) (hu : E.universal)
    (hd : E.degree = 1) : ActionBostClass A := by
  refine ⟨E,hd,?_⟩
  intro F
  obtain ⟨f,hf,unique⟩ := hu F
  let w : arrows E F := ⟨f,isMonHom_of_additive f hf.2,hf.1⟩
  refine ⟨arrowKernel w,⟨w,rfl⟩,?_⟩
  rintro u ⟨g,rfl⟩
  have : IsMonHom g.val := g.property.1
  have eq : g = w := Subtype.ext (unique g.val
    ⟨g.property.2,fun _ x y => MonObj.mul_comp x.toMul y.toMul g.val⟩)
  exact congrArg arrowKernel eq

#print axioms picIdealBostUniversal
end Q484.HeightFull
