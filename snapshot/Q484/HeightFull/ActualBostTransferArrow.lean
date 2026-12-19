import Q484.HeightFull.PicIdealBostUniversal

namespace Q484.HeightFull
open CategoryTheory Q484.Geometry Q484.Geometry.VectorExtension
open scoped CategoryTheory.MonObj

theorem actualBostTransferArrow {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}
    (E : VectorExtension A) (descend : ∀ F : VectorExtension A, ∃! _f : arrows E F, True) :
    E.universal := by
  intro F
  obtain ⟨f,_,unique⟩ := descend F
  letI := f.property.1
  refine ⟨f.val, ⟨f.property.2, fun _ x y => MonObj.mul_comp x.toMul y.toMul f.val⟩, ?_⟩
  rintro g ⟨hg,ha⟩
  exact congrArg Subtype.val (unique ⟨g,isMonHom_of_additive g ha,hg⟩ trivial)

#print axioms actualBostTransferArrow
end Q484.HeightFull
