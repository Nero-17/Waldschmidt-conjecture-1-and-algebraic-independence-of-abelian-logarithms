import Q484.AddSection.ChartSection
import Q484.Geometry.Galois
import Q484.Geometry.MonHom
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A)
local instance : IsMonHom E.projection := isMonHom_of_additive E.projection E.additive

theorem schemeJointProject : Function.Surjective (mapFieldPoints (L:=L) E.projection) := by
  intro x
  have : IsAffine (Over.mk (fieldSpecMap K L)).left := by
    change IsAffine (Spec (.of L))
    infer_instance
  obtain ⟨y,hy⟩ := Q484.AddSection.chartSection E x.toMul
  exact ⟨Additive.ofMul y,congrArg Additive.ofMul hy⟩

#print axioms schemeJointProject
end Q484.Height
