import Q484.HeightFull.VectorCubicDegreeImage
import Q484.HeightFull.VectorCubicDegreePositive
import Q484.HeightFull.VectorCubicValue
import Q484.HeightFull.VectorPlaneCover
import Q484.HeightFull.VectorPlaneEquation
import Q484.Geometry.Bost
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart
open Q484.AddChange Q484.Main Q484.AddGraph Q484.Geometry.VectorExtension
open scoped CategoryTheory.MonObj
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (a b : K) (image : Set.range e = ↑(vectorCubicSet a b))
include he image in
theorem vectorCubicDegreeOfNonsplit (classification : BostClassification A)
    (F : VectorExtension A)
    (ns : ∀ s : A.variety ⟶ F.total, IsMonHom s → s ≫ F.projection ≠ 𝟙 A.variety) :
    ∃ E : VectorExtension A, E.universal ∧ E.degree = 1 := by
  obtain ⟨E,hu⟩ := exists_universal_of_classification classification
  exact ⟨E,hu,le_antisymm (vectorCubicDegreeImage E hu e he a b image)
    (vectorCubicDegreePositive E hu F ns)⟩
#print axioms vectorCubicDegreeOfNonsplit
end Q484.HeightFull


