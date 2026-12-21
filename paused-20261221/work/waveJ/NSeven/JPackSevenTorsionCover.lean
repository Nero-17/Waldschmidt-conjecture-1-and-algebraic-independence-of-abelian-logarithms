import JPackSevenOffSequence
import JPackSevenMaximalCover
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false

theorem n7_torsion_image_normalized_chart
    {K L I : Type} [Field K] [NontriviallyNormedField L] [Algebra K L] [Fintype I]
    (A : AbelianVariety K) (f : A.variety.left ⟶ space I K) (i : I) :
    ∀ y ∈ {y : Spec (.of L) ⟶ space I K | ∃ P : A.pointsOver L,
      (∃ k : ℕ, 0 < k ∧ k • P = 0) ∧ P.toMul.left ≫ f = y},
      inChart y i → ∃ j, ∃ hj : inChart y j,
        (∀ k, ‖affineCoord y j hj k‖ ≤ 1) ∧
        ∃ a : N7OffChartPoint A L f i j,
          a.val.toMul.left ≫ f = y ∧
          affineCoord (a.val.toMul.left ≫ f) j a.property.2.2.choose i = affineCoord y j hj i := by
  rintro y ⟨P,hP,rfl⟩ hi
  obtain ⟨j,hj,hunit,_⟩ := n7_exists_normalized_chart (P.toMul.left ≫ f) i hi
  exact ⟨j,hj,hunit,⟨P,hP,hi,hj,hunit⟩,rfl,rfl⟩

end Q484.PackSeven
