import Q484.Geometry.TorsorLocal
import Q484.Projection.TorsorSection

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
set_option backward.isDefEq.respectTransparency false

theorem actualBostFactorSectionsN7 {L : Type} [Field L] {B : AbelianVariety L}
    (U : VectorExtension B) (z : B.variety.left) :
    ∃ V : B.variety.left.Opens, z ∈ V ∧
      ∃ t : openSource B.variety V ⟶ U.total,
        t ≫ U.projection = openArrow B.variety V := by
  obtain ⟨V,hV,hz,_⟩ := exists_isAffineOpen_mem_and_subset
    (show z ∈ (⊤ : B.variety.left.Opens) from trivial)
  letI : IsAffine (openSource B.variety V).left := hV
  exact ⟨V,hz,Q484.Projection.affineLift U (openArrow B.variety V)⟩

#print axioms actualBostFactorSectionsN7
end Q484.HeightFull
