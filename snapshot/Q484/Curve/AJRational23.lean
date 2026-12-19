import Q484.Curve.AJClosed23

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry

/-- A criterion over the original field. Properness is needed only
for the curve, and the local tests refer to the same rational arrow. -/
theorem ajRational23 (J : AbelianVariety ℚ) (X : Over (Spec (.of ℚ)))
    [IsProper X.hom] (a : X ⟶ J.variety)
    (points : Function.Injective a.left)
    (localRings : ∀ x : X.left, Function.Surjective (a.left.stalkMap x)) :
    IsClosedImmersion a.left := by
  have : IsProper (a.left ≫ J.variety.hom) := by rw [Over.w]; infer_instance
  have : IsProper a.left := IsProper.of_comp a.left J.variety.hom
  exact {
    isClosedEmbedding := .of_continuous_injective_isClosedMap
      a.left.continuous points a.left.isClosedMap
    stalkMap_surjective := localRings }

#print axioms ajRational23
end Q484.Curve
