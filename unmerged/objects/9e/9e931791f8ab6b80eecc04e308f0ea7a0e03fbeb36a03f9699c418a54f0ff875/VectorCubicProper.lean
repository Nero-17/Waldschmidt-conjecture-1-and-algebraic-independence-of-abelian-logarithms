import Q484.HeightFull.VectorCubicClosed
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart MvPolynomial
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] (a b : K)

theorem vectorCubicProper : IsProper (vectorCubic a b).hom := by
  haveI : IsProper (projection (Fin 3) K) := by
    unfold projection
    infer_instance
  exact inferInstanceAs (IsProper ((vectorCubicIdeal a b).subschemeι ≫ projection (Fin 3) K))
#print axioms vectorCubicProper
end Q484.HeightFull
