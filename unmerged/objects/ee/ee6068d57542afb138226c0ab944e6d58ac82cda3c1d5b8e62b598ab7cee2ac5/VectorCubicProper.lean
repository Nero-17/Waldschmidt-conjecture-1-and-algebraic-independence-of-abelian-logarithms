import Q484.HeightFull.VectorCubicClosed
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart MvPolynomial
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true
variable {K : Type} [Field K] (a b : K)

theorem vectorCubicProper [IsProper (projection (Fin 3) K)] : IsProper (vectorCubic a b).hom := by
  exact inferInstanceAs (IsProper ((vectorCubicIdeal a b).subschemeι ≫ projection (Fin 3) K))
#print axioms vectorCubicProper
end Q484.HeightFull
