import Q484.Curve.CurveDualEval
import Q484.Geometry.AffineEval
import Q484.Geometry.Adapted
import Q484.Local.DualOpen

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry Q484.Local
attribute [local instance] sectionAlgebra
noncomputable section
variable {F : Type} [Field F]
set_option maxHeartbeats 350000

variable (X : Over (Spec (.of F))) (U : X.left.Opens)
    (x : fieldSource F ⟶ X) (hx : pointSupport X x ∈ U)

private theorem curveSelfSpec : fieldSpecMap F F = 𝟙 (Spec (.of F)) := by
  change Spec.map (𝟙 (CommRingCat.of F)) = _
  rw [Spec.map_id]

def curvePointEval (hx : pointSupport X x ∈ U) : Γ(X.left,U) →ₐ[F] F :=
  ambientEval U (show Over.mk (fieldSpecMap F F) ⟶ X from
    Over.homMk x.left (by rw [Over.w x]; exact curveSelfSpec.symm)) hx

end
end Q484.Curve
