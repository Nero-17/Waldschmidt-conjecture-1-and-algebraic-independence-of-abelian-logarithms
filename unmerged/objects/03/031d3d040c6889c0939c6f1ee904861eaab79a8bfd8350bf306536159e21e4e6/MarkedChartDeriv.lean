import Q484.HeightFull.MarkedArchClassical
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
variable [Algebra L ℂ] {c g₂ : L}
namespace MarkedArchClassical
variable {E e s} (data : MarkedArchClassical E e s c g₂) (u : ℂ) (hu : data.S u ≠ 0)
include hu

theorem chartLog : deriv data.S u / data.S u = data.ζ u := by
  rw [(data.disc.ds u (by trivial) hu).deriv, mul_div_cancel_right₀ _ hu]

theorem chartX : HasDerivAt data.X (data.Y u) u :=
  data.disc.dx u (by trivial) hu

theorem chartY : HasDerivAt data.Y (6 * data.X u ^ 2 - algebraMap L ℂ g₂ / 2) u := by
  rw [← data.ode u hu]
  exact (data.disc.dy u (by trivial) hu).hasDerivAt

#print axioms chartLog
#print axioms chartX
#print axioms chartY
end MarkedArchClassical
end Q484.HeightFull
