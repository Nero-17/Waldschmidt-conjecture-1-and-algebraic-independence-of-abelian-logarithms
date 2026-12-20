import Q484.HeightFull.VectorCubicProper
import Q484.HeightFull.VectorCubicLift
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] (a b : K) [GrpObj (vectorCubic a b)]
    [IsCommMonObj (vectorCubic a b)] [Smooth (vectorCubic a b).hom]
    [IsProper (projection (Fin 3) K)]
    (connected : ConnectedSpace ↥(Limits.pullback (vectorCubic a b).hom
      (fieldSpecMap K (AlgebraicClosure K)) : Scheme.{0}))
noncomputable def vectorCubicAbelian : AbelianVariety K where
  variety := vectorCubic a b
  proper := vectorCubicProper a b
  connected := connected

include connected in
theorem vectorCubicModel :
    ∃ e : (vectorCubicAbelian a b connected).variety.left ⟶ space (Fin 3) K,
      IsClosedImmersion e ∧ e ≫ projection (Fin 3) K = (vectorCubicAbelian a b connected).variety.hom ∧
      Set.range e = ↑(vectorCubicSet a b) := by
  have h := vectorCubicClosed a b
  exact ⟨vectorCubicEmbedding a b,h.1,h.2.1,h.2.2.1⟩
#print axioms vectorCubicModel
end Q484.HeightFull
