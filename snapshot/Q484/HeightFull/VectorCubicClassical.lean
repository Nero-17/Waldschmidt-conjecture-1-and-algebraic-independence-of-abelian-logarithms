import Q484.HeightFull.VectorPlaneProper
import Q484.HeightFull.VectorCubicModel
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
variable {K : Type} [Field K] (a b : K) [GrpObj (vectorCubic a b)]
    [IsCommMonObj (vectorCubic a b)] [Smooth (vectorCubic a b).hom]
    (connected : ConnectedSpace ↥(Limits.pullback (vectorCubic a b).hom
      (fieldSpecMap K (AlgebraicClosure K)) : Scheme.{0}))

noncomputable def vectorCubicAbelianClassical : AbelianVariety K :=
  letI := vectorPlaneProper K
  vectorCubicAbelian a b connected

include connected in
theorem vectorCubicClassical :
    ∃ e : (vectorCubicAbelianClassical a b connected).variety.left ⟶ space (Fin 3) K,
      IsClosedImmersion e ∧ e ≫ projection (Fin 3) K =
        (vectorCubicAbelianClassical a b connected).variety.hom ∧
      Set.range e = ↑(vectorCubicSet a b) := by
  haveI := vectorPlaneProper K
  exact vectorCubicModel a b connected

#print axioms vectorCubicAbelianClassical
#print axioms vectorCubicClassical

theorem vectorCubicConnected [GeometricallyConnected (vectorCubic a b).hom] :
    ConnectedSpace ↥(Limits.pullback (vectorCubic a b).hom
      (fieldSpecMap K (AlgebraicClosure K)) : Scheme.{0}) := by
  infer_instance

#print axioms vectorCubicConnected
end Q484.HeightFull
