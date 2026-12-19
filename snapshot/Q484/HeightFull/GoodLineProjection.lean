import Q484.HeightFull.GoodOpenTorus
import Q484.HeightFull.TorusProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable (R K J : Type) [CommRing R] [CommRing K] [Algebra R K]

theorem coordinate_scalar (j : J) :
    (torusScalar R K J).comp (coordinateMap R J j).toRingHom =
      (coordinateMap K J j).toRingHom.comp (torusScalar R K Unit) := by
  apply torusRing_ext
  · intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes, scalar_comm]
  · rintro ⟨⟩
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coordinate_var, scalar_var]

theorem torusLift_projection (j : J) :
    torusLift R K J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map
      (torusProjection R J j) = torusProjection K J j ≫ torusLift R K Unit := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have h (A : Type) : (torusLift R K A).left ≫ pullback.fst (schemeTorus R A).hom f =
      Spec.map (CommRingCat.ofHom (torusScalar R K A)) := pullback.lift_fst _ _ _
  have hp : ((Over.pullback f).map (torusProjection R J j)).left ≫
      pullback.fst (schemeTorus R Unit).hom f =
      pullback.fst (schemeTorus R J).hom f ≫ (torusProjection R J j).left :=
    pullback.lift_fst _ _ _
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [Over.comp_left, Over.comp_left, Category.assoc, hp, ← Category.assoc, h,
      Category.assoc, h]
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (coordinateMap R J j).toRingHom) =
      Spec.map (CommRingCat.ofHom (coordinateMap K J j).toRingHom) ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (coordinate_scalar R K J j))
  · exact (Over.w _).trans (Over.w _).symm

end Q484.Height.IntegralTorus
