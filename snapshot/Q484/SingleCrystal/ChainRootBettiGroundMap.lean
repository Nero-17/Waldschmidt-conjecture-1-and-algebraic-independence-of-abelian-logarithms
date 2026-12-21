import Q484.SingleCrystal.ChainRootBettiGround
import Q484.SingleCrystal.ChainNodeSigmaCast
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.Readout WeierstrassCurve.Affine
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
theorem chainRootBettiGroundMap {K F D : Type} [Field K] [Field F] [Field D]
    [Algebra K F] [Algebra K D] [Algebra F D] [IsScalarTower K F D] [CharZero D]
    [DecidableEq F] [DecidableEq D]
    (W : WeierstrassCurve.Affine K)
    (B : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B]
    (b : schemePoints B (Over.mk (fieldSpecMap K D)) ≃+ Point (W.baseChange D))
    (ground : schemePoints B (Over.mk (𝟙 (Spec (.of K)))) →+ W.Point)
    (eq : ∀ y, b (restrictPoints B (fieldPointArrow K D) y) =
      abscissaPoint W (algebraMap K D) (ground y))
    (φ : schemePoints B (Over.mk (fieldSpecMap K F)) →+ Point (W.baseChange F))
    (cast : ∀ y, Point.map (W' := W) (IsScalarTower.toAlgHom K F D) (φ y) =
      b (towerPoints K F D B y))
    (y : schemePoints B (Over.mk (𝟙 (Spec (.of K))))) :
    φ (restrictPoints B (fieldPointArrow K F) y) =
      abscissaPoint W (algebraMap K F) (ground y) := by
  apply Point.map_injective (W' := W) (IsScalarTower.toAlgHom K F D)
  have tower : towerArrow K F D ≫ fieldPointArrow K F = fieldPointArrow K D := by
    apply Over.OverMorphism.ext
    exact Over.w (towerArrow K F D)
  have baseEq : towerPoints K F D B (restrictPoints B (fieldPointArrow K F) y) =
      restrictPoints B (fieldPointArrow K D) y := by
    change Additive.ofMul (towerArrow K F D ≫ fieldPointArrow K F ≫ y.toMul) =
      Additive.ofMul (fieldPointArrow K D ≫ y.toMul)
    rw [← Category.assoc,tower]
  rw [cast,baseEq,eq]
  cases ground y with
  | zero => rfl
  | some x z h =>
    apply chainPointEqual
    · exact fun h => by cases h
    · exact fun h => by cases h
    · exact IsScalarTower.algebraMap_apply K F D x
    · change 2 * algebraMap K D z = 2 * algebraMap F D (algebraMap K F z)
      rw [← IsScalarTower.algebraMap_apply]
#print axioms chainRootBettiGroundMap
end Q484.JointCrystal
