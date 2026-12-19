import Q484.HeightFull.ActualBostJinUnique
import Q484.HeightFull.ActualRigidAxes

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] {X Y : Over (Spec (.of K))}
  [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
  [IsProper X.hom] [GeometricallyIntegral X.hom]

theorem actualBostJinRigidIso (i : X ≅ Y)
    (origin : (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ X) ≫ i.hom = 1)
    (T : Over (Spec (.of K))) (x y : T ⟶ X) :
    (x * y) ≫ i.hom = (x ≫ i.hom) * (y ≫ i.hom) :=
  actualBostJinIsoAxes i origin (fun op left right => actualRigidAxes op left right) T x y

#print axioms actualBostJinRigidIso
end Q484.HeightFull
