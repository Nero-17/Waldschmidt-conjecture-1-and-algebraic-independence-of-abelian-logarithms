import Q484.HeightFull.ActualBostArrowLinearRigid
import Q484.HeightFull.ActualBostArrowConstant
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} {E F : VectorExtension A}

variable [CharZero K] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
theorem actualBostArrowLinearRigid (E : VectorExtension A) (hd : E.degree = 1)
    (F : VectorExtension A) (u z : ActualArrowOver E F L) (b : Fin F.degree → L)
    (hu : actualBostAll u b) (hz : actualBostAll z b) : u = z :=
  actualBostArrowLinearRigidOfConstant (actualBostArrowConstant A L) E hd F u z b hu hz
#print axioms actualBostArrowLinearRigid
end Q484.HeightFull
