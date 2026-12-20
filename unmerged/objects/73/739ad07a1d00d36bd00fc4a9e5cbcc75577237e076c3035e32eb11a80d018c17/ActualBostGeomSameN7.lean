import Q484.HeightFull.ActualBostGeomBaseN7
import Q484.HeightFull.ActualBostGeomPushN7

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} [CharZero K] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem actualBostGeomSameN7 (E : VectorExtension A) (hd : E.degree = 1)
    (U : VectorExtension (actualBostGeomBaseN7 A L)) (hu : U.degree = 1)
    (q : ∀ F : VectorExtension A, ActualBostGeomHomN7 U (fun s => actualBostGeomBaseMapN7 A L s) F)
    (unique : ∀ F (g : ActualBostGeomHomN7 U (fun s => actualBostGeomBaseMapN7 A L s) F), g = q F)
    (pushout : ∀ (F : VectorExtension A)
      (g : ActualBostGeomHomN7 U (fun s => actualBostGeomBaseMapN7 A L s) F)
      (a : Fin F.degree → L),
      (∀ j, a j * actualBostGeomValueN7 (q E) ⟨0,by omega⟩ = actualBostGeomValueN7 g j) →
      ∃ f : ActualArrowOver E F L, actualBostGeomPostN7 (q E) f = g ∧ actualBostAll f a) :
    actualBostLineComparison E L :=
  actualBostGeomPushN7 E hd U hu (fun s => actualBostGeomBaseMapN7 A L s) q unique pushout

#print axioms actualBostGeomSameN7
end Q484.HeightFull
