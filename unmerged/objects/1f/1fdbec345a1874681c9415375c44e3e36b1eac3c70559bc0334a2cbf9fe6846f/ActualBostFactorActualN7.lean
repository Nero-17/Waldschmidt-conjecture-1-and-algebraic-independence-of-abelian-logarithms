import Q484.HeightFull.ActualBostFactorSectionsN7
import Q484.HeightFull.ActualBostFactorCoverN7
import Q484.HeightFull.ActualBostFactorArrowN7
import Q484.HeightFull.ActualBostGeomUniqueN7
import Q484.HeightFull.ActualBostGeomDiagN7
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  {A : AbelianVariety K} [CharZero K] [IsAlgClosed L]

theorem actualBostFactorActualN7 (E : VectorExtension A) (hd : E.degree = 1)
    (U : VectorExtension (actualBostGeomBaseN7 A L)) (hu : U.degree = 1)
    (q : ∀ F : VectorExtension A, ActualBostGeometricArrowN7 U F)
    (unique : ∀ F (g : ActualBostGeometricArrowN7 U F), g = q F)
    : actualBostLineComparison E L := by
  refine actualBostGeomSquareN7 E hd U hu q unique ?_
  intro F a sq
  exact actualBostFactorArrowN7 (actualBostToTestsN7 (q E)) (actualBostToTestsN7 (q F)) a hd sq
    (actualBostFactorCoverN7 (actualBostToTestsN7 (q E)) (actualBostToTestsN7 (q F)) a hd (actualBostFactorSectionsN7 U))
#print axioms actualBostFactorActualN7
end Q484.HeightFull

