import Q484.HeightFull.ActualBostGeomEquivN7
import Q484.HeightFull.ActualBostGeomDiagN7

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  {A : AbelianVariety K} [CharZero K] [IsAlgClosed L]

theorem actualBostUniqKernelN7
    (U : VectorExtension (actualBostGeomBaseN7 A L)) (hu : U.degree = 1)
    (q : ∀ F : VectorExtension A, ActualBostGeometricArrowN7 U F)
    (rigid : ∀ (F : VectorExtension A) (x y : ActualBostTestArrowN7 U F),
      (∀ (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L))
        (v : Fin U.degree → Γ(T.left,⊤)),
        x.app s (U.kernel (actualBostTestN7 s) v).toMul =
          y.app s (U.kernel (actualBostTestN7 s) v).toMul) → x = y)
    (coeff : ∀ (F : VectorExtension A) (g : ActualBostGeometricArrowN7 U F),
      actualBostGeomValueN7 (actualBostToTestsN7 g) =
        actualBostGeomValueN7 (actualBostToTestsN7 (q F))) :
    ∀ F (g : ActualBostGeometricArrowN7 U F), g = q F := by
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  intro F g
  let e : ActualBostGeometricArrowN7 U F ≃ ActualBostTestArrowN7 U F := actualBostGeomEquivN7
  apply e.injective
  apply rigid F (actualBostToTestsN7 g) (actualBostToTestsN7 (q F))
  intro T s v
  have h := actualBostGeomFullN7 (actualBostToTestsN7 g) hu T s v
  rw [coeff F g] at h
  exact congrArg Additive.toMul
    (h.symm.trans (actualBostGeomFullN7 (actualBostToTestsN7 (q F)) hu T s v))

#print axioms actualBostUniqKernelN7
end Q484.HeightFull
