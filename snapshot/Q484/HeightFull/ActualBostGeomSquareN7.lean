import Q484.HeightFull.ActualBostGeomUniqueN7
import Q484.HeightFull.ActualBostGeomDiagN7
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  {A : AbelianVariety K} [CharZero K] [IsAlgClosed L]

theorem actualBostGeomSquareN7 (E : VectorExtension A) (hd : E.degree = 1)
    (U : VectorExtension (actualBostGeomBaseN7 A L)) (hu : U.degree = 1)
    (q : ∀ F : VectorExtension A, ActualBostGeometricArrowN7 U F)
    (unique : ∀ F (g : ActualBostGeometricArrowN7 U F), g = q F)
    (pushout : ∀ (F : VectorExtension A) (a : Fin F.degree → L),
      (∀ (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L))
        (v : Fin U.degree → Γ(T.left,⊤)) (w : Fin E.degree → Γ(T.left,⊤)),
        E.kernel T w = Additive.ofMul ((actualBostToTestsN7 (q E)).app s
          (U.kernel (actualBostTestN7 s) v).toMul) →
        F.kernel T (fun j => w ⟨0,by omega⟩ * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (a j))) =
          Additive.ofMul ((actualBostToTestsN7 (q F)).app s
            (U.kernel (actualBostTestN7 s) v).toMul)) →
      ∃ f : ActualArrowOver E F L, actualBostAll f a) :
    actualBostLineComparison E L := by
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  refine actualBostGeomUniqueN7 E hd U hu q unique ?_
  intro F a ha
  apply pushout F a
  intro T s v w hw
  have h := E.faithful T (hw.trans (actualBostGeomFullN7 (actualBostToTestsN7 (q E)) hu T s v).symm)
  refine Eq.trans ?_ (actualBostGeomFullN7 (actualBostToTestsN7 (q F)) hu T s v)
  apply congrArg (F.kernel T)
  funext j
  rw [h, ← ha j, map_mul, map_mul]
  ring

#print axioms actualBostGeomSquareN7
end Q484.HeightFull
