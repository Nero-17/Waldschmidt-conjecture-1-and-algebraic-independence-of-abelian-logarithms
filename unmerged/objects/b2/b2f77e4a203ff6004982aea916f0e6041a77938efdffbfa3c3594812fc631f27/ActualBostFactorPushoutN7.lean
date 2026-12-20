import Q484.HeightFull.ActualBostFactorRealizeN7
import Q484.HeightFull.ActualBostFactorArrowN7
import Q484.HeightFull.ActualBostFactorCoverN7
import Q484.HeightFull.ActualBostFactorSectionsN7

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  {A : AbelianVariety K} [CharZero K] [IsAlgClosed L]

theorem actualBostFactorPushoutN7 (src : VectorExtension (actualBostGeomBaseN7 A L))
    (q : ∀ F : VectorExtension A, ActualBostGeometricArrowN7 src F) :
    ∀ (E : VectorExtension A) (hd : E.degree = 1) (F : VectorExtension A) (a : Fin F.degree → L),
      (∀ (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L))
        (v : Fin src.degree → Γ(T.left,⊤)) (w : Fin E.degree → Γ(T.left,⊤)),
        E.kernel T w = Additive.ofMul ((actualBostToTestsN7 (q E)).app s
          (src.kernel (actualBostTestN7 s) v).toMul) →
        F.kernel T (fun j => w ⟨0,by omega⟩ * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (a j))) =
          Additive.ofMul ((actualBostToTestsN7 (q F)).app s
            (src.kernel (actualBostTestN7 s) v).toMul)) →
      ∃ f : ActualBostPushedArrowN7 E F L,
        ∀ (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L)) (z : Γ(T.left,⊤)),
          actualBostTestLiftN7 (E:=E) s (E.kernel T (fun _ => z)).toMul ≫ f.val =
            actualBostTestLiftN7 (E:=F) s (F.kernel T (fun j =>
              z * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (a j)))).toMul := by
  intro E hd F a sq
  obtain ⟨f,hf⟩ := actualBostFactorArrowN7 (actualBostToTestsN7 (q E))
    (actualBostToTestsN7 (q F)) a hd sq
    (actualBostFactorCoverN7 (actualBostToTestsN7 (q E)) (actualBostToTestsN7 (q F))
      a hd (actualBostFactorSectionsN7 src))
  refine ⟨actualBostFactorRealizeN7 f,?_⟩
  intro T s z
  rw [actualBostFactorRealizeAppN7]
  exact congrArg (actualBostTestLiftN7 (E:=F) s) (congrArg Additive.toMul (hf T s z).symm)

#print axioms actualBostFactorPushoutN7
end Q484.HeightFull
