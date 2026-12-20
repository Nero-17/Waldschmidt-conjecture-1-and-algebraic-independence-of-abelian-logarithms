import Q484.HeightFull.ActualBostGeomPushedN7
import Q484.HeightFull.ActualBostGeomSquareN7
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  {A : AbelianVariety K} [CharZero K] [IsAlgClosed L]

theorem actualBostGeomPushArrowN7 (E : VectorExtension A) (hd : E.degree = 1)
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
      ∃ f : ActualBostPushedArrowN7 E F L,
        ∀ (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L)) (z : Γ(T.left,⊤)),
          actualBostTestLiftN7 (E:=E) s (E.kernel T (fun _ => z)).toMul ≫ f.val =
            actualBostTestLiftN7 (E:=F) s (F.kernel T (fun j =>
              z * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (a j)))).toMul) :
    actualBostLineComparison E L := by
  refine actualBostGeomSquareN7 E hd U hu q unique ?_
  intro F a sq
  obtain ⟨f,hf⟩ := pushout F a sq
  refine ⟨actualBostPushedN7 f,?_⟩
  intro T s z
  have h := congrArg (actualBostAmbientForgetN7 F.total L s) (hf T s z)
  rw [actualBostTestLiftForgetN7] at h
  exact congrArg Additive.ofMul h.symm

#print axioms actualBostGeomPushArrowN7
end Q484.HeightFull
