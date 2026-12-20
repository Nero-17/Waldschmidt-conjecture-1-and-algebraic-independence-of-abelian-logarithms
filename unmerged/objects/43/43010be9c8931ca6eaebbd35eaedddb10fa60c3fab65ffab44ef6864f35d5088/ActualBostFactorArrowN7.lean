import Q484.HeightFull.ActualBostFactorUniqueN7
import Q484.HeightFull.ActualBostFactorPullN7
import Q484.HeightFull.ActualBostFactorProjN7
import Q484.HeightFull.ActualBostFactorMulN7
import Q484.HeightFull.ActualBostArrowLinearNormalize
import Q484.HeightFull.ActualBostFactorRelN7
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  {A : AbelianVariety K} [CharZero K] [IsAlgClosed L]
  {U : VectorExtension (actualBostGeomBaseN7 A L)} {E F : VectorExtension A}

theorem actualBostFactorArrowN7 (p : ActualBostTestArrowN7 U E)
    (q : ActualBostTestArrowN7 U F) (a : Fin F.degree → L) (hd : E.degree = 1)
    (sq : ∀ (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L))
      (v : Fin U.degree → Γ(T.left,⊤)) (w : Fin E.degree → Γ(T.left,⊤)),
      E.kernel T w = Additive.ofMul (p.app s (U.kernel (actualBostTestN7 s) v).toMul) →
      F.kernel T (fun j => w ⟨0,by omega⟩ * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (a j))) =
        Additive.ofMul (q.app s (U.kernel (actualBostTestN7 s) v).toMul))
    (cover : ∀ (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L)) (x : T ⟶ E.total),
      ∃ V : T.left.OpenCover.{0}, ∀ i : V.I₀, ∃ y, actualBostFactorRelN7 p q a hd (actualBostInc V i ≫ s) (actualBostInc V i ≫ x) y) :
    ∃ f : ActualArrowOver E F L, actualBostAll f a := by
  apply actualBostGlueNormalize hd
  refine actualBostGlueTranslate (fun {_} => actualBostFactorRelN7 p q a hd) ?_ ?_ cover a ?_ ?_
  · intro T R s x y h j
    exact actualBostFactorPullN7 p q a hd h j
  · intro T s x y y' h h'
    exact actualBostFactorUniqueN7 p q a hd sq h h'
  · intro T s x y h
    exact (actualBostFactorProjN7 p q a hd h).symm
  · intro T s x y h z
    exact actualBostFactorMulN7 (p:=p) (q:=q) (a:=a) (hd:=hd) (s:=s) h
      (actualBostFactorKernelN7 (p:=p) (q:=q) (a:=a) (hd:=hd) (s:=s) z)
#print axioms actualBostFactorArrowN7
end Q484.HeightFull
