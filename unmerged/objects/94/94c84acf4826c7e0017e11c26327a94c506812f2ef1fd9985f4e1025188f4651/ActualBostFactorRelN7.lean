import Q484.HeightFull.ActualBostGeomSquareN7
import Q484.HeightFull.ActualBostArrowLinearGlue
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  {A : AbelianVariety K} [CharZero K] [IsAlgClosed L]
  {U : VectorExtension (actualBostGeomBaseN7 A L)} {E F : VectorExtension A}
  (p : ActualBostTestArrowN7 U E) (q : ActualBostTestArrowN7 U F)
  (a : Fin F.degree → L)

def actualBostFactorRelN7 (h : E.degree = 1) {T : Over (Spec (.of K))}
    (s : T ⟶ Over.mk (fieldSpecMap K L)) (x : T ⟶ E.total) (y : T ⟶ F.total) : Prop :=
  ∃ (u : actualBostTestN7 s ⟶ U.total) (w : Fin E.degree → Γ(T.left,⊤)),
    Additive.ofMul x = Additive.ofMul (p.app s u) + E.kernel T w ∧
    Additive.ofMul y = Additive.ofMul (q.app s u) + F.kernel T
      (fun j => w ⟨0,by omega⟩ * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (a j)))
end Q484.HeightFull
