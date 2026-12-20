import Q484.HeightFull.ActualBostArrowAddOfConstant
import Q484.HeightFull.ActualBostArrowAddConstant
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E F : VectorExtension A} {b : Fin F.degree → L}

namespace ActualBostTranslation
variable [CharZero K] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
def normalize (u : ActualBostTranslation E F b) (hd : E.degree = 1) : ActualArrowOver E F L :=
  u.normalizeOfConstant hd (actualBostArrowAddConstant A L)

theorem normalizeKernel (u : ActualBostTranslation E F b) (hd : E.degree = 1)
    (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L)) (a : Γ(T.left,⊤)) :
    Additive.ofMul ((u.normalize hd).app s (E.kernel T (fun _ => a)).toMul) =
      F.kernel T (fun i => a * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i))) :=
  u.normalizeOfConstantKernel hd (actualBostArrowAddConstant A L) T s a
#print axioms normalizeKernel
end ActualBostTranslation
end
end Q484.HeightFull

