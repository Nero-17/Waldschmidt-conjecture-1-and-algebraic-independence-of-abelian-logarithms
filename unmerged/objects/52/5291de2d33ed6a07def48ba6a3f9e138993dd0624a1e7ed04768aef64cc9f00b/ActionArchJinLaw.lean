import Q484.HeightFull.ActionCubicJin
import Q484.HeightFull.VectorCubicLaw

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Curve
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra K ℂ] {a b : K} {A : AbelianVariety K}
attribute [local instance] ActionJinModel.group ActionJinModel.comm
variable [DecidableEq ℂ]

def ActionArchJinLaw (jin : ActionJinModel a b)
    (W : WeierstrassCurve.Projective ℂ) [W.IsElliptic] : Prop :=
  ∀ x y : schemePoints jin.X (Over.mk (fieldSpecMap K ℂ)), ∀ P Q R : ellipticTriple W,
    Normalized (L := ℂ) (K := K) (I := Fin 3) (x.toMul.left ≫ jin.i) P.val →
    Normalized (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ jin.i) Q.val →
    Normalized (L := ℂ) (K := K) (I := Fin 3) ((x+y).toMul.left ≫ jin.i) R.val →
    tripleToAffine W R = tripleToAffine W P + tripleToAffine W Q

theorem actionArchJinLaw (jin : ActionJinModel a b) (j : A.variety.left ⟶ space (Fin 3) K)
    (e : jin.X ≅ A.variety) [IsMonHom e.inv] (he : e.hom.left ≫ j = jin.i)
    (W : WeierstrassCurve.Projective ℂ) [W.IsElliptic] (law : ActionArchJinLaw jin W) :
    ∀ x y : A.pointsOver ℂ, ∀ P Q R : ellipticTriple W,
      Normalized (L := ℂ) (K := K) (I := Fin 3) (x.toMul.left ≫ j) P.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ j) Q.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) ((x+y).toMul.left ≫ j) R.val →
      tripleToAffine W R = tripleToAffine W P + tripleToAffine W Q := by
  let f : A.pointsOver ℂ →+ schemePoints jin.X (Over.mk (fieldSpecMap K ℂ)) :=
    AddMonoidHom.mk' (fun x => Additive.ofMul (x.toMul ≫ e.inv))
      (fun x y => congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul e.inv))
  have hf (x : A.pointsOver ℂ) : (f x).toMul.left ≫ jin.i = x.toMul.left ≫ j := by
    change (x.toMul ≫ e.inv).left ≫ jin.i = _
    rw [← he, ← Category.assoc, ← Over.comp_left, Category.assoc, e.inv_hom_id, Category.comp_id]
  intro x y P Q R hx hy hr
  apply law (f x) (f y) P Q R
  · rwa [hf]
  · rwa [hf]
  · rwa [← map_add, hf]

#print axioms actionArchJinLaw
end Q484.HeightFull
