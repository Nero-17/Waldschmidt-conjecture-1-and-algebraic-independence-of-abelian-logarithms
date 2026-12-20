import Q484.JointCrystal.CurveComplexPresentation
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ] [Algebra K ℂ]
    {W : WeierstrassCurve.Affine K}
theorem entry75Reify (p : CurvePresentation W L)
    (A : AbelianVariety K) (b : A.pointsOver L ≃+ (W.baseChange L).Point)
    (c : A.pointsOver ℂ ≃+ ((W.baseChange L).baseChange ℂ).Point)
    (hA : p.A = A) (hb : HEq p.b b) (hc : HEq p.c c) :
    (⟨A,b,c,p.exp,p.Λ,p.hexp,p.hinj,p.exactness⟩ : CurvePresentation W L) = p := by
  cases p
  cases hA
  cases eq_of_heq hb
  cases eq_of_heq hc
  rfl
#print axioms entry75Reify
end Q484.JointCrystal
