import Q484.HeightFull.ActualBostPointValue
import Q484.HeightFull.VectorOpenTower

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

theorem actualOriginCoordinatePoint {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} (V : A.variety.left.Opens)
    (p : Spec (.of ℂ) ⟶ V.toScheme) (hp : p ≫ V.ι ≫ A.variety.hom = fieldSpecMap K ℂ)
    {I : Type} (x : I → Γ(V.toScheme,⊤)) (P : MvPolynomial I ℂ) :
    let a := pullback.fst (V.ι ≫ A.variety.hom) (fieldSpecMap K ℂ)
    let b := pullback.snd (V.ι ≫ A.variety.hom) (fieldSpecMap K ℂ)
    letI : Algebra ℂ Γ(pullback (V.ι ≫ A.variety.hom) (fieldSpecMap K ℂ),⊤) := vectorOpenAlgebra (K:=ℂ) (Over.mk b)
    let r := actualBostPointLift (A:=A) V p hp
    picGeoComplexRing (r.appTop (aeval (fun i => a.appTop (x i)) P)) =
      aeval (fun i => picGeoComplexRing (p.appTop (x i))) P := by
  intro a b
  letI : Algebra ℂ Γ(pullback (V.ι ≫ A.variety.hom) (fieldSpecMap K ℂ),⊤) := vectorOpenAlgebra (K:=ℂ) (Over.mk b)
  let r := actualBostPointLift (A:=A) V p hp
  have hs : r ≫ b = 𝟙 _ := pullback.lift_snd _ _ _
  have hf : r ≫ a = p := pullback.lift_fst _ _ _
  let ev : Γ(pullback (V.ι ≫ A.variety.hom) (fieldSpecMap K ℂ),⊤) →ₐ[ℂ] ℂ :=
    { (picGeoComplexRing.toRingHom.comp r.appTop.hom) with
      commutes' := by
        intro c
        change picGeoComplexRing (r.appTop (b.appTop (picGeoComplexRing.symm c))) = c
        rw [← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,hs,Scheme.Hom.id_appTop]
        exact picGeoComplexRing.apply_symm_apply c }
  have h : ev.comp (aeval (fun i => a.appTop (x i))) =
      (aeval (fun i => picGeoComplexRing (p.appTop (x i))) : MvPolynomial I ℂ →ₐ[ℂ] ℂ) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    change picGeoComplexRing (r.appTop (a.appTop (x i))) = _
    rw [← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,hf]
  exact DFunLike.congr_fun h P

#print axioms actualOriginCoordinatePoint
end Q484.HeightFull
