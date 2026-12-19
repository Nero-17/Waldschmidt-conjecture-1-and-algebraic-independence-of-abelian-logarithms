import Q484.HeightFull.ActualPolarLawVVVBaseOrigin
import Q484.HeightFull.ActualBostKernelAtZero

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Q484.Local
open Q484.AddSection Q484.AddChange
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem actualVVVOriginZeroN7 {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (a b : K)
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b))
    (h : (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1)
    (pivot : pivotRatios e 1 (0 : C.pointsOver ℂ) h = ![0,1,0])
    (o : Spec (.of K) ⟶ (actionPolarOpen e b).toScheme)
    (ho : o ≫ (actionPolarOpen e b).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ C.variety).left)
    {X : Scheme.{0}} (p : Spec (.of K) ⟶ X)
    (F G : X ⟶ (actionPolarOpen e b).toScheme) (pf : p ≫ F = o) (pg : p ≫ G = o) :
    let S := actionPolarParam e b
    let D := (vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2)
    p.appTop (F.appTop S) = 0 ∧ p.appTop (F.appTop D) = 0 ∧
    p.appTop (G.appTop S) = 0 ∧ p.appTop (G.appTop D) = 0 := by
  have hs := actualBostKernelParam e b o ho h pivot
  obtain ⟨d,hd,_⟩ := actualPolarLawChart e a b he image
  have hw : o.appTop ((vectorOpenLE C (actionPolarLe e b)).left.appTop
      (-vectorOpenPivotRatio e 2)) = 0 := by
    rw [hd,map_mul,map_pow,hs]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,pf,hs]
  · rw [← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,pf,hw]
  · rw [← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,pg,hs]
  · rw [← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,pg,hw]

#print axioms actualVVVOriginZeroN7
end Q484.HeightFull
