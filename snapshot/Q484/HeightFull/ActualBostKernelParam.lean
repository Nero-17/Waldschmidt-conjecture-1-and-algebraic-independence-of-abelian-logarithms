import Q484.HeightFull.ActionPolarParam
import Q484.HeightFull.ActionOriginLift

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)

theorem actualBostKernelParam
    (o : Spec (.of K) ⟶ (actionPolarOpen e b).toScheme)
    (ho : o ≫ (actionPolarOpen e b).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left)
    (h : (0 : A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1)
    (pivot : pivotRatios e 1 (0 : A.pointsOver ℂ) h = ![0,1,0]) :
    o.appTop (actionPolarParam e b) = 0 := by
  let x : Over.mk (𝟙 (Spec (.of K))) ⟶ vectorOpen A (actionPolarOpen e b) :=
    Over.homMk o (by
      change o ≫ (actionPolarOpen e b).ι ≫ A.variety.hom = _
      rw [← Category.assoc,ho,Over.w])
  have hx : x ≫ vectorOpenMap A (actionPolarOpen e b) = 1 := Over.OverMorphism.ext ho
  have he : ev (fieldPointArrow K ℂ ≫ x) (actionPolarParam e b) = 0 := by
    change ev ((fieldPointArrow K ℂ ≫ x) ≫ vectorOpenLE A (actionPolarLe e b))
      (-vectorOpenPivotRatio e 0) = 0
    have hp : ((fieldPointArrow K ℂ ≫ x) ≫ vectorOpenLE A (actionPolarLe e b)) ≫
        vectorOpenMap A (e ⁻¹ᵁ U K 1) = (0 : A.pointsOver ℂ).toMul := by
      have eq : vectorOpenLE A (actionPolarLe e b) ≫ vectorOpenMap A (e ⁻¹ᵁ U K 1) =
          vectorOpenMap A (actionPolarOpen e b) :=
        Over.OverMorphism.ext (Scheme.homOfLE_ι _ (actionPolarLe e b))
      rw [Category.assoc,eq,Category.assoc,hx,MonObj.comp_one]
      rfl
    rw [vectorOpenPivot e _ _ hp h,pivot]
    exact neg_zero
  have hn := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom (algebraMap K ℂ))) (o.appTop (actionPolarParam e b))
  apply (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.injective
  rw [map_zero]
  apply (algebraMap K ℂ).injective
  rw [map_zero]
  exact hn.symm.trans he

#print axioms actualBostKernelParam
end Q484.HeightFull
