import Q484.HeightFull.ActualVUUBase
open NumberField Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 13000000
set_option Elab.async false
variable {K : Type} [Field K] [Algebra K ℂ] {curve : AbelianVariety K}
    (emb : curve.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion emb] (b : K)
local notation "σ" => curve.variety.hom
local notation "μ₀" => (fst curve.variety curve.variety * snd curve.variety curve.variety).left
local notation "O₀" => (emb ⁻¹ᵁ U K 2)
local notation "V₀" => (actionPolarOpen emb b)
local notation "F₁" => pullback.fst σ σ
local notation "F₂" => pullback.snd σ σ
set_option backward.isDefEq.respectTransparency false
local notation "M₀" => ((F₁ ⁻¹ᵁ (V₀) ⊓ F₂ ⁻¹ᵁ (O₀) ⊓ μ₀ ⁻¹ᵁ (O₀)) : (pullback σ σ).Opens)
variable {X : Scheme.{0}} (π : X ⟶ curve.variety.left)
local notation "X₀" => (Over.mk (π ≫ σ))

theorem actualVUUBaseDense [Smooth π]
    (j : 𝔸(Unit; (V₀).toScheme) ⟶ X)
    (hj : IsPullback (𝔸(Unit; (V₀).toScheme) ↘ (V₀).toScheme) j (V₀).ι π)
    (o : Spec (.of K) ⟶ (V₀).toScheme)
    (ho : o ≫ (V₀).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ curve.variety).left)
    (dense : Dense (O₀ : Set curve.variety.left)) :
    let pr : X₀ ⟶ curve.variety := Over.homMk π rfl
    let zero := actualBostKernelPoint pr V₀ j hj o ho (𝟙_ (Over (Spec (.of K)))) 0
    let axis := (lift (toUnit X₀ ≫ zero) (𝟙 X₀)).left ≫ pairBase π σ
    Dense ((axis ⁻¹ᵁ M₀ : X.Opens) : Set X) := by
  intro pr zero axis
  have hz : zero ≫ pr = 1 := by
    apply Over.OverMorphism.ext
    exact actualBostKernelProjection pr V₀ j hj o ho _ 0
  have ha : axis = (lift (1 : X₀ ⟶ curve.variety) pr).left := by
    unfold axis
    apply pullback.hom_ext
    · rw [Category.assoc,pairBase,pullback.lift_fst,← Category.assoc]
      rw [show (lift (toUnit X₀ ≫ zero) (𝟙 X₀)).left ≫ pullback.fst (π ≫ σ) (π ≫ σ) =
        (toUnit X₀ ≫ zero).left from congrArg (fun g : X₀ ⟶ X₀ => g.left)
          (lift_fst (toUnit X₀ ≫ zero) (𝟙 X₀))]
      have h : (toUnit X₀ ≫ zero) ≫ pr = 1 := by
        rw [Category.assoc,hz,MonObj.comp_one]
      exact (congrArg CommaMorphism.left h).trans
        (congrArg CommaMorphism.left (lift_fst (1 : X₀ ⟶ curve.variety) pr)).symm
    · rw [Category.assoc,pairBase,pullback.lift_snd,← Category.assoc]
      rw [show (lift (toUnit X₀ ≫ zero) (𝟙 X₀)).left ≫ pullback.snd (π ≫ σ) (π ≫ σ) =
        (𝟙 X) from congrArg (fun g : X₀ ⟶ X₀ => g.left)
          (lift_snd (toUnit X₀ ≫ zero) (𝟙 X₀))]
      exact (congrArg CommaMorphism.left ((Category.id_comp pr).trans
        (lift_snd (1 : X₀ ⟶ curve.variety) pr).symm))
  have h₁ : axis ≫ F₁ = ((X₀).hom ≫ o) ≫ (V₀).ι := by
    rw [ha, actualBostKernelOrigin V₀ o ho X₀]
    exact congrArg CommaMorphism.left (lift_fst (1 : X₀ ⟶ curve.variety) pr)
  have h₂ : axis ≫ F₂ = π := by
    rw [ha]
    exact congrArg CommaMorphism.left (lift_snd (1 : X₀ ⟶ curve.variety) pr)
  have h₃ : axis ≫ μ₀ = π := by
    rw [ha]
    have h : lift (1 : X₀ ⟶ curve.variety) pr ≫
        (fst curve.variety curve.variety * snd curve.variety curve.variety) = pr := by
      rw [MonObj.comp_mul,lift_fst,lift_snd,one_mul]
    exact congrArg CommaMorphism.left h
  rw [dense_iff_inter_open]
  intro U hU hn
  obtain ⟨_,⟨x,hx,rfl⟩,hy⟩ := dense_iff_inter_open.mp dense (π '' U)
    (π.isOpenMap U hU) (hn.image π)
  refine ⟨x,hx,⟨?_,?_⟩,?_⟩
  · change (axis ≫ F₁) x ∈ (V₀)
    rw [h₁]
    exact (((X₀).hom ≫ o) x).property
  · change (axis ≫ F₂) x ∈ (O₀)
    rw [h₂]
    exact hy
  · change (axis ≫ μ₀) x ∈ (O₀)
    rw [h₃]
    exact hy

#print axioms actualVUUBaseDense
end
end Q484.HeightFull.ActualVectorAtlas
