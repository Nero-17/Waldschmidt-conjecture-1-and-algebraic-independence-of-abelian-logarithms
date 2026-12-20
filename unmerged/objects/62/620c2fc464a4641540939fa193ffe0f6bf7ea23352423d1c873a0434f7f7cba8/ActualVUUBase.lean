import Q484.HeightFull.ActualUVUFourLaws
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

theorem actualVUUBase :
    ∃ (v : (M₀).toScheme ⟶ (V₀).toScheme) (w outM : (M₀).toScheme ⟶ (O₀).toScheme),
      v ≫ (V₀).ι = (M₀).ι ≫ F₁ ∧ w ≫ (O₀).ι = (M₀).ι ≫ F₂ ∧
      outM ≫ (O₀).ι = (M₀).ι ≫ μ₀ := by
  have restrictMap (r : pullback σ σ ⟶ curve.variety.left) (W : curve.variety.left.Opens)
      (hr : (M₀) ≤ r ⁻¹ᵁ W) :
      ∃ f : (M₀).toScheme ⟶ W.toScheme, f ≫ W.ι = (M₀).ι ≫ r := by
    have h : Set.range ((M₀).ι ≫ r) ⊆ Set.range W.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x,rfl⟩
      exact hr (show (M₀).ι x ∈ (M₀) from x.property)
    exact ⟨IsOpenImmersion.lift W.ι _ h,IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨v,hv⟩ := restrictMap F₁ V₀ (le_trans inf_le_left inf_le_left)
  obtain ⟨w,hw⟩ := restrictMap F₂ O₀ (le_trans inf_le_left inf_le_right)
  obtain ⟨outM,houtM⟩ := restrictMap μ₀ O₀ inf_le_right
  exact ⟨v,w,outM,hv,hw,houtM⟩

#print axioms actualVUUBase
end
end Q484.HeightFull.ActualVectorAtlas
