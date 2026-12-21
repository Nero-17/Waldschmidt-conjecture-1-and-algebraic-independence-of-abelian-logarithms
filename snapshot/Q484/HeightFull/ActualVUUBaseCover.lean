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

/-- Lift every point of the punctured unit axis using the same basic open. -/
theorem actualVUUBaseCover
    (affMem : ∀ Q : curve.pointsOver ℂ, Q ≠ 0 →
      Q.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O₀)
    (oc : Spec (.of ℂ) ⟶ (V₀).toScheme)
    (hoc : oc ≫ (V₀).ι = (1 : Over.mk (fieldSpecMap K ℂ) ⟶ curve.variety).left)
    (hs : oc.appTop (actionPolarParam emb b) = 0)
    (v : (M₀).toScheme ⟶ (V₀).toScheme)
    (hv : v ≫ (V₀).ι = (M₀).ι ≫ F₁)
    (B : (pullback σ σ).Opens)
    (mem : ∀ z : Spec (.of ℂ) ⟶ (M₀).toScheme,
      z.appTop (v.appTop (actionPolarParam emb b)) = 0 →
      ∃ t : Spec (.of ℂ) ⟶ B.toScheme, t ≫ B.ι = z ≫ (M₀).ι) :
    ∀ Q : curve.pointsOver ℂ, Q ≠ 0 → polarPairIn (A:=curve) B 0 Q := by
  intro Q hQ
  let P : curve.pointsOver ℂ := 0
  let t := (lift P.toMul Q.toMul).left
  have first : t ≫ F₁ = P.toMul.left :=
    congrArg CommaMorphism.left (lift_fst P.toMul Q.toMul)
  have secondMap : t ≫ F₂ = Q.toMul.left :=
    congrArg CommaMorphism.left (lift_snd P.toMul Q.toMul)
  have sumMap : t ≫ μ₀ = (P + Q).toMul.left := by
    have h : lift P.toMul Q.toMul ≫ (fst curve.variety curve.variety * snd curve.variety curve.variety) =
        P.toMul * Q.toMul := by rw [MonObj.comp_mul,lift_fst,lift_snd]
    exact congrArg CommaMorphism.left h
  have origin : oc ≫ (V₀).ι = P.toMul.left := hoc
  have inc : Set.range t ⊆ Set.range (M₀).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    have ez : z = (⊥ : PrimeSpectrum ℂ) := @Subsingleton.elim (PrimeSpectrum ℂ) _ _ _
    refine ⟨⟨?_,?_⟩,?_⟩
    · change (t ≫ F₁) z ∈ V₀
      rw [first,← origin]
      exact (oc z).property
    · change (t ≫ F₂) z ∈ O₀
      rw [secondMap,ez]
      exact affMem Q hQ
    · change (t ≫ μ₀) z ∈ O₀
      rw [sumMap,ez,show P + Q = Q from zero_add Q]
      exact affMem Q hQ
  let z := IsOpenImmersion.lift (M₀).ι t inc
  have hz : z ≫ (M₀).ι = t := IsOpenImmersion.lift_fac _ _ _
  have same : z ≫ v = oc := by
    apply (cancel_mono (V₀).ι).mp
    rw [Category.assoc,hv,← Category.assoc,hz,first,origin]
  have zero : z.appTop (v.appTop (actionPolarParam emb b)) = 0 := by
    change (z ≫ v).appTop (actionPolarParam emb b) = 0
    rw [same]
    exact hs
  obtain ⟨w,hw⟩ := mem z zero
  exact ⟨w,hw.trans hz⟩

#print axioms actualVUUBaseCover
end
end Q484.HeightFull.ActualVectorAtlas
