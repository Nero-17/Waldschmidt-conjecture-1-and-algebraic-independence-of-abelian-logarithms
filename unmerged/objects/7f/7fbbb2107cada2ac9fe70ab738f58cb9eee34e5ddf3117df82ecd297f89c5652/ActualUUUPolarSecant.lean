import Q484.HeightFull.ActualUUUPolarTests
import Q484.HeightFull.ActualUUUShared
import Q484.HeightFull.ActualVectorAtlasGroupShared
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
set_option maxHeartbeats 5400000
variable {K : Type} [Field K] [Algebra K ℂ] {curve : AbelianVariety K}
    (emb : curve.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion emb] (b : K)
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : curve.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : curve.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ emb) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ emb) i hi j)



variable {X : Scheme.{0}} (π : X ⟶ curve.variety.left)
local notation "I₀" => ((emb ⁻¹ᵁ U K 2) ⊓ (actionPolarOpen emb b) : curve.variety.left.Opens)
local notation "σ" => curve.variety.hom
local notation "μ₀" => (fst curve.variety curve.variety * snd curve.variety curve.variety).left
local notation "ν₀" => ((𝟙 curve.variety)⁻¹).left
local notation "CP₀" => Over.mk (Q484.Geometry.fieldSpecMap K ℂ)
open Q484.HeightGrid
set_option Elab.async false
local notation "O₀" => (emb ⁻¹ᵁ U K 2)
local notation "V₀" => (actionPolarOpen emb b)
local notation "L₀" => (((pullback.fst σ σ) ⁻¹ᵁ (O₀) ⊓ (pullback.snd σ σ) ⁻¹ᵁ (O₀) ⊓ μ₀ ⁻¹ᵁ (O₀)) : (pullback σ σ).Opens)

theorem actualUUUPolarSecant [Smooth π] [Smooth (π ≫ σ)]
    (he : emb ≫ projection (Fin 3) K = curve.variety.hom)
    (d : Γ((I₀).toScheme,⊤))
    (hd : d * (curve.variety.left.homOfLE (show I₀ ≤ V₀ from inf_le_right)).appTop (actionPolarParam emb b) = 1)
    (i : 𝔸(Unit; (O₀).toScheme) ⟶ X) (j : 𝔸(Unit; (V₀).toScheme) ⟶ X)
    (hi : IsPullback (𝔸(Unit; (O₀).toScheme) ↘ (O₀).toScheme) i (O₀).ι π)
    {uniform : ℂ →+ curve.pointsOver ℂ}
    {S D P Y ζ : ℂ → ℂ} (disc : SlopeDisc S D P Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (onto : Function.Surjective uniform) (kernel : ∀ z, S z = 0 ↔ uniform z = 0)
    (dense : Dense (O₀ : Set curve.variety.left))
    (aff : ∀ z, S z ≠ 0 → ∃ h, u (uniform z) = .some (P z) (Y z/2) h) :
    ∃ (f g r : (L₀).toScheme ⟶ (O₀).toScheme),
      f ≫ (O₀).ι = (L₀).ι ≫ pullback.fst σ σ ∧
      g ≫ (O₀).ι = (L₀).ι ≫ pullback.snd σ σ ∧
      r ≫ (O₀).ι = (L₀).ι ≫ μ₀ ∧
    ∃ (B : (pullback σ σ).Opens) (p : B.toScheme ⟶ (L₀).toScheme)
      (c : BaseCorrection O₀ V₀ σ B),
      p ≫ (L₀).ι = B.ι ∧ c.first = .inl (p ≫ f) ∧ c.secondInput = .inl (p ≫ g) ∧
      c.value * ((p ≫ g).appTop (actualAffinePivotRatio emb 0)-(p ≫ f).appTop (actualAffinePivotRatio emb 0)) =
        (p ≫ f).appTop (actualAffinePivotRatio emb 1)-(p ≫ g).appTop (actualAffinePivotRatio emb 1) ∧
      ((p ≫ r) ≫ (O₀).ι = B.ι ≫ μ₀) ∧
      (∀ z v : ℂ, S z ≠ 0 → S v ≠ 0 → S (z+v) ≠ 0 → P z ≠ P v →
        ∃ w : Spec (.of ℂ) ⟶ B.toScheme,
          w ≫ B.ι = (lift (uniform z).toMul (uniform v).toMul).left) ∧
      OnPatch (actionPolarParam emb b) μ₀
        (actualUUUTest (A:=curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ))
        (actualUUUSlope (A:=curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ) u) c (.inl (p ≫ r)) ∧
      (∀ R T : curve.pointsOver ℂ, R ≠ 0 → T ≠ 0 → R + T ≠ 0 →
        markedX (u R) ≠ markedX (u T) →
        (lift R.toMul T.toMul).left (⊥ : PrimeSpectrum ℂ) ∈ B) ∧
      ∀ {J H : Type} (F : J → (pullback σ σ).Opens) (G : H → (pullback σ σ).Opens)
        (a : ∀ k, (F k).toScheme ⟶ (O₀).toScheme) (q : ∀ k, (G k).toScheme ⟶ (V₀).toScheme)
        (t : ∀ k, BaseCorrection O₀ V₀ σ (F k)) (e : ∀ k, BaseCorrection O₀ V₀ σ (G k))
        (o : Spec (.of K) ⟶ (V₀).toScheme) (k : J),
        (⟨F k,a k,t k⟩ : uuuPatch (curve:=curve) O₀ V₀) = ⟨B,p ≫ r,c⟩ →
        PolarComm emb b u rep π he d hd i j F G a q t e o ∧
        PolarAssocTest emb b u rep π he d hd i j F G a q t e o := by
  obtain ⟨f,g,r,hf,hg,hr,B,p,c,hp,h₁,h₂,chord,out,reach,tests⟩ :=
    actualUUUPolarTests emb b u rep π he d hd i j hi disc simple onto kernel dense aff
  refine ⟨f,g,r,hf,hg,hr,B,p,c,hp,h₁,h₂,chord,out,reach,?_,?_,tests⟩
  · exact actualUUUShared emb u rep I₀ V₀ inf_le_left (pullback.fst σ σ)
      (pullback.snd σ σ) μ₀ c (p ≫ f) (p ≫ g) (p ≫ r) h₁ h₂ chord
      (polarCoordinate (V:=V₀) (actionPolarParam emb b))
  · intro R T hR hT hsum hX
    obtain ⟨z,rfl⟩ := onto R
    obtain ⟨v,rfl⟩ := onto T
    have hz := mt (kernel z).mp hR
    have hv := mt (kernel v).mp hT
    have hs := mt (kernel (z+v)).mp (by rw [map_add]; exact hsum)
    obtain ⟨_,ez⟩ := aff z hz
    obtain ⟨_,ev⟩ := aff v hv
    rw [ez,ev] at hX
    obtain ⟨w,hw⟩ := reach z v hz hv hs hX
    rw [← hw]
    exact (w (⊥ : PrimeSpectrum ℂ)).property

#print axioms actualUUUPolarSecant
end
end Q484.HeightFull.ActualVectorAtlas
