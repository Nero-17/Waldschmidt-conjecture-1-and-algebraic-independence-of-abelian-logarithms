import Q484.HeightFull.ActualUUVSample
import Q484.HeightFull.ActualUUVOrigin
import Q484.HeightFull.ActualUUVAll
import Q484.HeightFull.ActualComplexTestBasic
import Q484.HeightFull.ActualVectorAtlasGroupPolar
import Q484.HeightFull.ActualPolarCoverFiveJoin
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

set_option backward.isDefEq.respectTransparency false
local notation "U₁" => (emb ⁻¹ᵁ U K 2)
local notation "V₁" => (actionPolarOpen emb b)
local notation "F₁" => pullback.fst σ σ
local notation "F₂" => pullback.snd σ σ

include rep in
theorem actualUUVInstallShared [IrreducibleSpace curve.variety.left]
    (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b)
    (a : K) (he : emb ≫ projection (Fin 3) K = σ)
    (image : Set.range emb = ↑(vectorCubicSet a b))
    (L : (pullback σ σ).Opens)
    (f g : L.toScheme ⟶ (U₁).toScheme) (h : L.toScheme ⟶ (V₁).toScheme)
    (hf : f ≫ (U₁).ι = L.ι ≫ F₁) (hg : g ≫ (U₁).ι = L.ι ≫ F₂)
    (hh : h ≫ (V₁).ι = L.ι ≫ μ₀) :
    ∃ (D : Γ(L.toScheme,⊤)) (B : (pullback σ σ).Opens)
      (k : B.toScheme ⟶ L.toScheme) (c : BaseCorrection U₁ V₁ σ B),
      (∀ φ : Γ(L.toScheme,⊤) →+* ℂ, φ (h.appTop (actionPolarParam emb b)) = 0 → φ D = 1) ∧
      (∀ t : L.toScheme, t ∈ L.toScheme.basicOpen D → L.ι t ∈ B) ∧
      k ≫ L.ι = B.ι ∧ (k ≫ h) ≫ (V₁).ι = B.ι ≫ μ₀ ∧
      c.first = .inl (k ≫ f) ∧ c.secondInput = .inl (k ≫ g) ∧
      (∀ r : (CP₀).left ⟶ B.toScheme, (r ≫ k).appTop (h.appTop (actionPolarParam emb b)) = 0 →
        r.appTop c.value = 0) ∧
      OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A:=curve) I₀ F₁ F₂)
        (actualUUUSlope (A:=curve) I₀ F₁ F₂ u) c (.inr (k ≫ h)) := by
  obtain ⟨D,unit,B,k,c,hk,basic,first,second,zero,law⟩ :=
    actualUUVBaseZero emb a b he image L f g h hf hg
  have out : (k ≫ h) ≫ (V₁).ι = B.ι ≫ μ₀ := by
    rw [Category.assoc,hh,← Category.assoc,hk]
  refine ⟨D,B,k,c,unit,basic,hk,out,first,second,fun r => zero r,?_⟩
  exact actualUUVSample emb b u rep hb c k f g h
    (by rw [Category.assoc,hf,← Category.assoc,hk])
    (by rw [Category.assoc,hg,← Category.assoc,hk]) out law

#print axioms actualUUVInstallShared
end
end Q484.HeightFull.ActualVectorAtlas
