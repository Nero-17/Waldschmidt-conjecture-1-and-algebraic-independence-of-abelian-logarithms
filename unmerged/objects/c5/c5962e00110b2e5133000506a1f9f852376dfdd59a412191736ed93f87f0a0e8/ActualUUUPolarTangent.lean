import Q484.HeightFull.ActualUUUTangent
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

local notation "ξ₀" => actualAffinePivotRatio emb 0
local notation "η₀" => actualAffinePivotRatio emb 1
include rep in
theorem actualUUUPolarTangent
    (f g r : (L₀).toScheme ⟶ (O₀).toScheme)
    (hf : f ≫ (O₀).ι = (L₀).ι ≫ pullback.fst σ σ)
    (hg : g ≫ (O₀).ι = (L₀).ι ≫ pullback.snd σ σ)
    (hr : r ≫ (O₀).ι = (L₀).ι ≫ μ₀)
    (a₄ a₆ : Γ((L₀).toScheme,⊤))
    (ef : (f.appTop η₀)^2=(f.appTop ξ₀)^3+a₄*f.appTop ξ₀+a₆)
    (eg : (g.appTop η₀)^2=(g.appTop ξ₀)^3+a₄*g.appTop ξ₀+a₆)
    (B : (pullback σ σ).Opens)
    (sec : ∀ R T : curve.pointsOver ℂ, R ≠ 0 → T ≠ 0 → R + T ≠ 0 →
        markedX (u R) ≠ markedX (u T) →
        (lift R.toMul T.toMul).left (⊥ : PrimeSpectrum ℂ) ∈ B) :
    ∃ (D : (pullback σ σ).Opens) (q : D.toScheme ⟶ (O₀).toScheme)
      (c : BaseCorrection O₀ V₀ σ D),
      q ≫ (O₀).ι = D.ι ≫ μ₀ ∧
      OnPatch (actionPolarParam emb b) μ₀
        (actualUUUTest (A:=curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ))
        (actualUUUSlope (A:=curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ) u) c (.inl q) ∧
      ∀ P Q : curve.pointsOver ℂ, P ≠ 0 → Q ≠ 0 → P + Q ≠ 0 →
        (lift P.toMul Q.toMul).left (⊥ : PrimeSpectrum ℂ) ∈ B ⊔ D := by
  obtain ⟨D,p,c,hp,h₁,h₂,chord,_,tan⟩ :=
    actualUUUTangentOpen (A:=curve) (U:=O₀) (V:=V₀) (L:=L₀)
      f g hf hg ξ₀ η₀ a₄ a₆ ef eg
  refine ⟨D,p ≫ r,c,by rw [Category.assoc,hr,← Category.assoc,hp],?_,?_⟩
  · exact actualUUUShared emb u rep I₀ V₀ inf_le_left (pullback.fst σ σ)
      (pullback.snd σ σ) μ₀ c (p ≫ f) (p ≫ g) (p ≫ r) h₁ h₂ chord
      (polarCoordinate (V:=V₀) (actionPolarParam emb b))
  intro P Q hP hQ hs
  have chart := actualUUUChartIff (A:=curve) (W:=markedShort g₂ g₃) emb u rep
  obtain ⟨w,hw⟩ := actualUUUOriginPair (A:=curve) (U:=O₀) P Q
    ((chart _).mpr hP) ((chart _).mpr hQ) ((chart _).mpr hs)
  obtain ⟨x,y,hx,ep,_,yp⟩ := actualUUURead emb u rep f w P (by
    rw [hf,← Category.assoc,hw]
    exact congrArg CommaMorphism.left (lift_fst P.toMul Q.toMul))
  obtain ⟨X,Y,hX,eq,_,yq⟩ := actualUUURead emb u rep g w Q (by
    rw [hg,← Category.assoc,hw]
    exact congrArg CommaMorphism.left (lift_snd P.toMul Q.toMul))
  have hn : u P + u Q ≠ 0 := by
    rw [← map_add]
    exact fun h => hs (u.injective (h.trans (map_zero u).symm))
  rw [ep,eq] at hn
  rcases actualUUUPoint hx hX hn with h | h
  · exact Or.inl (sec P Q hP hQ hs (by rw [ep,eq]; exact (sub_ne_zero.mp h).symm))
  · obtain ⟨t,ht⟩ := tan w (by
      change picGeoComplexRing (w.appTop (g.appTop η₀)) +
        picGeoComplexRing (w.appTop (f.appTop η₀)) ≠ 0
      rw [yq,yp]
      exact h)
    rw [← hw,← ht]
    exact Or.inr (t (⊥ : PrimeSpectrum ℂ)).property

#print axioms actualUUUPolarTangent
end
end Q484.HeightFull.ActualVectorAtlas
