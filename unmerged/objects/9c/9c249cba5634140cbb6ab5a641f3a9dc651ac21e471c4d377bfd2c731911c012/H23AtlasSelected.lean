import Q484.HeightFull.ActualBostSelectedBridge
import Q484.HeightFull.ActualBostFactorActualN7
import Q484.HeightFull.ActualPolarPeriodFactorN7
import Q484.HeightFull.ActualBostUniversalEndN7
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
open Q484.Crystal
set_option Elab.async false
local notation "O₀" => (emb ⁻¹ᵁ U K 2)
local notation "V₀" => (actionPolarOpen emb b)
local notation "L₀" => (((pullback.fst σ σ) ⁻¹ᵁ (O₀) ⊓ (pullback.snd σ σ) ⁻¹ᵁ (O₀) ⊓ μ₀ ⁻¹ᵁ (O₀)) : (pullback σ σ).Opens)

local notation "U₁" => (emb ⁻¹ᵁ U K 2)
local notation "V₁" => (actionPolarOpen emb b)
local notation "F₁" => pullback.fst σ σ
local notation "F₂" => pullback.snd σ σ


local notation "X₀" => (Over.mk (π ≫ σ))
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
open Q484.JointCrystal Q484.HeightFull.MarkedArchClassical
attribute [local instance] ActionJinModel.group ActionJinModel.comm
open scoped Classical
include rep in
theorem h23AtlasSelected [IrreducibleSpace curve.variety.left] (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b) (he : emb ≫ projection (Fin 3) K = curve.variety.hom)


    (a : K) (image : Set.range emb = ↑(vectorCubicSet a b))
    [NumberField K]
    (W : WeierstrassCurve.Affine K)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (ha₄ : W.a₄ = a) (ha₆ : W.a₆ = b)
    [((W.baseChange K).baseChange ℂ).toProjective.IsElliptic]
    (data : VectorArchInput (A:=curve) emb W) (hfour : (markedShort g₂ g₃).a₄ = algebraMap K ℂ a)

    (src : VectorExtension (actualBostGeomBaseN7 curve (AlgebraicClosure K))) (hs : src.degree = 1)
    (q : ∀ F : VectorExtension curve, ActualBostGeometricArrowN7 src F)
    (unique : ∀ F (g : ActualBostGeometricArrowN7 src F), g = q F)
    (c₂ c₃ : K) [(markedShort c₂ c₃).IsElliptic]
    (jin : ActionJinModel (markedShort c₂ c₃).a₄ (markedShort c₂ c₃).a₆)
    (origin : ActionJinOrigin jin)
    (formula : (∀ archEmb : K →+* ℂ, letI := archEmb.toAlgebra; letI := vectorArchShortElliptic c₂ c₃ archEmb
    ∀ x y : Over.mk (fieldSpecMap K ℂ) ⟶ jin.X,
      ∀ P Q R : ellipticTriple (((markedShort c₂ c₃).baseChange K).baseChange ℂ).toProjective,
        Normalized (L := ℂ) (K := K) (I := Fin 3) (x.left ≫ jin.i) P.val →
        Normalized (L := ℂ) (K := K) (I := Fin 3) (y.left ≫ jin.i) Q.val →
        Normalized (L := ℂ) (K := K) (I := Fin 3) ((x*y).left ≫ jin.i) R.val →
        vectorCubicCases ((((markedShort c₂ c₃).baseChange K).baseChange ℂ).toProjective).a₄ P.val Q.val R.val))
    (i : jin.X ≅ curve.variety) (ih : IsMonHom i.hom) (ii : IsMonHom i.inv) :
    ActualBostSelectedInput c₂ c₃ := by
  obtain ⟨E,hd,hu⟩ := actualPolarPeriodFactorN7 emb b u rep hb he a image W ha₁ ha₂ ha₃ ha₄ ha₆
    data hfour (AlgebraicClosure K) src hs q unique
  exact ⟨jin,origin,formula,curve,i,ih,ii,E,actualBostFactorActualN7 E hd src hs q unique,
    fun _ => ⟨hu,hd⟩⟩

#print axioms h23AtlasSelected
end
end Q484.HeightFull.ActualVectorAtlas
