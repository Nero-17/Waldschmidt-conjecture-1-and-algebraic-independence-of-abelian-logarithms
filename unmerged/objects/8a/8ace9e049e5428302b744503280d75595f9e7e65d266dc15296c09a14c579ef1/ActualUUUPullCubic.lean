import Q484.Rank.BaseReduced
import Q484.HeightFull.ActualPolarLawPointCubic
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
attribute [local instance] sectionAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
theorem actualUUUAffineCubic (a : K)
    (he : emb ≫ projection (Fin 3) K = curve.variety.hom)
    (image : Set.range emb = ↑(vectorCubicSet a b)) :
    let coeff : K → Γ((vectorOpen curve O₀).left,⊤) :=
      fun k => ((vectorOpen curve O₀).hom).appTop ((Scheme.ΓSpecIso (.of K)).inv k)
    (η₀)^2 = (ξ₀)^3 + coeff a * ξ₀ + coeff b := by
  intro coeff
  let T := vectorOpen curve O₀
  letI : LocallyOfFiniteType T.hom := by
    change LocallyOfFiniteType ((O₀).ι ≫ σ)
    infer_instance
  letI : IsReduced T.left := by
    change IsReduced (O₀).toScheme
    haveI : Smooth ((O₀).ι ≫ σ) := by infer_instance
    exact Q484.Rank.reduced_smooth_scheme ((O₀).ι ≫ σ)
  apply sub_eq_zero.mp
  apply picIdealComplexExt T
  intro i
  let y : curve.pointsOver ℂ := Additive.ofMul (i ≫ vectorOpenMap curve O₀)
  have hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O₀ :=
    (i.left (⊥ : PrimeSpectrum ℂ)).property
  have h (j : Fin 3) : ev i (actualAffinePivotRatio emb j) = pivotRatios emb 2 y hy j := by
    have hj := actualAffinePivot emb i y rfl hy j
    rw [map_neg] at hj
    exact neg_injective hj
  have hc (k : K) : ev i (coeff k) = algebraMap K ℂ k := by
    change (Scheme.ΓSpecIso (.of ℂ)).hom ((i.left ≫ T.hom).appTop
      ((Scheme.ΓSpecIso (.of K)).inv k)) = _
    rw [show i.left ≫ T.hom = fieldSpecMap K ℂ from Over.w i]
    have hn := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K ℂ)))
      ((Scheme.ΓSpecIso (.of K)).inv k)
    exact hn.trans (congrArg (algebraMap K ℂ)
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).inv_hom_id k))
  have hv := vectorCubicValue (A:=curve) (F:=ℂ) emb he a b image y 2 hy
  have hz : pivotRatios emb 2 y hy 2 = 1 := by
    unfold pivotRatios
    rw [ratio_diag,map_one,map_one,map_one]
  simp only [vectorCubicForm,map_sub,map_mul,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_C,hz] at hv
  simp only [map_sub,map_add,map_mul,map_pow,h,hc]
  linear_combination hv

theorem actualUUUPullCubic (a : K)
    (he : emb ≫ projection (Fin 3) K = curve.variety.hom)
    (image : Set.range emb = ↑(vectorCubicSet a b))
    (f g : (L₀).toScheme ⟶ (O₀).toScheme)
    (hf : f ≫ (O₀).ι = (L₀).ι ≫ pullback.fst σ σ)
    (hg : g ≫ (O₀).ι = (L₀).ι ≫ pullback.snd σ σ) :
    ∃ a₄ a₆ : Γ((L₀).toScheme,⊤),
      (f.appTop η₀)^2=(f.appTop ξ₀)^3+a₄*f.appTop ξ₀+a₆ ∧
      (g.appTop η₀)^2=(g.appTop ξ₀)^3+a₄*g.appTop ξ₀+a₆ := by
  let coeff : K → Γ((vectorOpen curve O₀).left,⊤) :=
    fun k => ((vectorOpen curve O₀).hom).appTop ((Scheme.ΓSpecIso (.of K)).inv k)
  have same (k : K) : f.appTop (coeff k) = g.appTop (coeff k) := by
    have eq : f ≫ (O₀).ι ≫ σ = g ≫ (O₀).ι ≫ σ := by
      rw [← Category.assoc,hf,← Category.assoc g,hg,Category.assoc,Category.assoc,
        pullback.condition]
    exact congrArg (fun h => h.appTop ((Scheme.ΓSpecIso (.of K)).inv k)) eq
  have cubic : (η₀)^2 = (ξ₀)^3 + coeff a * ξ₀ + coeff b :=
    actualUUUAffineCubic emb b a he image
  refine ⟨f.appTop (coeff a),f.appTop (coeff b),?_,?_⟩
  · simpa only [map_add,map_mul,map_pow] using congrArg f.appTop cubic
  · rw [same a,same b]
    simpa only [map_add,map_mul,map_pow] using congrArg g.appTop cubic

#print axioms actualUUUAffineCubic
#print axioms actualUUUPullCubic
end
end Q484.HeightFull.ActualVectorAtlas

