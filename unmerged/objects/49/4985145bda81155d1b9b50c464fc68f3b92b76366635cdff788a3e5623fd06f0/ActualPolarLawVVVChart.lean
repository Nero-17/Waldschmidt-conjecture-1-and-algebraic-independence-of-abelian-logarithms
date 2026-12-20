import Q484.HeightFull.ActualPolarCoverFiveCases
import Q484.HeightFull.ActualAffineCoordinateProduct
import Q484.HeightFull.ActualPolarLawVVVOrigin
namespace Q484.HeightFull
set_option quotPrecheck false
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open CategoryTheory.Limits
open ActualVectorAtlas
open Q484.Crystal
open CartesianMonoidalCategory
variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
local notation "σ" => C.variety.hom
local notation "F₁" => pullback.fst σ σ
local notation "F₂" => pullback.snd σ σ
local notation "N₀" => ((fst C.variety C.variety * snd C.variety C.variety)⁻¹).left
local notation "V" => actionPolarOpen e b
local notation "Ω" => ((F₁ ⁻¹ᵁ (V) ⊓ F₂ ⁻¹ᵁ (V) ⊓ N₀ ⁻¹ᵁ (V)) : (pullback σ σ).Opens)

theorem actualPolarLawVVVChart
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    [IrreducibleSpace C.variety.left] (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b)
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (a₄ : K) (ha₄ : (markedShort g₂ g₃).a₄ = algebraMap K ℂ a₄)
    (image : Set.range e = ↑(vectorCubicSet a₄ b))
    (o : Spec (.of ℂ) ⟶ (V).toScheme)
    (ho : o ≫ (V).ι = (1 : Over.mk (fieldSpecMap K ℂ) ⟶ C.variety).left)
    (hs : o.appTop (actionPolarParam e b) = 0)
    (hw : o.appTop ((vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2)) = 0) :
    ∃ (Cv : (pullback σ σ).Opens) (qv f g : Cv.toScheme ⟶ (V).toScheme)
      (patch : BaseCorrection (e ⁻¹ᵁ U K 2) (V) σ Cv),
      qv ≫ (V).ι = Cv.ι ≫ (fst C.variety C.variety * snd C.variety C.variety).left ∧
      polarPairIn (A := C) Cv 0 0 ∧
      patch.first = .inr f ∧ patch.secondInput = .inr g ∧
      f ≫ (V).ι = Cv.ι ≫ F₁ ∧ g ≫ (V).ι = Cv.ι ≫ F₂ ∧
      (∀ (hz : (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1),
        pivotRatios e 1 (0 : C.pointsOver ℂ) hz = ![0,1,0] →
        ∀ o₀ : Spec (.of K) ⟶ (V).toScheme,
        o₀ ≫ (V).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ C.variety).left →
        ∀ t : Spec (.of K) ⟶ Cv.toScheme, t ≫ f = o₀ → t.appTop patch.value = 0) ∧
      let O := (e ⁻¹ᵁ U K 2) ⊓ actionPolarOpen e b
      OnPatch (actionPolarParam e b) (fst C.variety C.variety * snd C.variety C.variety).left
        (actualUUUTest (A:=C) O F₁ F₂) (actualUUUSlope (A:=C) O F₁ F₂ u) patch (.inr qv) := by
  obtain ⟨M,⟨x,hx⟩,f,g,left,right,run⟩ :=
    actualPolarLawVVVOrigin e b u rep hb he a₄ ha₄ image o ho hs hw
  let k := M.ι ≫ (Ω).ι
  haveI : IsOpenImmersion k := by unfold k; infer_instance
  let Cv := k.opensRange
  have hr : Set.range Cv.ι = Set.range k := by
    rw [Scheme.Opens.range_ι] <;> rfl
  let a := IsOpenImmersion.lift k Cv.ι hr.le
  have ha : a ≫ k = Cv.ι := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨qv,_,_,_,patch,hf,hg,_,_,hv,hzero,law⟩ := run Cv a ha
  refine ⟨Cv,qv,a ≫ f.left,a ≫ g.left,patch,hv,?_,hf,hg,?_,?_,hzero,law⟩
  · let i := IsOpenImmersion.lift Cv.ι k hr.ge
    have hi : i ≫ Cv.ι = k := IsOpenImmersion.lift_fac _ _ _
    refine ⟨x ≫ i,?_⟩
    rw [Category.assoc,hi]
    exact hx
  · rw [Category.assoc,left,← Category.assoc]
    exact congrArg (fun v => v ≫ F₁) ha
  · rw [Category.assoc,right,← Category.assoc]
    exact congrArg (fun v => v ≫ F₂) ha

#print axioms actualPolarLawVVVChart
end Q484.HeightFull
