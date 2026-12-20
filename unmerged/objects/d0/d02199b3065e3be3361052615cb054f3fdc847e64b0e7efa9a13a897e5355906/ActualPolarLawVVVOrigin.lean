import Q484.HeightFull.ActualAffineCoordinateProduct
import Q484.HeightFull.ActualPolarLawVVVIntegral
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

theorem actualPolarLawVVVOrigin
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
    let S := actionPolarParam e b
    let D := (vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2)
    let unit : Over.mk (fieldSpecMap K ℂ) ⟶ C.variety := 1
    let z := (CartesianMonoidalCategory.lift unit unit).left
    ∃ M : (Ω).toScheme.Opens,
    (∃ x : Spec (.of ℂ) ⟶ M.toScheme, x ≫ M.ι ≫ (Ω).ι = z) ∧
    let T : Over (Spec (.of K)) := Over.mk (M.ι ≫ (Ω).ι ≫ F₁ ≫ σ)
    ∃ f g : T ⟶ vectorOpen C (V),
    f.left ≫ (V).ι = (M.ι ≫ (Ω).ι) ≫ F₁ ∧
    g.left ≫ (V).ι = (M.ι ≫ (Ω).ι) ≫ F₂ ∧
    ∀
      (L : (pullback σ σ).Opens) (a : L.toScheme ⟶ T.left)
      (ha : a ≫ M.ι ≫ (Ω).ι = L.ι),
    let s := f.left.appTop S
    let w := f.left.appTop D
    ∃ pos : L.toScheme ⟶ (actionPolarOpen e b).toScheme,
    pos ≫ (actionPolarOpen e b).ι = a ≫ ((f ≫ vectorOpenMap C _) * (g ≫ vectorOpenMap C _)).left ∧
    ∃ (l c : Γ(T.left,⊤)) (patch : Correction (e ⁻¹ᵁ U K 2) (actionPolarOpen e b) (𝟙 C.variety.left) (pullback.fst C.variety.hom C.variety.hom) (pullback.snd C.variety.hom C.variety.hom) L),
      patch.first = .inr (a ≫ f.left) ∧ patch.secondInput = .inr (a ≫ g.left) ∧
      w = l*s+c ∧ (∃ y, patch.value = a.appTop c*y) ∧
      pos ≫ (actionPolarOpen e b).ι = L.ι ≫ (fst C.variety C.variety * snd C.variety C.variety).left ∧
      (∀ (hz : (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1),
        pivotRatios e 1 (0 : C.pointsOver ℂ) hz = ![0,1,0] →
        ∀ o : Spec (.of K) ⟶ (actionPolarOpen e b).toScheme,
        o ≫ (actionPolarOpen e b).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ C.variety).left →
        ∀ z : Spec (.of K) ⟶ L.toScheme, z ≫ a ≫ f.left = o → z.appTop patch.value = 0) ∧
      let O := (e ⁻¹ᵁ U K 2) ⊓ actionPolarOpen e b
      OnPatch S (fst C.variety C.variety * snd C.variety C.variety).left
        (actualUUUTest (A:=C) O (pullback.fst C.variety.hom C.variety.hom) (pullback.snd C.variety.hom C.variety.hom))
        (actualUUUSlope (A:=C) O (pullback.fst C.variety.hom C.variety.hom) (pullback.snd C.variety.hom C.variety.hom) u) patch (.inr pos) := by
  intro S D unit z
  let j := CartesianMonoidalCategory.lift unit unit
  have h₁ : z ≫ F₁ = unit.left :=
    congrArg (fun v : Over.mk (fieldSpecMap K ℂ) ⟶ C.variety => v.left)
      (CartesianMonoidalCategory.lift_fst unit unit)
  have h₂ : z ≫ F₂ = unit.left :=
    congrArg (fun v : Over.mk (fieldSpecMap K ℂ) ⟶ C.variety => v.left)
      (CartesianMonoidalCategory.lift_snd unit unit)
  let r := fst C.variety C.variety * snd C.variety C.variety
  have hm : j ≫ r = 1 := by
    dsimp only [r]
    rw [MonObj.comp_mul]
    simp only [j,CartesianMonoidalCategory.lift_fst,CartesianMonoidalCategory.lift_snd,unit,one_mul]
  have hn : j ≫ r⁻¹ = 1 := by
    have hh : (j ≫ r⁻¹) * (j ≫ r) = 1 := by
      rw [← MonObj.comp_mul,inv_mul_cancel,MonObj.comp_one]
    rwa [hm,mul_one] at hh
  have h₃ : z ≫ N₀ = unit.left :=
    congrArg (fun v : Over.mk (fieldSpecMap K ℂ) ⟶ C.variety => v.left) hn
  obtain ⟨M,⟨x,hx⟩,f,g,left,right,run⟩ :=
    actualPolarLawVVVIntegral e b u rep hb he a₄ ha₄ image o z
      (h₁.trans ho.symm) (h₂.trans ho.symm) (h₃.trans ho.symm) hs hw
  refine ⟨M,⟨x,hx⟩,f,g,left,right,?_⟩
  let T : Over (Spec (.of K)) := Over.mk (M.ι ≫ (Ω).ι ≫ F₁ ≫ σ)
  have hx₁ : x ≫ (M.ι ≫ (Ω).ι) ≫ F₁ = unit.left := by
    rw [← Category.assoc,hx,h₁]
  have hx₂ : x ≫ (M.ι ≫ (Ω).ι) ≫ F₂ = unit.left := by
    rw [← Category.assoc,hx,h₂]
  let p : Over.mk (fieldSpecMap K ℂ) ⟶ T := Over.homMk x (by
    change x ≫ M.ι ≫ (Ω).ι ≫ F₁ ≫ σ = fieldSpecMap K ℂ
    have hu : unit.left ≫ σ = fieldSpecMap K ℂ := Over.w unit
    simpa only [Category.assoc] using
      (congrArg (fun v : Spec (.of ℂ) ⟶ C.variety.left => v ≫ σ) hx₁).trans hu)
  have p₁ : p ≫ f ≫ vectorOpenMap C _ = 1 := by
    apply Over.OverMorphism.ext
    change x ≫ f.left ≫ (V).ι = unit.left
    rw [left,hx₁]
  have p₂ : p ≫ g ≫ vectorOpenMap C _ = 1 := by
    apply Over.OverMorphism.ext
    change x ≫ g.left ≫ (V).ι = unit.left
    rw [right,hx₂]
  exact run p p₁ p₂

#print axioms actualPolarLawVVVOrigin
end Q484.HeightFull
