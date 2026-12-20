import Q484.HeightFull.PicIdealFrame
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
attribute [local instance] sectionAlgebra

variable (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)

def picIdealFrame (W : C.variety.left.Opens) (s : E → ℂ) : Prop :=
  (W = actionPolarAway C 0 ∧ ∀ y : E, y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W → s y = 1) ∨
  ∃ (hw : W ≤ e ⁻¹ᵁ U K 1) (f : Γ((vectorOpen C W).left, ⊤))
    (ho : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W ⊓ actionPolarOpen e b)
    (v : Γ((vectorOpen C (W ⊓ actionPolarOpen e b)).left, ⊤)),
    Ideal.span ({(vectorOpenLE C hw).left.appTop (vectorOpenPivotRatio e 0),
      (vectorOpenLE C hw).left.appTop (vectorOpenPivotRatio e 2)} :
      Set Γ((vectorOpen C W).left, ⊤)) = Ideal.span ({f} : Set Γ((vectorOpen C W).left, ⊤)) ∧
    IsUnit v ∧ (vectorOpenLE C (show W ⊓ actionPolarOpen e b ≤ W from inf_le_left)).left.appTop f =
      (vectorOpenLE C (show W ⊓ actionPolarOpen e b ≤ actionPolarOpen e b from inf_le_right)).left.appTop
        (actionPolarParam e b) * v ∧
    s 0 = ev (vectorOpenPoint C _ 0 ho) v ∧
    ∀ (y : E), y ≠ 0 → ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W,
      s y = ev (vectorOpenPoint C W y hy) f

theorem picIdealLocal (W : C.variety.left.Opens) (s t : E → ℂ)
    (hs : picIdealFrame e b W s)
    (ht : ∀ y : E, y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W → s y = t y) :
    picIdealFrame e b W t := by
  rcases hs with ⟨h,h'⟩ | ⟨hw,f,ho,v,hf,hv,he,hz,ha⟩
  · exact Or.inl ⟨h,fun y hy => (ht y hy).symm.trans (h' y hy)⟩
  · exact Or.inr ⟨hw,f,ho,v,hf,hv,he,(ht 0 ho.1).symm.trans hz,
      fun y hn hy => (ht y hy).symm.trans (ha y hn hy)⟩

theorem picIdealSection (a : K)
    (cubic : vectorOpenPivotRatio e 2 = (vectorOpenPivotRatio e 0)^3 +
      algebraMap K _ a * vectorOpenPivotRatio e 0 * (vectorOpenPivotRatio e 2)^2 +
      algebraMap K _ b * (vectorOpenPivotRatio e 2)^3)
    {W : C.variety.left.Opens} (hw : W ≤ e ⁻¹ᵁ U K 1)
    (ho : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W ⊓ actionPolarOpen e b)
    (f : Γ((vectorOpen C W).left, ⊤))
    (hf : Ideal.span ({(vectorOpenLE C hw).left.appTop (vectorOpenPivotRatio e 0),
      (vectorOpenLE C hw).left.appTop (vectorOpenPivotRatio e 2)} :
      Set Γ((vectorOpen C W).left, ⊤)) = Ideal.span ({f} : Set Γ((vectorOpen C W).left, ⊤)))
    [IsDomain Γ((vectorOpen C (W ⊓ actionPolarOpen e b)).left, ⊤)]
    (hn : (vectorOpenLE C (show W ⊓ actionPolarOpen e b ≤ actionPolarOpen e b from inf_le_right)).left.appTop
        (actionPolarParam e b) ≠ 0) :
    ∃ s : E → ℂ, picIdealFrame e b W s ∧ s 0 ≠ 0 ∧
      ∀ (y : E), y ≠ 0 → ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W,
        s y = ev (vectorOpenPoint C W y hy) f := by
  obtain ⟨v,hv,he⟩ := picIdealUnit hn
    (picIdealOverlap e b a cubic hw inf_le_left inf_le_right f hf)
  let c := ev (vectorOpenPoint C _ 0 ho) v
  let s : E → ℂ := fun y => if y = 0 then c else picSourceGenerator C W f y
  have hz : s 0 = c := if_pos rfl
  have ha (y : E) (hy : y ≠ 0) (h : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W) :
      s y = ev (vectorOpenPoint C W y h) f := by unfold s; rw [if_neg hy, picSourceGenerator, if_neg hy, dif_pos h]
  exact ⟨s,Or.inr ⟨hw,f,ho,v,hf,hv,he,hz,ha⟩,by rw [hz]; exact (hv.map (ev (vectorOpenPoint C _ 0 ho))).ne_zero,ha⟩
#print axioms picIdealSection
end Q484.HeightFull
