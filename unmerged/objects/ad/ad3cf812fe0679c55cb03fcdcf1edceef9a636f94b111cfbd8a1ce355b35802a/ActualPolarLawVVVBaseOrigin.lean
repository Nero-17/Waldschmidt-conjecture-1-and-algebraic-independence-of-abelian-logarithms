import Q484.HeightFull.ActualPolarLawVVVBase
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.AddSection
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Main
open scoped CategoryTheory.MonObj
open CartesianMonoidalCategory
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
local notation "σ" => C.variety.hom
local notation "F₁" => pullback.fst σ σ
local notation "F₂" => pullback.snd σ σ
local notation "N₀" => ((fst C.variety C.variety * snd C.variety C.variety)⁻¹).left
local notation "V" => actionPolarOpen e b
local notation "Ω" => ((F₁ ⁻¹ᵁ (V) ⊓ F₂ ⁻¹ᵁ (V) ⊓ N₀ ⁻¹ᵁ (V)) : (pullback σ σ).Opens)

theorem actualPolarLawVVVBaseOrigin {P : Scheme.{0}} (o : P ⟶ (V).toScheme)
    (z : P ⟶ pullback σ σ)
    (h₁ : z ≫ F₁ = o ≫ (V).ι) (h₂ : z ≫ F₂ = o ≫ (V).ι)
    (h₃ : z ≫ N₀ = o ≫ (V).ι)
    (F G H : (Ω).toScheme ⟶ (V).toScheme)
    (hF : F ≫ (V).ι = (Ω).ι ≫ F₁) (hG : G ≫ (V).ι = (Ω).ι ≫ F₂)
    (hH : H ≫ (V).ι = (Ω).ι ≫ N₀) :
    ∃ p : P ⟶ (Ω).toScheme, p ≫ (Ω).ι = z ∧ p ≫ F = o ∧ p ≫ G = o ∧ p ≫ H = o := by
  have mem (r : pullback σ σ ⟶ C.variety.left) (hr : z ≫ r = o ≫ (V).ι)
      (x : P) : z x ∈ r ⁻¹ᵁ (V) := by
    change (z ≫ r) x ∈ (V)
    rw [hr]
    exact (o x).property
  have h : Set.range z ⊆ Set.range (Ω).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨mem _ h₁ x,mem _ h₂ x⟩,mem _ h₃ x⟩
  let p := IsOpenImmersion.lift (Ω).ι z h
  have hp : p ≫ (Ω).ι = z := IsOpenImmersion.lift_fac _ _ _
  refine ⟨p,hp,(cancel_mono (V).ι).mp ?_,(cancel_mono (V).ι).mp ?_,(cancel_mono (V).ι).mp ?_⟩
  · rw [Category.assoc,hF,← Category.assoc,hp,h₁]
  · rw [Category.assoc,hG,← Category.assoc,hp,h₂]
  · rw [Category.assoc,hH,← Category.assoc,hp,h₃]
#print axioms actualPolarLawVVVBaseOrigin
end Q484.HeightFull
