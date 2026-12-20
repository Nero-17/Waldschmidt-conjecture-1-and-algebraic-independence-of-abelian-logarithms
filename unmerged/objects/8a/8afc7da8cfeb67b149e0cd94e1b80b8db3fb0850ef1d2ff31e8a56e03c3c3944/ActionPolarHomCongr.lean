import Q484.HeightFull.ActionPolarHomFrame
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open Q484.AddChange Q484.AddSection Q484.Local Q484.Height.IntegralTorus
open Q484.Height Q484.Height.MarkedUnit Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
variable {K : Type} [Field K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))

theorem actionPolarHomCongr
    {L : Over C.variety.left} {zero : C.variety.left ⟶ L.left} {r : E}
    {M : E → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    {basis : ∀ a, M a ≃ₗ[ℂ] ℂ}
    {vec : ∀ a : E, (M a →ₗ[ℂ] M (a+r)) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left}}
    {U : C.variety.left.Opens} {p q p' q' : E → ℂ}
    (h : ActionPolarHomChart L zero r basis vec U p q)
    (hp : ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U → p a = p' a)
    (hq : ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U → q (a+r) = q' (a+r)) :
    ActionPolarHomChart L zero r basis vec U p' q' := by
  obtain ⟨t, ht, hz, he⟩ := h
  refine ⟨t, ht, hz, ?_⟩
  intro a ha
  rw [← hp a ha, ← hq a ha]
  exact he a ha

theorem actionPolarTranslationMem (x : BK) (W : C.variety.left.Opens) (a : E)
    (h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ (pointTranslation x).left ⁻¹ᵁ W) :
    (a + restrictPoints C.variety (fieldPointArrow K ℂ) x).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W := by
  have ht : (a.toMul ≫ pointTranslation x).left (⊥ : PrimeSpectrum ℂ) ∈ W := h
  rw [actionTranslationComplex C x a] at ht
  exact ht

#print axioms actionPolarHomCongr
#print axioms actionPolarTranslationMem
end Q484.HeightFull
