import Q484.HeightFull.PicSourceBasis
import Q484.HeightFull.PicSourceFrame

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
variable {K : Type} [Field K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
attribute [local instance] sectionAlgebra

/-- A generator of the ideal is normalized inside its fibre at the origin.
Its image as a function vanishes there, so evaluation in the ground field
can only be used on the punctured open. -/
theorem picPrincipalOfIdeal
    {M : E → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    [FiniteDimensional ℂ (M 0)] (dim : Module.finrank ℂ (M 0) = 1)
    (away : ∀ a : E, a ≠ 0 → M a ≃ₗ[ℂ] ℂ)
    (frame : C.variety.left.Opens → (∀ a : E, M a) → Prop)
    (W : C.variety.left.Opens) (f : Γ((vectorOpen C W).left, ⊤))
    (locality : ∀ s t, frame W s →
      (∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W → s a = t a) → frame W t)
    (generator : ∃ s : ∀ a : E, M a, frame W s ∧ s 0 ≠ 0 ∧
      ∀ (a : E) (ha : a ≠ 0) (hw : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W),
        away a ha (s a) = ev (vectorOpenPoint C W a hw) f) :
    ∃ b : M 0 ≃ₗ[ℂ] ℂ, ∀ basis : ∀ a : E, M a ≃ₗ[ℂ] ℂ,
      basis 0 = b → (∀ a h, basis a = away a h) →
      frame W (fun a => (basis a).symm (picSourceGenerator C W f a)) := by
  obtain ⟨s, hs, h0, heval⟩ := generator
  refine ⟨picNormalizedBasis dim (s 0) h0, ?_⟩
  intro basis atOrigin onAway
  apply locality s _ hs
  intro a hw
  apply (basis a).injective
  rw [LinearEquiv.apply_symm_apply]
  by_cases ha : a = 0
  · subst a
    rw [atOrigin, picNormalizedBasis_apply]
    simp [picSourceGenerator]
  · rw [onAway a ha, heval a ha hw]
    simp [picSourceGenerator, ha, hw]

#print axioms picPrincipalOfIdeal
end Q484.HeightFull
