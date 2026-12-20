import Q484.HeightFull.ActionPicTrivial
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
local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))
attribute [local instance] sectionAlgebra

noncomputable def picSourceGenerator (C : AbelianVariety K)
    (W : C.variety.left.Opens) (f : Γ((vectorOpen C W).left, ⊤))
    (a : schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))) : ℂ :=
  if a = 0 then 1 else
    if ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ (W : Set C.variety.left) then
      ev (vectorOpenPoint C W a ha) f else 1

theorem picSourceTrivial
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) (x : BK)
    {M : E → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (basis : ∀ a, M a ≃ₗ[ℂ] ℂ)
    (vec : ∀ a : E, (M a →ₗ[ℂ] M (a + restrictPoints C.variety (fieldPointArrow K ℂ) x)) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    (W : C.variety.left.Opens) (f : Γ((vectorOpen C W).left, ⊤))
    (aa : ∀ U : C.variety.left.Opens, U ≤ (actionPolarAway C 0) → U ≤ ((pointTranslation x).left ⁻¹ᵁ (actionPolarAway C 0)) →
      ActionPolarHomChart L zero (restrictPoints C.variety (fieldPointArrow K ℂ) x) basis vec U (fun _ => 1) (fun _ => 1))
    (an : ∀ U : C.variety.left.Opens, U ≤ (actionPolarAway C 0) → U ≤ ((pointTranslation x).left ⁻¹ᵁ W) →
      ActionPolarHomChart L zero (restrictPoints C.variety (fieldPointArrow K ℂ) x) basis vec U (fun _ => 1) (picSourceGenerator C W f))
    (na : ∀ U : C.variety.left.Opens, U ≤ W → U ≤ ((pointTranslation x).left ⁻¹ᵁ (actionPolarAway C 0)) →
      ActionPolarHomChart L zero (restrictPoints C.variety (fieldPointArrow K ℂ) x) basis vec U (picSourceGenerator C W f) (fun _ => 1))
    (nn : ∀ U : C.variety.left.Opens, U ≤ W → U ≤ ((pointTranslation x).left ⁻¹ᵁ W) →
      ActionPolarHomChart L zero (restrictPoints C.variety (fieldPointArrow K ℂ) x) basis vec U (picSourceGenerator C W f) (picSourceGenerator C W f))
    : Nonempty (ActionPicTrivial L zero x basis vec W f) := by
  refine ⟨{ frame := fun V p => (V = actionPolarAway C 0 ∧ p = fun _ => 1) ∨ (V = W ∧ p = picSourceGenerator C W f)
            away := Or.inl ⟨rfl,rfl⟩
            generator := picSourceGenerator C W f
            near := Or.inr ⟨rfl,rfl⟩
            origin := by simp [picSourceGenerator]
            eval := by intro a ha h; unfold picSourceGenerator; rw [if_neg h, dif_pos ha]
            hom := ?_ }⟩
  intro U V Z p q hp hq hu hz
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact aa U hu hz
  · exact an U hu hz
  · exact na U hu hz
  · exact nn U hu hz

#print axioms picSourceTrivial
end Q484.HeightFull
