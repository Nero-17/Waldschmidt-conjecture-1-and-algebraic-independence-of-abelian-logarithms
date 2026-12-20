import Q484.HeightFull.ActionPolarHomFrame
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F]
    {C : AbelianVariety K} {T : Over (Spec (CommRingCat.of K))} [GrpObj T]
    [IsCommMonObj T]
    [Algebra K F] [Algebra K ℂ] [Algebra F ℂ] [IsScalarTower K F ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))

theorem actionPolarHomChart_congr
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) (r : E)
    {M : E → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (basis : ∀ a, M a ≃ₗ[ℂ] ℂ)
    (vec : ∀ a : E, (M a →ₗ[ℂ] M (a+r)) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    (U : C.variety.left.Opens) (p q : E → ℂ)
    (p' q' : E → ℂ)
    (hp : ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U → p a = p' a)
    (hq : ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U → q (a+r) = q' (a+r)) :
    ActionPolarHomChart L zero r basis vec U p q ↔
      ActionPolarHomChart L zero r basis vec U p' q' := by
  constructor
  · rintro ⟨t, ho, hz, he⟩
    refine ⟨t, ho, hz, fun a h => ?_⟩
    obtain ⟨g, hg, hv⟩ := he a h
    exact ⟨g, by rw [← hp a h, ← hq a h]; exact hg, hv⟩
  · rintro ⟨t, ho, hz, he⟩
    refine ⟨t, ho, hz, fun a h => ?_⟩
    obtain ⟨g, hg, hv⟩ := he a h
    exact ⟨g, by rw [hp a h, hq a h]; exact hg, hv⟩

#print axioms actionPolarHomChart_congr
end Q484.HeightFull
