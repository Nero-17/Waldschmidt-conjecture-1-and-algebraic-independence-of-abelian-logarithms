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
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))
open Q484.Height.IntegralTorus
local notation "H" => schemePoints C.variety (Over.mk (fieldSpecMap K F))


open Q484.Height Q484.Height.MarkedUnit Filter Topology






open Q484.AddGraph Q484.Main Q484.Curve WeierstrassCurve.Projective

open Q484.Height.MarkedProjection

local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))

attribute [local instance] sectionAlgebra

/-- Local generators of the origin ideal and the functorial Hom trivialization.
The basis at the origin is normalized by the chosen local generator. -/
structure ActionPicTrivial
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) (x : BK)
    {M : E → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (basis : ∀ a, M a ≃ₗ[ℂ] ℂ)
    (vec : ∀ a : E, (M a →ₗ[ℂ] M (a + restrictPoints C.variety (fieldPointArrow K ℂ) x)) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    (W : C.variety.left.Opens) (f : Γ((vectorOpen C W).left, ⊤)) where
  frame : C.variety.left.Opens → (E → ℂ) → Prop
  away : frame (actionPolarAway C 0) (fun _ => 1)
  generator : E → ℂ
  near : frame W generator
  origin : generator 0 = 1
  eval : ∀ (a : E) (ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W),
    a ≠ 0 → generator a = ev (vectorOpenPoint C W a ha) f
  hom : ∀ (U V Z : C.variety.left.Opens) (p q : E → ℂ), frame V p → frame Z q →
    U ≤ V → U ≤ ((pointTranslation x).left ⁻¹ᵁ Z) →
      ActionPolarHomChart L zero (restrictPoints C.variety (fieldPointArrow K ℂ) x) basis vec U p q

end Q484.HeightFull
