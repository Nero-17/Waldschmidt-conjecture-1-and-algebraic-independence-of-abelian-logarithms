import Q484.HeightFull.ActionPolarBilinear
import Q484.HeightFull.ActionPicTrivial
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
local notation "V" => schemePoints T (Over.mk (fieldSpecMap K F))

open Q484.Height Q484.Height.MarkedUnit Filter Topology






open Q484.AddGraph Q484.Main Q484.Curve WeierstrassCurve.Projective

open Q484.Height.MarkedProjection

local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))

attribute [local instance] sectionAlgebra

/-- The punctured Picard line, with the bilinear group law, and local bases of
the ideal of O. The ideal on the plane chart Y≠0 is cut out by X/Y and Z/Y. -/
structure ActionPicBundle (π : T ⟶ C.variety) [IsMonHom π]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K) (x : BK) where
  inc : schemeTorus K Unit ⟶ T
  [hinc : IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T from inc)]
  sq : IsPullback inc (lineBase _) π (1 : Over.mk (𝟙 _) ⟶ C.variety)
  L : Over C.variety.left
  zero : C.variety.left ⟶ L.left
  i : Over.mk π.left ⟶ L
  [hi : IsOpenImmersion i.left]
  complement : Set.range i.left = (Set.range zero)ᶜ
  M : E → Type
  [add : ∀ a, AddCommGroup (M a)]
  [modu : ∀ a, Module ℂ (M a)]
  vec : ∀ a : E, (M a →ₗ[ℂ] M (a + restrictPoints C.variety (fieldPointArrow K ℂ) x)) ≃
      {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left}
  zeroEq : ∀ a, (vec a 0).val = a.toMul.left ≫ zero
  bilinear : ActionPolarBilinear (C:=C) π inc L i
    (restrictPoints C.variety (fieldPointArrow K ℂ) x) M vec
  ideal : ∀ W : C.variety.left.Opens, Ideal Γ((vectorOpen C W).left, ⊤)
  plane : ideal (actionPolarOpen e b) =
    Ideal.span ({(vectorOpenLE C (actionPolarLe e b)).left.appTop (vectorOpenPivotRatio e 0),
      (vectorOpenLE C (actionPolarLe e b)).left.appTop (vectorOpenPivotRatio e 2)} :
      Set Γ((vectorOpen C (actionPolarOpen e b)).left, ⊤))
  localBasis : ∀ (W : C.variety.left.Opens) (f : Γ((vectorOpen C W).left, ⊤)),
    (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W →
    ideal W = Ideal.span ({f} : Set Γ((vectorOpen C W).left, ⊤)) →
    ∃ basis : ∀ a, M a ≃ₗ[ℂ] ℂ, Nonempty (ActionPicTrivial L zero x basis vec W f)

end Q484.HeightFull
