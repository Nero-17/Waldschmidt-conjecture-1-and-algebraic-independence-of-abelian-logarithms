import Q484.HeightFull.ActionPolarSource
import Q484.HeightFull.ActionPolarTrivial
import Q484.HeightFull.ActionPolarHomCoord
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

/-- The fibre of Hom(I, tₓ*I) in coordinates in the two ideal fibres. -/
noncomputable def actionPolarHomFiber
    (L : Over C.variety.left) (r : E)
    {M : E → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (basis : ∀ a, M a ≃ₗ[ℂ] ℂ)
    (vec : ∀ a : E, (M a →ₗ[ℂ] M (a+r)) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    (a : E) : ℂ ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left} :=
  (actionPolarHomCoord (basis a) (basis (a+r))).toEquiv.trans (vec a)

/-- A trivialization from two local ideal generators sends 1 to the map
carrying the first generator to the second. -/
def ActionPolarHomChart
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) (r : E)
    {M : E → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (basis : ∀ a, M a ≃ₗ[ℂ] ℂ)
    (vec : ∀ a : E, (M a →ₗ[ℂ] M (a+r)) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    (U : C.variety.left.Opens) (p q : E → ℂ) : Prop :=
  ∃ t : 𝔸(Unit; U.toScheme) ≅ pullback L.hom U.ι,
    t.hom ≫ pullback.snd L.hom U.ι = (𝔸(Unit; U.toScheme) ↘ U.toScheme) ∧
    homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0) ≫ t.hom ≫ pullback.fst L.hom U.ι = U.ι ≫ zero ∧
    ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U,
      ∃ g : M a →ₗ[ℂ] M (a+r), g ((basis a).symm (p a)) = (basis (a+r)).symm (q (a+r)) ∧
        homOfVector (vectorOpenPoint C U a h).left (fun _ : Unit => 1) ≫ t.hom ≫ pullback.fst L.hom U.ι =
          (vec a g).val

theorem actionPolarHomFrame
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) (r : E)
    {M : E → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (basis : ∀ a, M a ≃ₗ[ℂ] ℂ)
    (vec : ∀ a : E, (M a →ₗ[ℂ] M (a+r)) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    (U : C.variety.left.Opens) (p q : E → ℂ)
    (nz : ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U → p a ≠ 0)
    (chart : ActionPolarHomChart L zero r basis vec U p q) :
    Nonempty (ActionPolarFrame (C:=C) L zero U (fun a _ =>
      (actionPolarHomFiber L r basis vec a (q (a+r) / p a)).val)) := by
  obtain ⟨t,ho,hz,he⟩ := chart
  apply actionPolarTrivial L zero U _ t ho hz
  intro a h
  obtain ⟨g,hg,hv⟩ := he a h
  have hne : basis a ((basis a).symm (p a)) ≠ 0 := by simpa using nz a h
  have hcoord := actionPolarHomCoord_eq (basis a) (basis (a+r)) _ _ hne g hg
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at hcoord
  rw [hv,hcoord]
  rfl

#print axioms actionPolarHomFrame
end Q484.HeightFull
