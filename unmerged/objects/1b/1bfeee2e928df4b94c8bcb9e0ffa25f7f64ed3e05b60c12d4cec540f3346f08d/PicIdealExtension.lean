import Q484.HeightFull.PicIdealComplement
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency true

variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))
attribute [local instance] sectionAlgebra
variable [GrpObj (Q484.Mixed.schemeTorus K Unit)]

def PicIdealMilne (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    [IsClosedImmersion zero]
    (vec : ∀ a : E, (ℂ →ₗ[ℂ] ℂ) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left}) : Prop :=
  ∃ (_ : GrpObj (picIdealTotal C L zero)) (_ : IsCommMonObj (picIdealTotal C L zero))
    (_ : IsMonHom (picIdealProj C L zero))
    (inc : schemeTorus K Unit ⟶ picIdealTotal C L zero)
    (_ : IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ picIdealTotal C L zero from inc)),
    IsPullback inc (lineBase _) (picIdealProj C L zero) (1 : Over.mk (𝟙 _) ⟶ C.variety) ∧
    ∀ y : schemePoints (picIdealTotal C L zero) (Over.mk (fieldSpecMap K ℂ)),
    ∀ (a : E) (v : ℂ →ₗ[ℂ] ℂ),
      y.toMul.left ≫ (picIdealInc C L zero).left = (vec a v).val → ∀ l : ℂˣ,
      (y.toMul * (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc)).left ≫
        (picIdealInc C L zero).left = (vec a ((l : ℂ) • v)).val

theorem picIdealExtension
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (x : BK)
    (a b : K) (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b))
    (origin : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
    (regular : ∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e b,
      (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C h).left.appTop (actionPolarParam e b) ≠ 0)

    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) [IsClosedImmersion zero]
    (vec : ∀ a : E, (ℂ →ₗ[ℂ] ℂ) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    (zeroEq : ∀ a, (vec a 0).val = a.toMul.left ≫ zero)

    (hom : ∀ (basis : E → ℂ ≃ₗ[ℂ] ℂ)
      (V Z : C.variety.left.Opens) (p q : E → ℂ),
      picIdealFrame e b V (fun a => (basis a).symm (p a)) →
      picIdealFrame e b Z (fun a => (basis a).symm (q a)) →
      ∀ U : C.variety.left.Opens, U ≤ V → U ≤ ((pointTranslation x).left ⁻¹ᵁ Z) →
        ActionPolarHomChart (M:=fun _ => ℂ) L zero
          (restrictPoints C.variety (fieldPointArrow K ℂ) x) basis vec U p q) 
    (milne : PicIdealMilne (C:=C) L zero vec) :
    ∃ (T : Over (Spec (.of K))) (_ : GrpObj T) (_ : IsCommMonObj T)
      (πT : T ⟶ C.variety) (_ : IsMonHom πT), Nonempty (ActionPicBundle πT e x) := by
  obtain ⟨grp,comm,proj,inc,hinc,sq,scalar⟩ := milne
  letI := grp
  letI := comm
  letI := proj
  letI := hinc
  refine ⟨picIdealTotal C L zero,grp,comm,picIdealProj C L zero,proj,?_⟩
  exact picIdealBundle (π:=picIdealProj C L zero) e x a b he image origin regular
    inc sq L zero (picIdealInc C L zero) (picIdealComplement C L zero) vec zeroEq scalar hom

#print axioms picIdealExtension
end Q484.HeightFull
