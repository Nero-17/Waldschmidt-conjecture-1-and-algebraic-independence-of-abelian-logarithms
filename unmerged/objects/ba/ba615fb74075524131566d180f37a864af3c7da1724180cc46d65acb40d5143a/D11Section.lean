import Q484.Local.SectionTangent
import Q484.Local.DualDerivative
import Q484.Geometry.Statement
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
namespace Q484.TenBridge
noncomputable section
attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm chartAlgebra
variable (E : AbelianVariety ℚ) (C : RegularChart E.variety E.origin (Fin 1))
local notation "CGerm" => E.variety.left.presheaf.germ C.U (pointSupport E.variety E.origin) C.he

def cubicDualRestriction (v : lieSpace E.variety E.origin) : Γ(E.variety.left, C.U) →ₐ[ℚ] DualNumber ℚ where
  toRingHom := (lieDualPoint v).comp (CGerm).hom
  commutes' := by
    intro q
    have h : ((lieDualPoint v).comp (CGerm).hom).comp (algebraMap ℚ Γ(E.variety.left, C.U)) =
        algebraMap ℚ (DualNumber ℚ) := Subsingleton.elim _ _
    exact DFunLike.congr_fun h q

theorem cubicDualFst (v : lieSpace E.variety E.origin) (f : Γ(E.variety.left, C.U)) :
    (cubicDualRestriction E C v f).fst = chartEvaluation C E.origin C.he f :=
  germ_augmentation_section C.U C.he f

theorem cubicSectionLift (hU : IsAffineOpen C.U)
    (φ : Γ(E.variety.left, C.U) →ₐ[ℚ] DualNumber ℚ)
    (hf : ∀ f, (φ f).fst = chartEvaluation C E.origin C.he f) :
    ∃ v : lieSpace E.variety E.origin, ∀ f : Γ(E.variety.left, C.U),
      Lie.eval E.variety E.origin v (CGerm f) = (φ f).snd := by
  let D : Γ(E.variety.left, C.U) →+ ℚ :=
    { toFun := fun f => (φ f).snd
      map_zero' := by rw [map_zero] ; rfl
      map_add' := fun f g => by rw [map_add] ; rfl }
  refine sectionTangent C hU D ?_ ?_
  · intro a
    change (φ (algebraMap ℚ Γ(E.variety.left, C.U) a)).snd = 0
    rw [φ.commutes] ; rfl
  · intro f g
    change (φ (f*g)).snd = chartEvaluation C E.origin C.he f * (φ g).snd +
      (φ f).snd * chartEvaluation C E.origin C.he g
    rw [map_mul, TrivSqZeroExt.snd_mul, hf, hf] ; rfl

theorem cubicSectionFaithful (hU : IsAffineOpen C.U) :
    Function.Injective (cubicDualRestriction E C) := by
  intro v w h
  let x : C.U := ⟨pointSupport E.variety E.origin, C.he⟩
  letI : Algebra Γ(E.variety.left, C.U) (Lie.localRing E.variety E.origin) :=
    TopCat.Presheaf.algebra_section_stalk E.variety.left.presheaf x
  let M := (hU.primeIdealOf x).asIdeal.primeCompl
  letI : IsLocalization M (Lie.localRing E.variety E.origin) := hU.isLocalization_stalk x
  have he : lieDualPoint v = lieDualPoint w := by
    apply IsLocalization.ringHom_ext M
    exact congrArg AlgHom.toRingHom h
  apply Derivation.ext
  intro a
  exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun he a)
#print axioms cubicSectionFaithful
end
end Q484.TenBridge


