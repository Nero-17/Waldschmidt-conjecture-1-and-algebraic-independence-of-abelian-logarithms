import Q484.HeightComplex.MarkedSelfEquiv
import Q484.Geometry.FieldTopology
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {K : Type} [Field K] (B : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B]
  {A : Type} [AddCommGroup A]
  (φK : schemePoints B (Over.mk (𝟙 (Spec (.of K)))) →+ A)

def markedSelfBase : schemePoints B (Over.mk (fieldSpecMap K K)) →+ A :=
  φK.comp (markedSelfEquiv B).symm.toAddMonoidHom

variable [Algebra K ℂ] (baseMap : A →+ schemePoints B (Over.mk (fieldSpecMap K ℂ)))
  (h : ∀ a, baseMap (φK a) = restrictPoints B (fieldPointArrow K ℂ) a)
include h

theorem markedSelfBase_comm (a : schemePoints B (Over.mk (fieldSpecMap K K))) :
    baseMap (markedSelfBase B φK a) = restrictPoints B (fieldTowerArrow K K ℂ) a := by
  refine (h ((markedSelfEquiv B).symm a)).trans ?_
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact congrArg (fun f : Spec (.of K) ⟶ B.left => fieldSpecMap K ℂ ≫ f)
    (Category.id_comp a.toMul.left)

theorem markedSelfBase_injective : Function.Injective (markedSelfBase B φK) := by
  intro x y e
  apply (markedSelfEquiv B).symm.injective
  apply fieldPoints_injective K ℂ B
  rw [← h, ← h]
  exact congrArg baseMap e

#print axioms markedSelfBase_comm
#print axioms markedSelfBase_injective
end
end Q484.Height

