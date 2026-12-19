import Q484.Crystal.ExceptionNeroSpecialN7Comparison

open CategoryTheory
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
universe u v u' v'
variable {C : Type u} [Category.{v} C] {M : Type u'} [Category.{v'} M]
    {K H R : Type} [Field K] [AddCommGroup H] [Module K H] [AddCommGroup R] [Module K R]
    (red : M ⥤ C) (crys : Cᵒᵖ ⥤ ModuleCat.{0} K) (dR : Mᵒᵖ ⥤ ModuleCat.{0} K)
    (compare : red.op ⋙ crys ≅ dR)
    {S₀ : M} {Y : C} (m₀ : red.obj S₀ ≅ Y)
    (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H)
    (a₀ : dR.obj (Opposite.op S₀) ≃ₗ[K] R)

def localReference23 : H ≃ₗ[K] R :=
  specialN7Comparison red crys dR compare m₀ yc a₀

def localReferenceWC23 : R ≃ₗ[K] crys.obj (Opposite.op Y) :=
  (specialN7Comparison red crys dR compare m₀ (LinearEquiv.refl K _) a₀).symm

theorem localReference23_symm (z : R) :
    (localReference23 red crys dR compare m₀ yc a₀).symm z =
      yc (localReferenceWC23 red crys dR compare m₀ a₀ z) := by
  unfold localReference23 localReferenceWC23
  apply (specialN7Comparison red crys dR compare m₀ yc a₀).injective
  rw [LinearEquiv.apply_symm_apply, specialN7ComparisonApply]
  rw [← specialN7ComparisonApply red crys dR compare m₀ (LinearEquiv.refl K _) a₀]
  simp only [LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply]

#print axioms localReference23_symm
end
end Q484.Crystal.NeroFirstCopy
