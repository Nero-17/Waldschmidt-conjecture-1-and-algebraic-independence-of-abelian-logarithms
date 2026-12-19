import Q484.Crystal.ExceptionNeroSpecialN7Functor
open CategoryTheory
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
universe u v u' v'
variable {C : Type u} [Category.{v} C] {M : Type u'} [Category.{v'} M]
    {K H R : Type} [Field K] [AddCommGroup H] [Module K H] [AddCommGroup R] [Module K R]
    (red : M ⥤ C) (crys : Cᵒᵖ ⥤ ModuleCat.{0} K) (dR : Mᵒᵖ ⥤ ModuleCat.{0} K)
    (compare : red.op ⋙ crys ≅ dR)
    {S : M} {Y : C} (m : red.obj S ≅ Y)
    (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H)
    (a : dR.obj (Opposite.op S) ≃ₗ[K] R)

def specialN7Comparison : H ≃ₗ[K] R :=
  specialN7Red crys ((compare.app (Opposite.op S)).toLinearEquiv.trans a) yc m

theorem specialN7ComparisonApply (w : crys.obj (Opposite.op Y)) :
    specialN7Comparison red crys dR compare m yc a (yc w) =
      a ((compare.hom.app (Opposite.op S)).hom ((crys.map m.hom.op).hom w)) := by
  rw [specialN7Comparison, specialN7RedApply]
  simp only [specialN7Read, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply]
  rfl

theorem specialN7ComparisonRead (x : H ≃ₗ[K] R) :
    x = specialN7Comparison red crys dR compare m yc a ↔
    ∀ w, x (yc w) = a ((compare.hom.app (Opposite.op S)).hom
      ((crys.map m.hom.op).hom w)) := by
  constructor
  · rintro rfl
    exact specialN7ComparisonApply red crys dR compare m yc a
  · intro h
    apply LinearEquiv.ext
    intro z
    obtain ⟨w,rfl⟩ := yc.surjective z
    exact (h w).trans (specialN7ComparisonApply red crys dR compare m yc a w).symm
#print axioms specialN7ComparisonRead
end
end Q484.Crystal.NeroFirstCopy
