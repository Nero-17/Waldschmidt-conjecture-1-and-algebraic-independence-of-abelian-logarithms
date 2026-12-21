import Q484.Crystal.ExceptionNeroSpecialN7Comparison
open CategoryTheory
namespace Q484.Crystal.NeroFirstCopy
universe u v u' v'

theorem localCommon23 {C : Type u} [Category.{v} C] {M : Type u'} [Category.{v'} M]
    {K H R T : Type} [Field K] [AddCommGroup H] [Module K H]
    [AddCommGroup R] [Module K R] [AddCommGroup T] [Module K T]
    (red : M ⥤ C) (crys : Cᵒᵖ ⥤ ModuleCat.{0} K) (dR : Mᵒᵖ ⥤ ModuleCat.{0} K)
    (compare : red.op ⋙ crys ≅ dR)
    {S D : M} {Y : C} (m : red.obj S ≅ Y) (n : red.obj D ≅ Y)
    (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H)
    (a : dR.obj (Opposite.op S) ≃ₗ[K] R)
    (b : dR.obj (Opposite.op D) ≃ₗ[K] T)
    (cm : H ≃ₗ[K] R) (y : H ≃ₗ[K] T)
    (hc : cm = specialN7Comparison red crys dR compare m yc a)
    (hy : y = specialN7Comparison red crys dR compare n yc b)
    (w : crys.obj (Opposite.op Y)) :
    y (cm.symm (a ((compare.hom.app (Opposite.op S)).hom ((crys.map m.hom.op).hom w)))) =
      b ((compare.hom.app (Opposite.op D)).hom ((crys.map n.hom.op).hom w)) := by
  rw [hc, hy, ← specialN7ComparisonApply red crys dR compare m yc a w,
    LinearEquiv.symm_apply_apply, specialN7ComparisonApply]

#print axioms localCommon23
end Q484.Crystal.NeroFirstCopy
