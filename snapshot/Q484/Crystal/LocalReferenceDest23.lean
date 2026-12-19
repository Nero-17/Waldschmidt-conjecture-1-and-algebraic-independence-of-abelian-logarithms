import Q484.Crystal.LocalReference23

open CategoryTheory
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
universe u v u' v'
variable {C : Type u} [Category.{v} C] {M : Type u'} [Category.{v'} M]
    {K H R T : Type} [Field K] [AddCommGroup H] [Module K H]
    [AddCommGroup R] [Module K R] [AddCommGroup T] [Module K T]
    (red : M ⥤ C) (crys : Cᵒᵖ ⥤ ModuleCat.{0} K) (dR : Mᵒᵖ ⥤ ModuleCat.{0} K)
    (compare : red.op ⋙ crys ≅ dR)
    {S₀ S : M} {Y : C} (m₀ : red.obj S₀ ≅ Y) (m : red.obj S ≅ Y)
    (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H)
    (a₀ : dR.obj (Opposite.op S₀) ≃ₗ[K] R)
    (a : dR.obj (Opposite.op S) ≃ₗ[K] T)

theorem localReferenceDest23 (y : H ≃ₗ[K] T)
    (dest : y = specialN7Comparison red crys dR compare m yc a) (z : R) :
    y ((localReference23 red crys dR compare m₀ yc a₀).symm z) =
      a ((compare.hom.app (Opposite.op S)).hom
        ((crys.map m.hom.op).hom (localReferenceWC23 red crys dR compare m₀ a₀ z))) := by
  rw [localReference23_symm, dest]
  exact specialN7ComparisonApply red crys dR compare m yc a _

#print axioms localReferenceDest23
end
end Q484.Crystal.NeroFirstCopy
