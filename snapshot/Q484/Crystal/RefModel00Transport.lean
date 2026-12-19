import Q484.Crystal.LocalReference23

open CategoryTheory
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
universe u v u' v'
variable {C : Type u} [Category.{v} C] {M : Type u'} [Category.{v'} M]
    {K H R : Type} [Field K] [AddCommGroup H] [Module K H] [AddCommGroup R] [Module K R]
    (red : M ⥤ C) (crys : Cᵒᵖ ⥤ ModuleCat.{0} K) (dR : Mᵒᵖ ⥤ ModuleCat.{0} K)
    (compare : red.op ⋙ crys ≅ dR)
    {S₀ S₁ : M} {Y : C} (m₀ : red.obj S₀ ≅ Y)
    (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H)
    (a₀ : dR.obj (Opposite.op S₀) ≃ₗ[K] R)

theorem refModel00Transport (e : S₀ ≅ S₁) :
    localReference23 red crys dR compare ((red.mapIso e).symm ≪≫ m₀) yc
      ((dR.mapIso e.op).toLinearEquiv.trans a₀) =
    localReference23 red crys dR compare m₀ yc a₀ := by
  have hn : crys.map (red.map e.hom).op ≫ compare.hom.app (Opposite.op S₀) =
      compare.hom.app (Opposite.op S₁) ≫ dR.map e.hom.op :=
    compare.hom.naturality e.hom.op
  have ht : crys.map (red.map e.inv ≫ m₀.hom).op ≫
      compare.hom.app (Opposite.op S₁) ≫ dR.map e.hom.op =
      crys.map m₀.hom.op ≫ compare.hom.app (Opposite.op S₀) := by
    rw [← hn, ← Category.assoc, ← crys.map_comp, ← op_comp,
      ← Category.assoc, ← red.map_comp, e.hom_inv_id, red.map_id, Category.id_comp]
  unfold localReference23
  apply (specialN7ComparisonRead red crys dR compare m₀ yc a₀ _).mpr
  intro w
  rw [specialN7ComparisonApply]
  exact congrArg (fun f => a₀ (ModuleCat.Hom.hom f w)) ht

#print axioms refModel00Transport
end
end Q484.Crystal.NeroFirstCopy
