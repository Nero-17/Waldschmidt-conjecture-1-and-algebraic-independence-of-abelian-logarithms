import Q484.Crystal.LocalReference23

open CategoryTheory
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
universe u v u' v'
variable {C : Type u} [Category.{v} C] {M : Type u'} [Category.{v'} M]
    {K H R : Type} [Field K] [AddCommGroup H] [Module K H] [AddCommGroup R] [Module K R]
    (red : M ⥤ C) (crys : Cᵒᵖ ⥤ ModuleCat.{0} K) (dR : Mᵒᵖ ⥤ ModuleCat.{0} K)
    (compare : red.op ⋙ crys ≅ dR)
    {S₀ : M} {Y₀ Y : C} (m₀ : red.obj S₀ ≅ Y₀)
    (yc : crys.obj (Opposite.op Y₀) ≃ₗ[K] H)
    (a₀ : dR.obj (Opposite.op S₀) ≃ₗ[K] R)

def refModel00TargetYC (e : Y₀ ≅ Y) : crys.obj (Opposite.op Y) ≃ₗ[K] H :=
  (ModuleCat.isoToLinearEquiv (crys.mapIso e.op)).trans yc

theorem refModel00Target (e : Y₀ ≅ Y) :
    localReference23 red crys dR compare (m₀ ≪≫ e) (refModel00TargetYC crys yc e) a₀ =
      localReference23 red crys dR compare m₀ yc a₀ := by
  apply LinearEquiv.ext
  intro h
  obtain ⟨x, rfl⟩ := (refModel00TargetYC crys yc e).surjective h
  unfold localReference23
  rw [specialN7ComparisonApply]
  change _ = specialN7Comparison red crys dR compare m₀ yc a₀
    (yc ((crys.map e.hom.op).hom x))
  rw [specialN7ComparisonApply]
  simp only [Iso.trans_hom, op_comp, Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply]

#print axioms refModel00Target
end
end Q484.Crystal.NeroFirstCopy
