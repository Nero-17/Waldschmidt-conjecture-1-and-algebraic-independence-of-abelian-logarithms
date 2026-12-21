import Q484.Crystal.LocalReferenceDest23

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

theorem refModel00Dest (f : S₀ ⟶ S) (hf : red.map f ≫ m.hom = m₀.hom)
    (y : H ≃ₗ[K] T) (dest : y = specialN7Comparison red crys dR compare m yc a)
    (z : R) :
    a₀ ((dR.map f.op).hom (a.symm (y ((localReference23 red crys dR compare m₀ yc a₀).symm z)))) = z := by
  obtain ⟨x, hx⟩ := yc.surjective ((localReference23 red crys dR compare m₀ yc a₀).symm z)
  have hz := congrArg (localReference23 red crys dR compare m₀ yc a₀) hx
  rw [LinearEquiv.apply_symm_apply] at hz
  unfold localReference23 at hz
  rw [specialN7ComparisonApply] at hz
  have h : crys.map m.hom.op ≫ compare.hom.app (Opposite.op S) ≫ dR.map f.op =
      crys.map m₀.hom.op ≫ compare.hom.app (Opposite.op S₀) := by
    rw [← compare.hom.naturality f.op, ← Category.assoc]
    change (crys.map m.hom.op ≫ crys.map (red.map f).op) ≫ _ = _
    rw [← crys.map_comp, ← hf, op_comp]
  rw [← hx, dest, specialN7ComparisonApply, LinearEquiv.symm_apply_apply]
  have he := congrArg (fun g => ModuleCat.Hom.hom g x) h
  exact (congrArg a₀ he).trans hz

#print axioms refModel00Dest
end
end Q484.Crystal.NeroFirstCopy