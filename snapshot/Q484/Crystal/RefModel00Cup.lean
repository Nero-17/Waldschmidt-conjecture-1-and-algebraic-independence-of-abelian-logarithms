import Q484.Crystal.RefModel00Dest

open CategoryTheory
namespace Q484.Crystal.NeroFirstCopy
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

theorem refModel00Cup (f : S₀ ⟶ S) (hf : red.map f ≫ m.hom = m₀.hom)
    (y : H ≃ₗ[K] T) (dest : y = specialN7Comparison red crys dR compare m yc a)
    (cup₀ : dR.obj (Opposite.op S₀) →ₗ[K] dR.obj (Opposite.op S₀) →ₗ[K] K)
    (cup : dR.obj (Opposite.op S) →ₗ[K] dR.obj (Opposite.op S) →ₗ[K] K)
    (pull : ∀ x w, cup x w = cup₀ ((dR.map f.op).hom x) ((dR.map f.op).hom w))
    (b : (K × K) ≃ₗ[K] R) :
    let g := b.trans (localReference23 red crys dR compare m₀ yc a₀).symm
    cup (a.symm (y (g (1, 0)))) (a.symm (y (g (0, 1)))) =
      cup₀ (a₀.symm (b (1, 0))) (a₀.symm (b (0, 1))) := by
  have back (z : R) :
      (dR.map f.op).hom (a.symm (y ((localReference23 red crys dR compare m₀ yc a₀).symm z))) =
        a₀.symm z := by
    apply a₀.injective
    rw [LinearEquiv.apply_symm_apply]
    exact refModel00Dest red crys dR compare m₀ m yc a₀ a f hf y dest z
  dsimp only [LinearEquiv.trans_apply]
  rw [pull, back, back]

#print axioms refModel00Cup
end Q484.Crystal.NeroFirstCopy
