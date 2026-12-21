import Q484.Crystal.ExceptionNeroSpecialN7Functor
open CategoryTheory
open scoped TensorProduct
namespace Q484.Crystal.NeroFirstCopy
universe u v u' v'
variable {C : Type u} [Category.{v} C] {M : Type u'} [Category.{v'} M]
    {k K : Type} [Field k] [Field K] [Algebra k K]
    {E V H : Type} [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]
    [AddCommGroup H] [Module K H]

theorem specialN7MarkedPull
    (red : M ⥤ C) (crys : Cᵒᵖ ⥤ ModuleCat.{0} K) (dR : Mᵒᵖ ⥤ ModuleCat.{0} K)
    (compare : red.op ⋙ crys ≅ dR)
    {S T : M} (f : S ⟶ T) {Y : C} (m : red.obj S ≅ Y) (n : red.obj T ≅ Y)
    (c : Y ⟶ Y) (square : m.hom ≫ c = red.map f ≫ n.hom)
    (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H)
    (a : dR.obj (Opposite.op S) ≃ₗ[K] (K ⊗[k] V))
    (b : dR.obj (Opposite.op T) ≃ₗ[K] (K ⊗[k] E))
    (x : H ≃ₗ[K] (K ⊗[k] V)) (y : H ≃ₗ[K] (K ⊗[k] E))
    (q : E →ₗ[k] V)
    (source : ∀ w, x (yc w) = a ((compare.hom.app (Opposite.op S)).hom
      ((crys.map m.hom.op).hom w)))
    (target : ∀ w, y (yc w) = b ((compare.hom.app (Opposite.op T)).hom
      ((crys.map n.hom.op).hom w)))
    (generic : ∀ v, q.baseChange K (b v) = a ((dR.map f.op).hom v))
    (z : H) : q.baseChange K (y z) = x (specialN7Read crys yc yc c z) := by
  obtain ⟨w,rfl⟩ := yc.surjective z
  have h := congrArg (fun g => (ModuleCat.Hom.hom g) ((crys.map n.hom.op).hom w))
    (compare.hom.naturality f.op)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply] at h
  have h' : (crys.map m.hom.op).hom ((crys.map c.op).hom w) =
      (crys.map (red.map f).op).hom ((crys.map n.hom.op).hom w) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, ← op_comp,
      square, op_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  simp only [specialN7Read, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, source, target, generic, h']
  exact congrArg a h.symm

#print axioms specialN7MarkedPull
end Q484.Crystal.NeroFirstCopy
