import Q484.Crystal.ExceptionNeroSpecialN7LiftRead23

open CategoryTheory
namespace Q484.Crystal.NeroFirstCopy
universe u v

theorem specialN7TwoCycles23
    {M : Type u} [Category.{v} M] {k : Type} [Field k]
    (dr : Mᵒᵖ ⥤ ModuleCat.{0} k) {X Y : M} (arrow : X ⟶ Y)
    {E T : Type} [AddCommGroup E] [Module k E] [AddCommGroup T] [Module k T]
    (sa : dr.obj (Opposite.op X) ≃ₗ[k] E) (ta : dr.obj (Opposite.op Y) ≃ₗ[k] T)
    (f : Module.Basis (Fin 2) k T)
    {K : Type*} [Field K] [Algebra k K] (cl : K →ₗ[k] E) (a target : K)
    {ZS ZT C : Type*} [AddCommGroup ZS] [Module k ZS]
    [AddCommGroup ZT] [Module k ZT] [AddCommGroup C] [Module k C]
    (qs : ZS →ₗ[k] dr.obj (Opposite.op X)) (qt : ZT →ₗ[k] dr.obj (Opposite.op Y))
    (chain : ZT →ₗ[k] ZS) (boundary : C →ₗ[k] ZS)
    (kill : ∀ c, qs (boundary c) = 0)
    (induced : ∀ z, (dr.map arrow.op).hom (qt z) = qs (chain z))
    (rep₀ : ∃ t : ZT, ∃ s : ZS, ∃ c : C,
      ta (qt t) = f 0 ∧ sa (qs s) = cl a ∧ chain t = s + boundary c)
    (rep₁ : ∃ t : ZT, ∃ s : ZS, ∃ c : C,
      ta (qt t) = f 1 ∧ sa (qs s) = cl (-target * a) ∧ chain t = s + boundary c) :
    let g := sa.toLinearMap.comp ((dr.map arrow.op).hom.comp ta.symm.toLinearMap)
    g (f 0) = cl a ∧ g (f 1) = cl (-target * a) := by
  change sa ((dr.map arrow.op).hom (ta.symm (f 0))) = cl a ∧
    sa ((dr.map arrow.op).hom (ta.symm (f 1))) = cl (-target * a)
  constructor
  · obtain ⟨t, s, c, ht, hs, hc⟩ := rep₀
    rw [← ht, ta.symm_apply_apply, induced, hc, map_add, kill, add_zero, hs]
  · obtain ⟨t, s, c, ht, hs, hc⟩ := rep₁
    rw [← ht, ta.symm_apply_apply, induced, hc, map_add, kill, add_zero, hs]

#print axioms specialN7TwoCycles23
end Q484.Crystal.NeroFirstCopy
