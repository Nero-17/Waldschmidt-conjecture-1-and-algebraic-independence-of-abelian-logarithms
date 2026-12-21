import Q484.Crystal.ExceptionNeroSpecialN7PullNatural23

open CategoryTheory
namespace Q484.Crystal.NeroFirstCopy
universe u v

theorem specialN7GoodClass23
    {M : Type u} [Category.{v} M] {k : Type} [Field k]
    (d : Mᵒᵖ ⥤ ModuleCat.{0} k) {S T : M} (f : S ⟶ T)
    {V E : Type} [AddCommGroup V] [Module k V] [AddCommGroup E] [Module k E]
    (a : d.obj (Opposite.op S) ≃ₗ[k] V) (b : d.obj (Opposite.op T) ≃ₗ[k] E)
    {F F' : Type*} [Field F] [Field F'] [Algebra k F] [Algebra k F']
    (cl : F →ₗ[k] V) (scale : F) (pull : F' →ₐ[k] F)
    (good : Submodule k F') (clT : good →ₗ[k] E)
    {ZS ZT C : Type*} [AddCommGroup ZS] [Module k ZS]
    [AddCommGroup ZT] [Module k ZT] [AddCommGroup C] [Module k C]
    (qs : ZS →ₗ[k] d.obj (Opposite.op S)) (qt : ZT →ₗ[k] d.obj (Opposite.op T))
    (chain : ZT →ₗ[k] ZS) (boundary : C →ₗ[k] ZS)
    (kill : ∀ c, qs (boundary c) = 0)
    (induced : ∀ z, (d.map f.op).hom (qt z) = qs (chain z))
    (reps : ∀ g : good, ∃ t : ZT, ∃ s : ZS, ∃ c : C,
      b (qt t) = clT g ∧ a (qs s) = cl (pull g.val * scale) ∧
        chain t = s + boundary c) :
    ∀ g : good, a ((d.map f.op).hom (b.symm (clT g))) = cl (pull g.val * scale) := by
  intro g
  obtain ⟨t, s, c, ht, hs, hc⟩ := reps g
  rw [← ht, b.symm_apply_apply, induced, hc, map_add, kill, add_zero, hs]

#print axioms specialN7GoodClass23
end Q484.Crystal.NeroFirstCopy
