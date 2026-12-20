import Q484.HeightFull.ActionMilneTransition
namespace Q484.HeightFull

theorem actionMilneUnitSpan {G E Z : Type*} [AddGroup G] [AddGroup E]
    (M : E → Type*) [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (raw : ∀ a, M a → Z)
    (inj : Function.Injective (fun x : Sigma M => raw x.1 x.2))
    (incl : G → Z)
    (f : ∀ a, M a ≃ₗ[ℂ] ℂ)
    (rep : ∀ a, ∃ (v : M a) (y : G), v ≠ 0 ∧ incl y = raw a v)
    (one : M 0) (identity : incl 0 = raw 0 one)
    (mul : ∀ a, M a →ₗ[ℂ] M 0 →ₗ[ℂ] M a)
    (prod : ∀ y z a (v : M a) (w : M 0), incl y = raw a v → incl z = raw 0 w →
      incl (y + z) = raw a (mul a v w)) :
    ∀ a (v : M a), mul a v one = v := by

  intro a x
  obtain ⟨v,y,hv,hy⟩ := rep a
  have h := prod y 0 a v one hy identity
  rw [add_zero,hy] at h
  have eq : (⟨a,mul a v one⟩ : Sigma M) = ⟨a,v⟩ := inj h.symm
  have hm : mul a v one = v := eq_of_heq (Sigma.mk.inj eq).2
  have hn := (map_ne_zero_iff (f a) (f a).injective).mpr hv
  have hx : (f a x / f a v) • v = x := by
    apply (f a).injective
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn]
  conv_lhs => rw [← hx]
  rw [map_smul,LinearMap.smul_apply,hm,hx]
#print axioms actionMilneUnitSpan
end Q484.HeightFull
