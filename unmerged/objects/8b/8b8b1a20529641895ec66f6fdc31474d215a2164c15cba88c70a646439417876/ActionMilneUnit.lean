import Q484.HeightFull.ActionMilneTransition
namespace Q484.HeightFull

theorem actionMilneUnit {G E Z : Type*} [AddGroup G] [AddGroup E]
    (M : E → Type*) [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (raw : ∀ a, M a → Z)
    (inj : Function.Injective (fun x : Sigma M => raw x.1 x.2))
    (incl : G → Z)
    (rep : ∀ a (v : M a), v ≠ 0 → ∃ y, incl y = raw a v)
    (one : M 0) (identity : incl 0 = raw 0 one)
    (mul : ∀ a, M a →ₗ[ℂ] M 0 →ₗ[ℂ] M a)
    (prod : ∀ y z a (v : M a) (w : M 0), incl y = raw a v → incl z = raw 0 w →
      incl (y + z) = raw a (mul a v w)) :
    ∀ a (v : M a), mul a v one = v := by
  intro a v
  by_cases hv : v = 0
  · rw [hv, map_zero]
    rfl
  obtain ⟨y, hy⟩ := rep a v hv
  have h := prod y 0 a v one hy identity
  rw [add_zero, hy] at h
  have eq : (⟨a, mul a v one⟩ : Sigma M) = ⟨a, v⟩ := inj h.symm
  exact eq_of_heq (Sigma.mk.inj eq).2

#print axioms actionMilneUnit
end Q484.HeightFull
