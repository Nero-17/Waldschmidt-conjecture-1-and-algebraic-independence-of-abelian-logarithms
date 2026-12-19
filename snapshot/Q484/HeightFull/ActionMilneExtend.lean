import Mathlib

namespace Q484.HeightFull

theorem actionMilneExtend {E Z : Type*}
    (M : E → Type*) [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (raw : ∀ a, M a → Z)
    (inj : Function.Injective (fun p : Σ a, M a => raw p.1 p.2))
    (f : ∀ a, M a ≃ₗ[ℂ] ℂ) :
    ∃ coord : Z → ℂ, ∀ a v, coord (raw a v) = f a v := by
  let eval := fun p : Σ a, M a => f p.1 p.2
  refine ⟨Function.extend (fun p : Σ a, M a => raw p.1 p.2) eval (fun _ => 0), ?_⟩
  intro a v
  exact inj.extend_apply eval (fun _ => 0) ⟨a,v⟩

#print axioms actionMilneExtend
end Q484.HeightFull
