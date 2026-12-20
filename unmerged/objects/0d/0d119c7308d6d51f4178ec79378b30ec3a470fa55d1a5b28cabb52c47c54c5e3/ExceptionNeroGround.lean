import Mathlib

namespace Q484.Crystal

variable {L E V U J A : Type} [Field L] [Field E] [Algebra L E]
    [AddCommGroup V] [Module L V] [AddCommGroup U] [Module E U]
    [Module L U] [Fintype J]

theorem exceptionNeroGround (ι : V →ₗ[L] U) (W : Submodule E U)
    (ρ : A → U →ₗ[E] E) (r : A → V →ₗ[L] L)
    (rows : ∀ u, u ∈ W ↔ ∀ a, ρ a u = 0)
    (compat : ∀ a v, ρ a (ι v) = algebraMap L E (r a v))
    (β : J → E) (ind : LinearIndependent L β) (F : J → V) :
    (∑ j, β j • ι (F j)) ∈ W ↔ ∀ j, ι (F j) ∈ W := by
  constructor
  · intro h j
    apply (rows _).mpr
    intro a
    have hz := (rows _).mp h a
    simp only [map_sum, map_smul, compat, smul_eq_mul] at hz
    have he : ∑ k, r a (F k) • β k = 0 := by
      simp only [Algebra.smul_def]
      exact (Finset.sum_congr rfl fun k _ => mul_comm _ _).trans hz
    rw [compat, Fintype.linearIndependent_iff.mp ind (fun k => r a (F k)) he j, map_zero]
  · intro h
    exact W.sum_mem fun j _ => W.smul_mem _ (h j)

theorem exceptionNeroGroundActions {G : Type} (ι : V →ₗ[L] U) (W : Submodule E U)
    (ρ : A → U →ₗ[E] E) (r : A → V →ₗ[L] L)
    (rows : ∀ u, u ∈ W ↔ ∀ a, ρ a u = 0)
    (compat : ∀ a v, ρ a (ι v) = algebraMap L E (r a v))
    (β : J → E) (ind : LinearIndependent L β) (F : J → V)
    (T : G → U →ₗ[E] U) (t : G → V →ₗ[L] V)
    (ht : ∀ g v, T g (ι v) = ι (t g v)) :
    (∀ g, T g (∑ j, β j • ι (F j)) ∈ W) ↔ ∀ g j, T g (ι (F j)) ∈ W := by
  apply forall_congr'
  intro g
  simp only [map_sum, map_smul, ht]
  exact exceptionNeroGround ι W ρ r rows compat β ind (fun j => t g (F j))

#print axioms exceptionNeroGround
#print axioms exceptionNeroGroundActions
end Q484.Crystal
