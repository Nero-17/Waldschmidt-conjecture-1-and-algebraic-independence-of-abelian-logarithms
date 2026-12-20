import Mathlib

namespace Q484.Crystal

open Module TensorProduct

variable {K k α C R : Type} [Field K] [Field k] [Algebra k K]
  [AddCommGroup C] [Module K C] [AddCommGroup R] [Module K R]

/-- Both comparisons use the same top-degree trace multiplier.
The reference cup normalization therefore transfers to every moving fibre. -/
theorem exceptionCupScale
    (rB : Basis (Fin 2) K R) (ref : C ≃ₗ[K] R)
    (Q : α → Type) [∀ x, AddCommGroup (Q x)] [∀ x, Module k (Q x)]
    (moving : ∀ x, C ≃ₗ[K] (K ⊗[k] Q x))
    (cup : ∀ x, (K ⊗[k] Q x) →ₗ[K] (K ⊗[k] Q x) →ₗ[K] K)
    (crysCup : C →ₗ[K] C →ₗ[K] K) (refCup : R →ₗ[K] R →ₗ[K] K)
    (common : ∃ μ : K, μ ≠ 0 ∧
      (∀ z w, refCup (ref z) (ref w) = μ * crysCup z w) ∧
      (∀ x z w, cup x (moving x z) (moving x w) = μ * crysCup z w))
    (normalized : refCup (rB 0) (rB 1) = 1) :
    ∀ x, cup x (moving x (ref.symm (rB 0))) (moving x (ref.symm (rB 1))) = 1 := by
  obtain ⟨μ, _, href, hmov⟩ := common
  intro x
  rw [hmov, ← href, ref.apply_symm_apply, ref.apply_symm_apply, normalized]

#print axioms exceptionCupScale

end Q484.Crystal
