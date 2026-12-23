import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Field.Subfield.Basic

namespace Q484.Height

/-- André's input is stability of a single algebraic Betti form.
The columns in every action matrix therefore lie over the same field.
The left factor converts Betti coordinates to de Rham coordinates. -/
theorem n30Betti {K V A : Type*} [Field K] [AddCommGroup V] [Module K V]
    (k : Subfield K) (B D : Module.Basis (Fin 2) K V) (act : A → V →ₗ[K] V)
    (stable : ∀ a j, ∃ c : Fin 2 → k, act a (B j) = ∑ i, (c i : K) • B i) :
    (∀ a i j, LinearMap.toMatrix B B (act a) i j ∈ k) ∧
    (∀ a, LinearMap.toMatrix D D (act a) =
      LinearMap.toMatrix B D LinearMap.id * LinearMap.toMatrix B B (act a) *
      LinearMap.toMatrix D B LinearMap.id) := by
  constructor
  · intro a i j
    obtain ⟨c, hc⟩ := stable a j
    rw [LinearMap.toMatrix_apply, hc]
    have h := congrFun (B.repr_sum_self (fun t => (c t : K))) i
    exact h.symm ▸ (c i).property
  · intro a
    rw [← LinearMap.toMatrix_comp B B D, ← LinearMap.toMatrix_comp D B D]
    rfl

end Q484.Height
