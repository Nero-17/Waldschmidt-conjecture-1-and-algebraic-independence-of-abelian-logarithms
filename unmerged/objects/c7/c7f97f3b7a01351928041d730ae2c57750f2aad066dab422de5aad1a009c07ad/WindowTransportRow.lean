import Mathlib
namespace Q484.JointCrystal
open Module
variable {M K N : Type} [Field M] [Field K] [Algebra M K]
  [AddCommGroup N] [Module K N]
noncomputable def windowTransportEnd (s : Basis (Fin 2) K N)
    (A : Matrix (Fin 2) (Fin 2) K) : N →ₗ[K] N :=
  (LinearMap.toMatrix s s).symm A

theorem windowTransportRow (s : Basis (Fin 2) K N)
    (P₀ : Matrix (Fin 2) (Fin 2) M) (C A : Matrix (Fin 2) (Fin 2) K)
    (a : ℤ) (p : ℕ)
    (read : C.det = 1 ∧ P₀.map (algebraMap M K) * C = C * A)
    (ht : A.transpose.trace = (a : K)) (hd : A.transpose.det = (p : K)) :
    C.det = 1 ∧
    P₀.map (algebraMap M K) * C = C * LinearMap.toMatrix s s (windowTransportEnd s A) ∧
    P₀.trace = (a : M) ∧ P₀.det = (p : M) := by
  rw [Matrix.trace_transpose] at ht
  rw [Matrix.det_transpose] at hd
  refine ⟨read.1, by simpa [windowTransportEnd] using read.2, ?_, ?_⟩
  · have hu : IsUnit C.det := read.1.symm ▸ isUnit_one
    have he : P₀.map (algebraMap M K) = C * A * C⁻¹ := by
      rw [← read.2, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    have ht' : (P₀.map (algebraMap M K)).trace = (a : K) := by
      rw [he, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
        Matrix.one_mul, ht]
    apply (algebraMap M K).injective
    simp only [Matrix.trace_fin_two, Matrix.map_apply] at ht'
    simpa only [Matrix.trace_fin_two, map_add, map_intCast] using ht'
  · have he := congrArg Matrix.det read.2
    rw [Matrix.det_mul, Matrix.det_mul, read.1, mul_one, one_mul, hd] at he
    apply (algebraMap M K).injective
    simp only [Matrix.det_fin_two, Matrix.map_apply] at he
    simpa only [Matrix.det_fin_two, map_sub, map_mul, map_natCast] using he

#print axioms windowTransportRow
end Q484.JointCrystal

