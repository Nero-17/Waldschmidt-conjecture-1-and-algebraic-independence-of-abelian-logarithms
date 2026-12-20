import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Subfield.Basic

namespace Q484.Crystal.NeroFirstCopy

theorem localAction23 {K H W : Type*} [Field K]
    [AddCommGroup H] [Module K H] [AddCommGroup W] [Module K W]
    (S : Subfield K) (b : Module.Basis (Fin 2) K H)
    (P : Module.End K H) (x : H ≃ₗ[K] W) (c : Module.Basis (Fin 2) K W)
    (hP : ∀ i j, b.repr (P (b i)) j ∈ S)
    (hx : ∀ i j, c.repr (x (b i)) j ∈ S) :
    ∀ i j, c.repr (x (P (b i))) j ∈ S := by
  intro i j
  have h := b.sum_repr (P (b i))
  rw [Fin.sum_univ_two] at h
  rw [← h]
  simp only [map_add, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  exact S.add_mem (S.mul_mem (hP i 0) (hx 0 j)) (S.mul_mem (hP i 1) (hx 1 j))

#print axioms localAction23
end Q484.Crystal.NeroFirstCopy

