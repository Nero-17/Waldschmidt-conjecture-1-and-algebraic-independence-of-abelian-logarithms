import Q484.Crystal.ExceptionFourWitness

namespace Q484.Crystal
open scoped Matrix

theorem exceptionNeroMulti {I K : Type} [Fintype I] [DecidableEq I] [Field K]
    (M : I → Matrix (Fin 5) (Fin 5) K) (hd : ∀ i, (M i).det ≠ 0)
    (y : (I → Fin 5) → K) :
    ∃ x : (I → Fin 5) → K, ∀ a : I → Fin 5,
      ∑ b : I → Fin 5, (∏ i, M i (a i) (b i)) * x b = y a := by
  classical
  refine ⟨fun b => ∑ c : I → Fin 5, (∏ i, (M i)⁻¹ (b i) (c i)) * y c, ?_⟩
  intro a
  have h (i : I) : M i * (M i)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hd i))
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have step (c : I → Fin 5) :
      (∑ b : I → Fin 5, (∏ i, M i (a i) (b i)) * (∏ i, (M i)⁻¹ (b i) (c i))) =
      ∏ i, (1 : Matrix (Fin 5) (Fin 5) K) (a i) (c i) := by
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : I => Fin 5)
      (fun i j => M i (a i) j * (M i)⁻¹ j (c i))]
    simp only [← Matrix.mul_apply, h]
  simp only [← Finset.sum_mul, step]
  rw [Finset.sum_eq_single a]
  · simp
  · intro c _ hca
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hca)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.one_apply, hi]), zero_mul]
  · simp

#print axioms exceptionNeroMulti
end Q484.Crystal
