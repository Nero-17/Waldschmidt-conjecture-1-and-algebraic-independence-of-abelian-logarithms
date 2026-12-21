import U19Actual

namespace Q484.U19Actual

theorem rational_coefficients_conjugates {K I J : Type*} [Field K] [CharZero K]
    [Fintype I] [Fintype J] (c : I → ℚ) (b : J → K) (hb : LinearIndependent ℚ b)
    (M : J → I → ℚ) :
    (∀ σ : K ≃ₐ[ℚ] K, ∑ i, (c i : K) * σ (∑ j, (M j i : K) * b j) = 0) ↔
      ∀ j, ∑ i, c i * M j i = 0 := by
  have h := rational_annihilator_conjugates c
    ({fun i => ∑ j, (M j i : K) * b j} : Set (I → K))
  simp only [Set.mem_singleton_iff, forall_eq] at h
  refine h.symm.trans ?_
  have hexpand :
      (∑ i, (c i : K) * (∑ j, (M j i : K) * b j)) =
        ∑ j, (∑ i, c i * M j i) • b j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Rat.smul_def, Rat.cast_mul, mul_assoc]
  rw [hexpand]
  constructor
  · exact fun hz => Fintype.linearIndependent_iff.mp hb (fun j => ∑ i, c i * M j i) hz
  · intro hz
    simp [hz]

end Q484.U19Actual
