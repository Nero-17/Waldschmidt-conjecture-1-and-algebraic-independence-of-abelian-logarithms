import JActualU19

namespace Q484.U19Actual

theorem rational_coefficients_conjugates_span {K I J : Type*} [Field K] [CharZero K]
    [Fintype I] [Fintype J] (c : I → ℚ) (b : J → K) (hb : LinearIndependent ℚ b)
    (M : J → I → ℚ) :
    (∀ σ : K ≃ₐ[ℚ] K, ∑ i, (c i : K) * σ (∑ j, (M j i : K) * b j) = 0) ↔
      ∀ x ∈ Submodule.span ℚ (Set.range M), ∑ i, c i * x i = 0 := by
  rw [rational_coefficients_conjugates c b hb M]
  constructor
  · intro h x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      exact h j
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul a x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_left_comm (c _) a]
      rw [← Finset.mul_sum, hx, mul_zero]
  · intro h j
    exact h (M j) (Submodule.subset_span ⟨j,rfl⟩)

end Q484.U19Actual
