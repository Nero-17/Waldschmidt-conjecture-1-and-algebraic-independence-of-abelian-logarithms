import Mathlib

namespace Q484.Katz

theorem entry77ArchTruncation {F : Type} [Field F] (ψ : F →+* ℂ) (z : ℕ → F)
    (u : F) (D : ℝ) (h : ∀ n, ‖ψ (z n)‖ ≤ D ^ n) (n : ℕ) :
    ‖ψ (∑ i ∈ Finset.range n, z i * u ^ i)‖ ≤
      Real.exp ((1 + |D| * ‖ψ u‖) * n) := by
  have ht : |D| * ‖ψ u‖ ≤ Real.exp (|D| * ‖ψ u‖) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hn : (n : ℝ) ≤ Real.exp n :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [map_sum, add_mul, one_mul, Real.exp_add]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range n, Real.exp (|D| * ‖ψ u‖ * n) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [map_mul, map_pow, norm_mul, norm_pow]
      calc
        _ ≤ |D| ^ i * ‖ψ u‖ ^ i := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (h i).trans (by rw [← abs_pow]; exact le_abs_self _)
        _ ≤ Real.exp (|D| * ‖ψ u‖) ^ i := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) ht i
        _ ≤ _ := by
          rw [← Real.exp_nat_mul, mul_comm (i : ℝ)]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (by exact_mod_cast (Finset.mem_range.mp hi).le) (by positivity))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le

theorem entry77ArchTruncationExists {F : Type} [Field F] (ψ : F →+* ℂ) (z : ℕ → F)
    (u : F) (D : ℝ) (h : ∀ n, ‖ψ (z n)‖ ≤ D ^ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖ψ (∑ i ∈ Finset.range n, z i * u ^ i)‖ ≤ Real.exp (C * n) :=
  ⟨1 + |D| * ‖ψ u‖, by positivity, entry77ArchTruncation ψ z u D h⟩

theorem entry77ArchTruncationLog {F : Type} [Field F] (ψ : F →+* ℂ) (z : ℕ → F)
    (u : F) (D : ℝ) (h : ∀ n, ‖ψ (z n)‖ ≤ D ^ n) (n : ℕ) :
    Real.log (max 1 ‖ψ (∑ i ∈ Finset.range n, z i * u ^ i)‖) ≤
      (1 + |D| * ‖ψ u‖) * n := by
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  exact max_le (Real.one_le_exp_iff.mpr (by positivity)) (entry77ArchTruncation ψ z u D h n)

#print axioms entry77ArchTruncationExists
#print axioms entry77ArchTruncationLog
end Q484.Katz
