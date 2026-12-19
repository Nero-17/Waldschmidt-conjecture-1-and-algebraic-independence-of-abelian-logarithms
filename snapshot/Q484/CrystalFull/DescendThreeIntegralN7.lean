import Q484.CrystalFull.DescendThreeJoinN7
namespace Q484.CrystalFull
open Q484.Crystal

theorem descendThreeIntegralN7 {K : Type*} [NormedField K] [CharZero K]
    [IsUltrametricDist K] {z : Fin 3 → K}
    (bound : ∀ j, ‖z j‖ ≤ ‖(12 : K)⁻¹‖) (N : ℕ) (j : Fin 3) :
    ‖((12 * N^4 : ℕ) : K) * z j‖ ≤ 1 := by
  have hn : ‖(N : K)‖ ≤ 1 := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (le_of_eq norm_one))
  push_cast
  rw [mul_right_comm, norm_mul, norm_pow]
  apply mul_le_one₀ _ (by positivity) (pow_le_one₀ (norm_nonneg _) hn)
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (bound j) (norm_nonneg (12 : K))).trans
  rw [← norm_mul, mul_inv_cancel₀ (by norm_num : (12 : K) ≠ 0), norm_one]

#print axioms descendThreeIntegralN7
end Q484.CrystalFull
