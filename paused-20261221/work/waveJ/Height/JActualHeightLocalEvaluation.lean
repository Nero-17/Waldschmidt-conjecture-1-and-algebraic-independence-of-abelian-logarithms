import Mathlib
namespace Q484.AddChange
variable {L J : Type*} [NormedField L] [Fintype J]

theorem actualAxisLocalArch
    (g f : J → L) (x : L) (N k : ℕ)
    (C X Y : ℝ)
    (he : x ^ N = ∑ j, g j * f j)
    (hg : ∀ j, ‖g j‖ ≤ C * X ^ (N - 4 * k))
    (hf : ∀ j, ‖f j‖ ≤ Y ^ k) :
    ‖x‖ ^ N ≤ (Fintype.card J : ℝ) * C * X ^ (N - 4 * k) * Y ^ k := by
  rw [← norm_pow, he]
  calc
    _ ≤ ∑ j, ‖g j * f j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : J, C * X ^ (N - 4 * k) * Y ^ k := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (hg j) (hf j) (norm_nonneg _) ((norm_nonneg _).trans (hg j))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem actualAxisLocalNonarch [IsUltrametricDist L]
    (g f : J → L) (x : L) (N k : ℕ)
    (C X Y : ℝ) (hC : 0 ≤ C) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (he : x ^ N = ∑ j, g j * f j)
    (hg : ∀ j, ‖g j‖ ≤ C * X ^ (N - 4 * k))
    (hf : ∀ j, ‖f j‖ ≤ Y ^ k) :
    ‖x‖ ^ N ≤ C * X ^ (N - 4 * k) * Y ^ k := by
  classical
  rw [← norm_pow, he]
  have hs (s : Finset J) :
      ‖∑ j ∈ s, g j * f j‖ ≤ C * X ^ (N - 4 * k) * Y ^ k := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, norm_zero]
      positivity
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hu := IsUltrametricDist.dist_triangle_max
        (g a * f a + ∑ j ∈ s, g j * f j) (∑ j ∈ s, g j * f j) 0
      rw [dist_zero_right, dist_eq_norm, add_sub_cancel_right, dist_zero_right] at hu
      apply hu.trans
      apply max_le _ ih
      rw [norm_mul]
      exact mul_le_mul (hg a) (hf a) (norm_nonneg _) ((norm_nonneg _).trans (hg a))
  exact hs Finset.univ

theorem actualAxisLocalCancel
    (N k : ℕ) (hN : 4 * k ≤ N)
    (X Y D : ℝ) (hX : 0 < X)
    (h : X ^ N ≤ D * X ^ (N - 4 * k) * Y ^ k) :
    X ^ (4 * k) ≤ D * Y ^ k := by
  apply le_of_mul_le_mul_right _ (pow_pos hX (N - 4 * k))
  calc
    X ^ (4 * k) * X ^ (N - 4 * k) = X ^ N := by
      rw [← pow_add, Nat.add_sub_of_le hN]
    _ ≤ _ := h
    _ = _ := by ring
end Q484.AddChange
