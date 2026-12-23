import Mathlib
namespace Q484.Sampling
open Matrix

theorem u11Trace {I J K : Type} [Fintype I] [Fintype J] [NormedField K]
    (A A' : Matrix I J K) (B B' : Matrix J I K)
    (a b ε δ : ℝ) (hε : 0 ≤ ε) (ha : 0 ≤ a)
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ j i, ‖B' j i‖ ≤ b)
    (hAA : ∀ i j, ‖A' i j - A i j‖ ≤ ε)
    (hBB : ∀ j i, ‖B' j i - B j i‖ ≤ δ) :
    ‖(A' * B').trace - (A * B).trace‖ ≤
      (Fintype.card I : ℝ) * (Fintype.card J * (ε * b + a * δ)) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : I, ∑ j : J, (ε * b + a * δ) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [show A' i j * B' j i - A i j * B j i =
        (A' i j - A i j) * B' j i + A i j * (B' j i - B j i) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul (hAA i j) (hB j i) (norm_nonneg _) hε)
        (mul_le_mul (hA i j) (hBB j i) (norm_nonneg _) ha)
    _ = _ := by simp [nsmul_eq_mul, mul_add]
end Q484.Sampling
