import Mathlib
namespace Q484.PositiveSection
theorem matrix_row_budget {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → κ → ℂ) (B : ι → ℝ) (ha : ∀ i j, ‖a i j‖ ≤ B i) :
    (∑ i, ∑ j, ‖a i j‖ ^ 2) ≤ (Fintype.card κ : ℝ) * ∑ i, B i ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ∑ _j : κ, B i ^ 2 := Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (ha i j) 2
    _ = _ := by simp
theorem matrix_row_fourth {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → κ → ℂ) (B : ι → ℝ) (ha : ∀ i j, ‖a i j‖ ≤ B i)
    {t P R d : ℝ} (ht : 0 ≤ t)
    (h : t * Real.logb 2 (2 + Real.sqrt ((Fintype.card κ : ℝ) * ∑ i, B i ^ 2)) ≤ P * R ^ d) :
    t * Real.logb 2 (2 + Real.sqrt (∑ i, ∑ j, ‖a i j‖ ^ 2)) ≤ P * R ^ d := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ht) h
  unfold Real.logb
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  apply Real.log_le_log (by positivity)
  exact add_le_add le_rfl (Real.sqrt_le_sqrt (matrix_row_budget a B ha))
end Q484.PositiveSection
