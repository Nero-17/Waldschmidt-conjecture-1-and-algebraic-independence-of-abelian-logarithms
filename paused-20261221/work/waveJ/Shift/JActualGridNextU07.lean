import Mathlib
namespace Q484.U7

theorem fixedFourierRow {I : Type} (coeff : ℕ → I → ℂ) (H : ℝ)
    (tail : ℕ → I → ℝ)
    (bound : ∀ t i, ‖coeff t i‖ ≤ (2 : ℝ) ^ H * min 1 (tail t i))
    (t : ℕ) (row : Finset I) (x : I → ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hx : ∀ i ∈ row, ‖x i‖ ≤ R) :
    ‖∑ i ∈ row, coeff t i * x i‖ ≤
      ((2 : ℝ) ^ H * ∑ i ∈ row, min 1 (tail t i)) * R ∧
    ‖∑ i ∈ row, coeff t i * x i‖ ≤
      (row.card : ℝ) * (2 : ℝ) ^ H * R := by
  have h : ‖∑ i ∈ row, coeff t i * x i‖ ≤ (∑ i ∈ row, ‖coeff t i‖) * R := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hx i hi) (norm_nonneg _)
  constructor
  · refine h.trans (mul_le_mul_of_nonneg_right ?_ hR)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => bound t i
  · refine h.trans (mul_le_mul_of_nonneg_right ?_ hR)
    calc
      _ ≤ ∑ _i ∈ row, (2 : ℝ) ^ H := by
        refine Finset.sum_le_sum fun i _ => (bound t i).trans ?_
        exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
end Q484.U7
