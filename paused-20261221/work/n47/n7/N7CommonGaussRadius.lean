import Mathlib

namespace Q484.Main

theorem n7_common_gauss_radius {T I : Type*} (degree : I → ℕ)
    (a : T → I → ℝ) (C B δ : ℝ) (hC : 0 ≤ C) (hB : 0 < B) (hδ : 0 < δ)
    (ha : ∀ t i, a t i ≤ C * B ^ degree i) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ ∀ t i,
      a t i * r ^ degree i ≤ C * (1 / 2 : ℝ) ^ degree i ∧
      a t i * r ^ degree i ≤ C := by
  let r := min (δ / 2) ((1 / 2) / B)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hBr : B * r ≤ 1 / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hB).mp (min_le_right _ _)
  refine ⟨r, hr, lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
  intro t i
  have h : a t i * r ^ degree i ≤ C * (1 / 2 : ℝ) ^ degree i := by
    calc
      _ ≤ C * B ^ degree i * r ^ degree i :=
        mul_le_mul_of_nonneg_right (ha t i) (pow_nonneg hr.le _)
      _ = C * (B * r) ^ degree i := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hB.le hr.le) hBr _) hC
  exact ⟨h, h.trans (mul_le_of_le_one_right hC
    (pow_le_one₀ (by norm_num) (by norm_num)))⟩

#print axioms n7_common_gauss_radius
end Q484.Main
