import Mathlib

namespace Q484.JAATorGrid

open scoped BigOperators

theorem radius {n d : ℕ} (x a : Fin d → ℝ) (k : Fin d → Fin n)
    (h : ∀ i, |x i - (a i + (k i : ℝ) / n)| ≤ 1 / (2 * (n : ℝ))) :
    Real.sqrt (∑ i, (x i - (a i + (k i : ℝ) / n)) ^ 2) ≤
      Real.sqrt d / (2 * (n : ℝ)) := by
  calc
    _ ≤ Real.sqrt (∑ _i : Fin d, (1 / (2 * (n : ℝ))) ^ 2) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = Real.sqrt d / (2 * (n : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      ring

theorem box_volume {n d : ℕ} (hn : 0 < n) (c : Fin d → ℝ) :
    (∏ i, ((c i + 1 / (2 * (n : ℝ))) - (c i - 1 / (2 * (n : ℝ))))) =
      (1 / (n : ℝ)) ^ d := by
  calc
    _ = ∏ _i : Fin d, (1 / (n : ℝ)) := by
      apply Finset.prod_congr rfl
      intro i _
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      field_simp <;> ring
    _ = _ := by simp

theorem total_volume {n d : ℕ} (hn : 0 < n) :
    (Fintype.card (Fin d → Fin n) : ℝ) * (1 / (n : ℝ)) ^ d = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [← mul_pow, one_div, mul_inv_cancel₀ hn'.ne', one_pow]

end Q484.JAATorGrid
