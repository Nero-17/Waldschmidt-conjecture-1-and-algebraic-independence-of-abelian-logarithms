import Mathlib
namespace Q484.JTShiftCollected
theorem archPower (P G k : ℕ) (r : ℝ) (h : (P : ℝ) / G ≤ r) : (P : ℝ) ^ k / (G : ℝ) ^ k ≤ r ^ k := by
  rw [← div_pow]
  exact pow_le_pow_left₀ (by positivity) h k
theorem archBudget (P G k m : ℕ) (r b : ℝ) (h : (P : ℝ) / G ≤ r) (hb : (m : ℝ) * r ^ k < b) : (m : ℝ) * ((P : ℝ) ^ k / (G : ℝ) ^ k) < b :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (archPower P G k r h) (by positivity)) hb
theorem collision_budget {x d D : ℝ} {n : ℕ} (hd : 0 < d) (h : d ≤ D) (hx : 4*x < d^n) : x / D^n < 1/4 := by
  rw [div_lt_div_iff₀ (pow_pos (hd.trans_le h) _) (by norm_num : (0:ℝ)<4)]
  linarith [pow_le_pow_left₀ hd.le h n]
end Q484.JTShiftCollected
