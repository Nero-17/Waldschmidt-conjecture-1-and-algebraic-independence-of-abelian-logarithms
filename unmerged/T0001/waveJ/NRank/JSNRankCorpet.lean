import Mathlib
namespace Q484.Main
theorem fw_log_modulus (d q t : ℕ) (hd : 0 < d) (N : ℝ) (hN : 0 < N) :
    Real.log (((2 : ℝ)^q)^d * N^t) / d = (q : ℝ) * Real.log 2 + t * (Real.log N / d) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  field_simp <;> ring
theorem fw_log_modulus_budget (d q t : ℕ) (hd : 0 < d) (N : ℝ) (hN : 0 < N)
    (E U : ℝ) (h : (q : ℝ) + t * (Real.log N / d) + E ≤ U) :
    Real.log (((2 : ℝ)^q)^d * N^t) / d + E ≤ U := by
  rw [fw_log_modulus d q t hd N hN]
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hq : (q : ℝ) * Real.log 2 ≤ q := mul_le_of_le_one_right (Nat.cast_nonneg q) h2
  linarith
end Q484.Main
