import Mathlib

namespace Q484.Height

theorem family_scale_error (n M : ℕ) {B δ : ℝ} {y z : ℂ}
    (hB : 1 ≤ B) (hδ : 0 ≤ δ) (hδ' : δ ≤ B * (1/2 : ℝ)^M)
    (hy : ‖y‖ ≤ B) (hz : ‖z‖ ≤ B) :
    ‖y‖ * (B + δ)^n * ((1/2 : ℝ)^M * 2) +
      ‖y‖ * ((n : ℝ) * δ * (B + δ)^n) * ‖z‖ ≤
      (2 + (n : ℝ)) * ((2 * B)^(n + 3)) * (1/2 : ℝ)^M := by
  have hp : 0 < B := by linarith
  have h₁ : B + δ ≤ 2 * B := by
    have hc : (1/2 : ℝ)^M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hc hp.le]
  have h₂ : B ≤ (2 * B)^3 := by
    calc
      B ≤ 2 * B := by linarith
      _ = (2 * B)^1 := by ring
      _ ≤ (2 * B)^3 := pow_le_pow_right₀ (by linarith) (by decide)
  have h₃ : B^3 ≤ (2 * B)^3 := pow_le_pow_left₀ hp.le (by linarith) _
  calc
    _ ≤ B * (2 * B)^n * ((1/2 : ℝ)^M * 2) +
        B * ((n : ℝ) * (B * (1/2 : ℝ)^M) * (2 * B)^n) * B := by
      have ht := pow_le_pow_left₀ (show 0 ≤ B + δ by positivity) h₁ n
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul hy ht (by positivity) hp.le) (by positivity))
        (mul_le_mul (mul_le_mul hy (mul_le_mul
          (mul_le_mul_of_nonneg_left hδ' (by positivity)) ht (by positivity) (by positivity))
          (by positivity) hp.le) hz (by positivity) (by positivity))
    _ = (2 * B + (n : ℝ) * B^3) * (2 * B)^n * (1/2 : ℝ)^M := by ring
    _ ≤ (2 * (2 * B)^3 + (n : ℝ) * (2 * B)^3) * (2 * B)^n * (1/2 : ℝ)^M := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left h₂ (by norm_num))
          (mul_le_mul_of_nonneg_left h₃ (by positivity))) (by positivity)) (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem family_scale_budget {n M L T : ℕ} {B : ℝ}
    (hB : 1 ≤ B) (hn : 2 + (n : ℝ) ≤ (2 : ℝ)^L)
    (hb : 2 * B ≤ (2 : ℝ)^L) (hM : (n + 4) * L + T ≤ M) :
    (2 + (n : ℝ)) * ((2 * B)^(n + 3)) * (1/2 : ℝ)^M ≤ (1/2 : ℝ)^T := by
  have hp : 0 < B := by linarith
  rw [one_div, inv_pow, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀
    (by positivity) (by positivity), one_mul]
  calc
    _ ≤ (2 : ℝ)^L * ((2 : ℝ)^L)^(n+3) * (2 : ℝ)^T :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hn (pow_le_pow_left₀ (by positivity) hb _) (by positivity)
          (by positivity)) (by positivity)
    _ = (2 : ℝ)^((n+4)*L+T) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hM

end Q484.Height
