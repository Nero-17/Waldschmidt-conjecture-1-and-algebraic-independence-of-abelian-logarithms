import JXAppForward

namespace Q484.JVAppMatrix
open Real

private theorem jz_factorial_le_pow (n k : ℕ) (hk : k ≤ n) :
    k.factorial ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul (ih (Nat.le_of_succ_le hk)) hk

/-- Log bounds for the two Euclidean amplification constants, keeping
the actual separation of the block. -/
theorem jz_two_log_bounds {n : ℕ} (hn : 0 < n) {B δ : ℝ} (hb : 0 ≤ B)
    (hδ : 0 < δ) :
    log ((n : ℝ) * max 1 B ^ (n - 1)) ≤
        log (n : ℝ) + ((n - 1 : ℕ) : ℝ) * log (1 + B) ∧
    log ((n : ℝ) * (((n - 1).factorial : ℝ) *
        ((1 + B) / δ) ^ (n - 1))) ≤
        log (n : ℝ) + ((n - 1 : ℕ) : ℝ) *
          (log (n : ℝ) + log (1 + B) - log δ) := by
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : 0 < max (1 : ℝ) B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  constructor
  · rw [log_mul hnp.ne' (by positivity), log_pow]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (log_le_log hm (max_le (by linarith) (by linarith))) (by positivity))
  · have hf : 0 < ((n - 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (n - 1)
    have hfac : ((n - 1).factorial : ℝ) ≤ (n : ℝ) ^ (n - 1) := by
      exact_mod_cast jz_factorial_le_pow n (n - 1) (Nat.sub_le n 1)
    have hlog := log_le_log hf hfac
    rw [log_pow] at hlog
    rw [log_mul hnp.ne' (by positivity), log_mul hf.ne' (by positivity),
      log_pow, log_div (by positivity) hδ.ne']
    linarith only [hlog]

end Q484.JVAppMatrix
