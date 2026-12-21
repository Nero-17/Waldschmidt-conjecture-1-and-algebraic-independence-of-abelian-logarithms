import Q484.CrystalFull.JetHeightStandardJoint

namespace Q484.CrystalFull
open Real

theorem jetHeight_log_power (H : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (H : ℝ) * log (max 1 x) ≤ H * log ((H : ℝ)+2) + x := by
  have hp : 0 < max 1 x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h := log_le_sub_one_of_pos (div_pos hp (by positivity : (0:ℝ) < H+2))
  rw [log_div hp.ne' (by positivity)] at h
  have h₁ : max 1 x ≤ (H:ℝ)+2+x := max_le (by linarith) (by linarith)
  have h₂ : (H:ℝ) * (max 1 x / ((H:ℝ)+2) - 1) ≤ x := by
    rw [mul_sub,mul_one,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) H)]
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) H)]

theorem jetHeight_log_den (d r b N H : ℕ) (hd : 0 < d) (hr : 0 < r) (hb : 0 < b) :
    log ((↑(r^N * (H.factorial*d^H*b) : ℕ)) : ℝ) ≤
      log b + H * log ((H : ℝ)+2) + (log r + log d) * ((N:ℝ)+H) := by
  have hf : (H.factorial : ℝ) ≤ ((H : ℝ)+2)^H :=
    (show (H.factorial : ℝ) ≤ (H : ℝ)^H by exact_mod_cast Nat.factorial_le_pow H).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) H)
  have hl := log_le_log (by positivity : (0:ℝ) < H.factorial) hf
  rw [log_pow] at hl
  have hrd := log_nonneg (show (1:ℝ) ≤ r by exact_mod_cast hr)
  have hdd := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
  push_cast
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow]
  nlinarith [mul_nonneg hrd (Nat.cast_nonneg (α := ℝ) H),
    mul_nonneg hdd (Nat.cast_nonneg (α := ℝ) N)]

theorem jetHeight_log_arch (H N : ℕ) {c w M Y : ℝ} (hc : 0 ≤ c) (hw : 1 ≤ w)
    (hy : Y ≤ ((H:ℝ)+1) * (max 1 (c*N))^H * M * w^N) :
    log (max 1 Y) ≤ log (max 1 M) + H * log ((H:ℝ)+2) +
      (1+c+log w) * ((N:ℝ)+H) := by
  have hm : 1 ≤ max 1 M := le_max_left _ _
  have ht : 1 ≤ max 1 (c*(N:ℝ)) := le_max_left _ _
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have h : max 1 Y ≤ ((H:ℝ)+1) * (max 1 (c*N))^H * max 1 M * w^N := by
    refine max_le ?_ (hy.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (by positivity)))
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ ht)) hm) (one_le_pow₀ hw)
  have hlog := log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow] at hlog
  have ht' := jetHeight_log_power H (show 0 ≤ c*(N:ℝ) by positivity)
  have h₁ := log_le_sub_one_of_pos (show (0:ℝ) < H+1 by positivity)
  nlinarith [mul_nonneg (log_nonneg hw) (Nat.cast_nonneg (α := ℝ) H),
    mul_nonneg hc (Nat.cast_nonneg (α := ℝ) H)]

end Q484.CrystalFull
