import Mathlib
namespace Q484.Unnumbered
open Real Filter

lemma sep_log_upper (C : ℕ) :
    ∀ᶠ q : ℝ in atTop, ∀ m : ℝ, 0 < m →
      m ≤ (2:ℝ) ^ (1 + √(log q / log 2)) → 2 * m ^ C < q := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [tendsto_log_atTop.eventually
    (eventually_gt_atTop (((2:ℝ)*C+2)^2 * log 2)), eventually_gt_atTop (1 : ℝ)] with q h hq
  intro m hm he
  have hx := (lt_div_iff₀ hp).mpr h
  have hsq := Real.sq_sqrt (div_nonneg (log_nonneg hq.le) hp.le)
  have hg : (2:ℝ)*C+2 < √(log q / log 2) := by
    nlinarith [Real.sqrt_nonneg (log q / log 2)]
  have hu := Real.log_le_log hm he
  rw [log_rpow (by norm_num : (0:ℝ)<2)] at hu
  rw [← Real.log_lt_log_iff (by positivity) (by linarith : 0 < q), log_mul (by norm_num) (by positivity), log_pow]
  have hc : 1 + C*(1 + √(log q / log 2)) < log q / log 2 := by
    nlinarith [mul_lt_mul_of_pos_right hg (show 0 < √(log q / log 2) by linarith)]
  nlinarith [(lt_div_iff₀ hp).mp hc, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg C)]

lemma sep_log_lower (C : ℕ) :
    ∀ᶠ m : ℝ in atTop, ∀ q : ℝ, 1 ≤ q →
      (2:ℝ) ^ √(log q / log 2) ≤ m → 2 * q * m ^ C < 2 ^ m := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hs := isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [hs.def (show 0 < log 2 / 2 by positivity),
    eventually_gt_atTop (((C:ℝ)+2)^2), eventually_gt_atTop (1:ℝ)] with m h hC hm
  intro q hq he
  have hm0 : 0 < m := by linarith
  have hq0 : 0 < q := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hm.le),
    abs_of_pos (by positivity), ← Real.sqrt_eq_rpow] at h
  have hl := Real.log_le_log (by positivity) he
  rw [log_rpow (by norm_num : (0:ℝ)<2)] at hl
  have hb : √(log q / log 2) ≤ √m / 2 := by
    apply le_of_mul_le_mul_right _ hp
    linarith
  have hq' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
  rw [Real.sq_sqrt (div_nonneg (log_nonneg hq) hp.le), div_pow, Real.sq_sqrt hm0.le] at hq'
  have hg : (C:ℝ)+2 < √m := by nlinarith [Real.sq_sqrt hm0.le, Real.sqrt_nonneg m]
  have hc : 1 + m / 2^2 + C*(√m/2) < m := by
    nlinarith [Real.sq_sqrt hm0.le,mul_lt_mul_of_pos_right hg (Real.sqrt_pos.mpr hm0)]
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), log_rpow (by norm_num : (0:ℝ)<2),
    log_mul (by positivity) (by positivity), log_mul (by norm_num) hq0.ne', log_pow]
  nlinarith [(div_le_iff₀ hp).mp hq', mul_lt_mul_of_pos_right hc hp,
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg C)]
end Q484.Unnumbered
