import Mathlib

namespace Q484.U27Actual
open Filter

theorem sample_height_eventually :
    ∀ᶠ m : ℕ in atTop, ⌊(m : ℝ) ^ (9/10 : ℝ)⌋₊ <
      (2 : ℕ)^⌊(19/20 : ℝ) * (Real.log m / Real.log 2)⌋₊ - 1 := by
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop (60 * Real.log 2)),
    eventually_ge_atTop (1 : ℕ)] with m hm hm1
  let k := ⌊(19/20 : ℝ) * (Real.log m / Real.log 2)⌋₊
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfloor : 19/20 * Real.log m < (k + 1 : ℝ) * Real.log 2 := by
    apply (div_lt_iff₀ htwo).mp
    rw [mul_div_assoc]
    exact Nat.lt_floor_add_one _
  have h1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm1
  have h0 : 0 < (m : ℝ) := zero_lt_one.trans_le h1
  have hpow : 1 ≤ (m : ℝ) ^ (9/10 : ℝ) := Real.one_le_rpow h1 (by norm_num)
  have hgap : 2 * (m : ℝ) ^ (9/10 : ℝ) < (2 : ℝ)^k := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow h0, Real.log_pow]
    linarith
  have hnat : ⌊(m : ℝ) ^ (9/10 : ℝ)⌋₊ + 1 < (2 : ℕ)^k := by
    have hf := Nat.floor_le (show 0 ≤ (m : ℝ) ^ (9/10 : ℝ) by positivity)
    have h : (⌊(m : ℝ) ^ (9/10 : ℝ)⌋₊ : ℝ) + 1 < (2 : ℝ)^k := by linarith
    exact_mod_cast h
  change ⌊(m : ℝ) ^ (9/10 : ℝ)⌋₊ < (2 : ℕ)^k - 1
  omega

end Q484.U27Actual
