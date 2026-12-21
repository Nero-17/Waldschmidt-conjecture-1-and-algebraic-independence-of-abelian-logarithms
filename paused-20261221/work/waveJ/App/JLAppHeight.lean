import Mathlib

namespace Q484.Appendix25
open Real

theorem rectangularHeightBounds (m : ℕ) (hm : 1 ≤ m) :
    let H := (2 : ℤ)^⌊(19/20 : ℝ) * (log m / log 2)⌋₊ - 1
    0 ≤ H ∧ (H : ℝ) + 1 ≤ (m : ℝ) ^ (19/20 : ℝ) ∧
      (m : ℝ) ^ (19/20 : ℝ) < 2 * ((H : ℝ) + 1) := by
  let n := ⌊(19/20 : ℝ) * (log m / log 2)⌋₊
  change 0 ≤ (2 : ℤ)^n - 1 ∧ _
  refine ⟨sub_nonneg.mpr (one_le_pow₀ (by norm_num)), ?_⟩
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have mp := zero_lt_one.trans_le hm'
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  have hn : (n : ℝ) ≤ (19/20 : ℝ) * (log m / log 2) :=
    Nat.floor_le (mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg hm') lp.le))
  have hu : (19/20 : ℝ) * (log m / log 2) < (n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  rw [← mul_div_assoc] at hn hu
  have lower := (le_div_iff₀ lp).mp hn
  have upper := (div_lt_iff₀ lp).mp hu
  have he : (((2 : ℤ)^n - 1 : ℤ) : ℝ) + 1 = (2 : ℝ)^n := by
    push_cast
    ring
  change (((2 : ℤ)^n - 1 : ℤ) : ℝ) + 1 ≤ (m : ℝ) ^ (19/20 : ℝ) ∧
    (m : ℝ) ^ (19/20 : ℝ) < 2 * ((((2 : ℤ)^n - 1 : ℤ) : ℝ) + 1)
  rw [he]
  constructor
  · apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos mp _)).mp
    rw [Real.log_pow, Real.log_rpow mp]
    exact lower
  · apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos mp _) (by positivity)).mp
    rw [Real.log_rpow mp, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    linarith

theorem rectangularNodeIntegral (H z : ℤ) :
    (1 + H) * z^2 - (z^2 + H*z) =
      H * ((1 + H) * (-z) + (z^2 + H*z)) ∧
    (1 + H) * (-z) + (z^2 + H*z) = z * (z - 1) := by
  constructor <;> ring

#print axioms rectangularHeightBounds
#print axioms rectangularNodeIntegral
end Q484.Appendix25
