import Mathlib

namespace Q484.JointCrystal
open Filter

theorem many_move_cost (a b d t : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ m : ℕ in atTop,
      ((d : ℝ) * (C * (((m^a : ℕ) : ℝ) + 1)^5)^b)^t * ((2 : ℝ)^(m^5))⁻¹ ≤
        ((2 : ℝ)^(2*m^4))⁻¹ := by
  let c := ((d : ℝ) * (C * 2^5)^b)^t
  have hc := (tendsto_pow_const_div_const_pow_of_one_lt (a*5*b*t)
    (by norm_num : (1 : ℝ) < 2)).const_mul c
  rw [mul_zero] at hc
  filter_upwards [hc.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 3] with m hm hm3
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hb : ((m^a : ℕ) : ℝ) + 1 ≤ 2 * (m : ℝ)^a := by
    rw [Nat.cast_pow]
    linarith [one_le_pow₀ hm1 (n := a)]
  have hpoly : ((d : ℝ) * (C * (((m^a : ℕ) : ℝ) + 1)^5)^b)^t ≤ (2 : ℝ)^m := by
    calc
      _ ≤ ((d : ℝ) * (C * (2 * (m : ℝ)^a)^5)^b)^t := by gcongr
      _ = c * (m : ℝ)^(a*5*b*t) := by
        simp only [c,pow_mul,mul_pow]
        ring
      _ ≤ (2 : ℝ)^m := by
        change c * ((m : ℝ)^(a*5*b*t) / (2 : ℝ)^m) < 1 at hm
        rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hm
        exact hm.le
  have hr : m + 2*m^4 ≤ m^5 := by
    have h4 : m ≤ m^4 := by simpa using pow_le_pow_right₀ (by omega : 1 ≤ m) (by decide : 1 ≤ 4)
    calc
      _ ≤ m^4 * 3 := by omega
      _ ≤ m^4 * m := Nat.mul_le_mul_left _ hm3
      _ = _ := by ring
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right hpoly (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hr

end Q484.JointCrystal
