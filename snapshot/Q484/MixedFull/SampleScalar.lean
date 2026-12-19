import Mathlib

namespace Q484.Mixed

theorem sampleFactorialLog (n c : ℕ) :
    Real.log ((n.factorial : ℝ)^c) / Real.log 2 ≤ (c : ℝ) * (n : ℝ)^2 := by
  have h : (n.factorial : ℝ) ≤ (2 : ℝ)^(n*n) := by
    rw [pow_mul]
    exact_mod_cast (Nat.factorial_le_pow n).trans
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)).le n)
  have hp : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
  refine (Real.log_le_log (pow_pos hp c) (pow_le_pow_left₀ hp.le h c)).trans_eq ?_
  rw [Real.log_pow,Real.log_pow,Nat.cast_mul]
  ring

theorem sampleCorrectionPow (n c : ℕ) :
    1 + (c : ℝ) * (((n : ℝ)+1)^c * (((n : ℝ)+1)^c+1)) ≤
      (2 : ℝ)^((2*(c : ℝ)+2)*((n : ℝ)+c+1)) := by
  have hh : 1 + c * ((n+1)^c * ((n+1)^c+1)) ≤ 2^((2*c+2)*(n+c+1)) := by
    let x := (n+1)^c
    have hx : 1 ≤ x := pow_pos (Nat.succ_pos n) c
    have he : x ≤ 2^(n*c) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (show n+1 ≤ 2^n from Nat.lt_two_pow_self) c
    calc
      1 + c * (x * (x + 1)) ≤ (c+1) * (x * (x + 1)) := by
        rw [add_mul,one_mul,add_comm (c * _)]
        exact Nat.add_le_add_right (Nat.one_le_iff_ne_zero.mpr (by positivity)) _
      _ ≤ 2^c * (2^(n*c) * (2^(n*c) * 2)) := by
        exact Nat.mul_le_mul (show c+1 ≤ 2^c from Nat.lt_two_pow_self)
          (Nat.mul_le_mul he (by omega))
      _ = 2^(c + (n*c + (n*c + 1))) := by simp only [pow_add,pow_one]
      _ ≤ 2^((2*c+2)*(n+c+1)) := by
        apply Nat.pow_le_pow_right (by decide)
        nlinarith
  have hcast : (2*(c : ℝ)+2)*((n : ℝ)+c+1) = (((2*c+2)*(n+c+1) : ℕ) : ℝ) := by
    norm_cast
  rw [hcast,Real.rpow_natCast]
  exact_mod_cast hh

end Q484.Mixed
