import JMTowerU

namespace Q484.Mixed

theorem towerPhysicalReceiveExplicit (B T c : ℕ) (recvHeight : ℝ) :
    max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (T.factorial : ℝ)^c) ≤
      (2 : ℝ)^((B : ℝ) + max 0 recvHeight + (c : ℝ) * (T : ℝ)^2) := by
  have hfac : T.factorial ≤ 2^(T^2) := by
    calc
      T.factorial ≤ T^T := Nat.factorial_le_pow T
      _ ≤ (2^T)^T := Nat.pow_le_pow_left (Nat.lt_two_pow_self : T < 2^T).le T
      _ = 2^(T^2) := by rw [← pow_mul, sq]
  have hpow : (T.factorial : ℝ)^c ≤ (2 : ℝ)^((c : ℝ) * (T : ℝ)^2) := by
    have h : (T.factorial : ℝ) ≤ (2 : ℝ)^(T^2) := by exact_mod_cast hfac
    have hcast : (c : ℝ) * (T : ℝ)^2 = ((T^2 * c : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast, Real.rpow_natCast, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h c
  apply max_le
  · rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    exact le_trans (le_add_of_nonneg_right (le_max_left 0 recvHeight))
      (le_add_of_nonneg_right (by positivity))
  · refine (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (2 : ℝ)^recvHeight)).trans ?_
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    gcongr
    exact le_trans (le_max_right 0 recvHeight) (le_add_of_nonneg_left (Nat.cast_nonneg B))

end Q484.Mixed
