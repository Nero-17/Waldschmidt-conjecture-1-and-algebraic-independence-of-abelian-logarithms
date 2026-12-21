import Q484.HeightFull.N7SourceBudget24

namespace Q484.HeightFull

theorem n7Reserve26 (n c : ℕ) {aMax reserve arch : ℝ}
    (ha : 0 ≤ aMax)
    (bits : Real.log (1 + (c : ℝ) * (((n : ℝ)+1)^c * (((n : ℝ)+1)^c + 1))) /
      Real.log 2 ≤ reserve)
    (room : aMax + reserve ≤ arch) :
    0 ≤ reserve ∧
    1 + c * (((n : ℝ)+1)^c * (((n : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ reserve ∧
    (2:ℝ)^aMax + c * (((n:ℝ)+1)^c * ((2:ℝ)^aMax * ((n:ℝ)+1)^c + 1)) ≤
      (2:ℝ)^arch := by
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have one : 1 ≤ 1 + (c : ℝ) * (((n : ℝ)+1)^c * (((n : ℝ)+1)^c + 1)) :=
    le_add_of_nonneg_right (by positivity)
  have bound := Real.exp_le_exp.mpr ((div_le_iff₀ pos).mp bits)
  rw [Real.exp_log (lt_of_lt_of_le zero_lt_one one), mul_comm reserve,
    ← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)] at bound
  exact ⟨(div_nonneg (Real.log_nonneg one) pos.le).trans bits, bound,
    n7SourceBudget24 n c ha bound room⟩

#print axioms n7Reserve26
end Q484.HeightFull
