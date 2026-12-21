import Q484.HeightFull.ChosenStageLetterArch

namespace Q484.CompareFull.Split

theorem chosenActualPolySize {D deg v : ℕ} {R P A u : ℝ}
    (hD : D ≤ deg) (hR : 1 ≤ R) (hP : 1 ≤ P) (hA : u+u ≤ A)
    (hlog : Real.logb 2 ((deg:ℝ)+1) ≤ R^u) (hv : (v:ℝ) ≤ R^u) :
    ((D:ℝ)+1)^v ≤ (2:ℝ)^(P*R^A) := by
  have hR₀ : 0 < R := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : Real.log ((D:ℝ)+1) ≤ R^u * Real.log 2 := by
    apply le_trans (Real.log_le_log (by positivity)
      (show (D:ℝ)+1 ≤ deg+1 by exact_mod_cast Nat.add_le_add_right hD 1))
    exact (div_le_iff₀ hl).mp hlog
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_rpow (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ R^u * (R^u * Real.log 2) :=
      mul_le_mul hv h (Real.log_nonneg (by simp)) (by positivity)
    _ = R^(u+u)*Real.log 2 := by rw [Real.rpow_add hR₀, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le hR hA).trans
        (le_mul_of_one_le_left (by positivity) hP)) hl.le

#print axioms chosenActualPolySize
end Q484.CompareFull.Split
