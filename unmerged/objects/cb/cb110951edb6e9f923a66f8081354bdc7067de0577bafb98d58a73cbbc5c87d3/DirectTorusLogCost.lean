import Q484.SignedFull.DirectTrimCost
namespace Q484.HeightGrid
set_option maxHeartbeats 2000000
theorem factorial_log_cost (n : ℕ) :
    Real.logb 2 (n.factorial:ℝ) ≤ (n:ℝ)*Real.logb 2 (n:ℝ) := by
  have hp : 0 < n.factorial := Nat.factorial_pos _
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (show (0:ℝ) < n.factorial by positivity)
    (Nat.cast_le.mpr (Nat.factorial_le_pow n))
  simpa only [Nat.cast_pow, Real.logb_pow] using h

theorem torus_log_cost {N cut J : ℕ} (hN : 0 < N) :
    Real.logb 2 ((N ^ cut * cut.factorial * J.factorial * J.factorial : ℕ):ℝ) ≤
    (cut:ℝ)*(Real.logb 2 N + Real.logb 2 cut) + 2*(J:ℝ)*Real.logb 2 J := by
  have hj := Nat.factorial_pos J
  have hc := Nat.factorial_pos cut
  push_cast
  repeat rw [Real.logb_mul (by positivity) (by positivity)]
  rw [Real.logb_pow]
  linarith only [factorial_log_cost cut, factorial_log_cost J]

theorem torus_log_scale {N cut J : ℕ} {ρ P b : ℝ} (hr : 8 ≤ ρ) (hP : 0 ≤ P)
    (hN : 0 < N) (hc : (cut:ℝ) ≤ P*ρ^b) (hj : (J:ℝ) ≤ P*ρ^b)
    (hl : Real.logb 2 N ≤ ρ) (hlc : Real.logb 2 cut ≤ ρ) (hlj : Real.logb 2 J ≤ ρ) :
    Real.logb 2 ((N ^ cut * cut.factorial * J.factorial * J.factorial : ℕ):ℝ) ≤
      P*ρ^(b+2) := by
  have hr₀ : 0 < ρ := by linarith
  refine (torus_log_cost hN).trans ?_
  rw [Real.rpow_add hr₀, show ρ^(2:ℝ) = ρ^2 by norm_cast]
  have hs : 4*ρ ≤ ρ^2 := by nlinarith only [hr]
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg cut : (0:ℝ) ≤ cut),
    mul_le_mul_of_nonneg_left hlc (Nat.cast_nonneg cut : (0:ℝ) ≤ cut),
    mul_le_mul_of_nonneg_left hlj (Nat.cast_nonneg J : (0:ℝ) ≤ J),
    mul_le_mul_of_nonneg_right hc hr₀.le, mul_le_mul_of_nonneg_right hj hr₀.le,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ P*ρ^b by positivity)]
#print axioms torus_log_scale
end Q484.HeightGrid
