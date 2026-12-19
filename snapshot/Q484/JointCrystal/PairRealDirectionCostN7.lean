import Q484.JointCrystal.PairRealDirectionN7

namespace Q484.JointCrystal
open Q484.Smooth Q484.FourierCut

theorem pairRealDirectionCostN7 {d m H J a n : ℕ} {P Rs A P' : ℝ}
    (M : Matrix (Fin d) (Fin d) ℂ) (hm : 2 ≤ (m:ℝ))
    (hc : fourierRowBound (symbolDirections M) ≤ (m:ℝ)^a)
    (hcost : ((d:ℝ)*4 + J*((a:ℝ)+3))*Real.log m + H * Real.log 2 ≤ P * Rs^A)
    (hpay : (n:ℝ) * (P * Rs^A + 2) ≤ P' * Real.log 2) :
    (d:ℝ) * Real.log (2 * (m:ℝ)^2 + 1) + H * Real.log 2 +
      J * Real.log (1 + fourierRowBound (symbolDirections M) * (m:ℝ)^2) ≤ P * Rs^A ∧
    (n:ℝ) * (P * Rs^A) ≤ P' * Real.log 2 := by
  have hm1 : 1 ≤ (m:ℝ) := by linarith
  have h2 : 4 ≤ (m:ℝ)^2 := by nlinarith
  have h4 : 2 * (m:ℝ)^2 + 1 ≤ (m:ℝ)^4 := by nlinarith [sq_nonneg ((m:ℝ)^2 - 2)]
  have hC := (fourierRowBound_spec (symbolDirections M)).1
  have hpow : 1 ≤ (m:ℝ)^a * (m:ℝ)^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) (by linarith)
  have hd : 1 + fourierRowBound (symbolDirections M) * (m:ℝ)^2 ≤ (m:ℝ)^(a+3) := by
    rw [pow_succ (m:ℝ) (a+2), pow_add (m:ℝ) a 2]
    linarith only [hpow, mul_le_mul_of_nonneg_right hc (sq_nonneg (m:ℝ)),
      mul_le_mul_of_nonneg_left hm (show 0 ≤ (m:ℝ)^a * (m:ℝ)^2 by positivity)]
  have hx := Real.log_le_log (by positivity) h4
  have hy := Real.log_le_log (by positivity) hd
  rw [Real.log_pow] at hx hy
  push_cast at hx hy
  constructor
  · linarith only [hcost, mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) d),
      mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) J)]
  · linarith only [hpay, Nat.cast_nonneg (α := ℝ) n]

#print axioms pairRealDirectionCostN7
end Q484.JointCrystal
