import Q484.JointCrystal.PairRealDirectionCostN7

namespace Q484.JointCrystal
open Q484.Smooth Q484.FourierCut

theorem pairRealFrequencyCostN7 {d m H J a n : ℕ} {P Rs A B : ℝ}
    (M : Matrix (Fin d) (Fin d) ℂ) (hm : 2 ≤ (m:ℝ))
    (hc : fourierRowBound (symbolDirections M) ≤ (m:ℝ)^a)
    (hr : 2 ≤ Rs) (hp : 1 ≤ P * Rs^A)
    (hh : H * Real.log 2 ≤ P * Rs^A)
    (hj : ((a:ℝ)+4) * ((J:ℝ)+d) * Real.log m ≤ P * Rs^A)
    (hn : (n:ℝ) ≤ Rs^B) :
    (d:ℝ) * Real.log (2 * (m:ℝ)^2 + 1) + H * Real.log 2 +
      J * Real.log (1 + fourierRowBound (symbolDirections M) * (m:ℝ)^2) ≤ P * Rs^(A+1) ∧
    (n:ℝ) * (P * Rs^(A+1)) ≤ (P * Rs^(A+1+B+2)) * Real.log 2 := by
  have hr0 : 0 < Rs := by linarith
  have hu : 2 * (P * Rs^A) ≤ P * Rs^(A+1) := by
    rw [Real.rpow_add hr0, Real.rpow_one]
    linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ P * Rs^A by linarith)]
  have hu2 : 2 ≤ P * Rs^(A+1) := by linarith
  apply pairRealDirectionCostN7 M hm hc
  · have hlog := Real.log_nonneg (show 1 ≤ (m:ℝ) by linarith)
    have hcoef : (d:ℝ)*4 + J*((a:ℝ)+3) ≤ ((a:ℝ)+4) * ((J:ℝ)+d) := by
      nlinarith [show 0 ≤ (a:ℝ)*d by positivity]
    linarith only [mul_le_mul_of_nonneg_right hcoef hlog, hh, hj, hu]
  · have hlo : (1:ℝ)/2 ≤ Real.log 2 := by
      convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1 <;> norm_num
    have hs : 2 ≤ Rs^(2:ℝ) * Real.log 2 := by
      have hs2 : 4 ≤ Rs^(2:ℝ) := by
        norm_num
        nlinarith
      linarith only [mul_le_mul hs2 hlo (by norm_num) (by positivity)]
    calc
      _ ≤ Rs^B * (2 * (P * Rs^(A+1))) :=
        mul_le_mul hn (by linarith) (by linarith) (by positivity)
      _ ≤ Rs^B * ((Rs^(2:ℝ) * Real.log 2) * (P * Rs^(A+1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (by linarith)) (by positivity)
      _ = _ := by
        rw [Real.rpow_add hr0 (A+1+B) 2, Real.rpow_add hr0 (A+1) B]
        ring

#print axioms pairRealFrequencyCostN7
end Q484.JointCrystal
