import Mathlib

namespace Q484.N4Trace

theorem jointSizeProduct {x y a b c : ℝ}
    (hx : |x| ≤ Real.exp a) (hy : |y| ≤ Real.exp b)
    (h : a + b ≤ c) : |x * y| ≤ Real.exp c := by
  rw [abs_mul]
  calc
    _ ≤ Real.exp a * Real.exp b :=
      mul_le_mul hx hy (abs_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (a + b) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr h

theorem jointSizeFixedFactor {k x a b : ℝ} (hk : 0 < k)
    (hx : |x| ≤ Real.exp a) (h : Real.log k + a ≤ b) :
    |k * x| ≤ Real.exp b := by
  apply jointSizeProduct (a := Real.log k) _ hx h
  rw [Real.exp_log hk, abs_of_pos hk]

theorem jointSizeOriginalBudget {degree discr m R w scale p : ℝ}
    {q t a b : ℕ} (hm : 0 ≤ m) (hR : 2 ≤ R)
    (hdegree : Real.logb 2 degree + Real.logb 2 |discr| / degree ≤ m * R ^ a)
    (hq : 2 * (q : ℝ) ≤ m * R ^ a)
    (ht : (t : ℝ) ≤ R ^ b)
    (hbudget : m * R ^ (a + b + 2) ≤ w * (scale / 3 - Real.logb 2 p)) :
    Real.logb 2 degree + Real.logb 2 |discr| / degree +
      2 * (q : ℝ) + (t : ℝ) * (m * R ^ a) ≤ w * (scale / 3 - Real.logb 2 p) := by
  have hr : 1 ≤ R := by linarith
  have hbase : 0 ≤ m * R ^ a := mul_nonneg hm (pow_nonneg (by linarith) _)
  have hmono := mul_le_mul_of_nonneg_left (one_le_pow₀ hr : 1 ≤ R ^ b) hbase
  have hterm := mul_le_mul_of_nonneg_right ht hbase
  have hlarge := mul_le_mul_of_nonneg_left (show 3 ≤ R ^ 2 by nlinarith)
    (mul_nonneg hbase (pow_nonneg (show 0 ≤ R by linarith) b))
  apply le_trans _ hbudget
  rw [pow_add, pow_add]
  linarith only [hdegree, hq, hmono, hterm, hlarge]

end Q484.N4Trace
