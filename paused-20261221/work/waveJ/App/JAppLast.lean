import Mathlib

namespace Q484.Appendix25

/-- The determinant estimate at the end of Appendix B forces
    rank at least 3d/(4+B/E). Only the crude determinant upper
    bound 2^d is needed. All exponents are real to avoid truncation. -/
theorem determinant_forces_rank_fraction (E B d r : ℝ)
    (hE : 1 ≤ E) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hdet : (2 : ℝ) ^ (4 * E * (d - r) - B * r) ≤
      (1 + (2 : ℝ) ^ (-3 * E)) ^ d) :
    3 * d / (4 + B / E) ≤ r := by
  have ep : 0 < E := by linarith
  have small : (2 : ℝ) ^ (-3 * E) ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have upper : (1 + (2 : ℝ) ^ (-3 * E)) ^ d ≤ (2 : ℝ) ^ d :=
    Real.rpow_le_rpow (by positivity) (by linarith) hd
  have power : 4 * E * (d - r) - B * r ≤ d := by
    by_contra! h
    exact (not_lt_of_ge (hdet.trans upper))
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h)
  apply (div_le_iff₀ (by positivity : 0 < 4 + B / E)).2
  by_contra! h
  have bad := mul_lt_mul_of_pos_right h ep
  rw [mul_assoc r, add_mul, div_mul_cancel₀ _ ep.ne'] at bad
  nlinarith [mul_nonneg (sub_nonneg.mpr hE) hd]

end Q484.Appendix25
