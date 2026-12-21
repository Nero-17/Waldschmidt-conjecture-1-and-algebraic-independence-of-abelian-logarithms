import Mathlib

namespace Q484.Crystal.NeroFirstCopy

theorem quatNorm {D : Type} [Ring D] [Algebra ℚ D] (w j : D)
    (hw : w^2 = -3) (hj : j^2 = -1) (ha : j*w = -(w*j)) (a b c d : ℚ) :
    (a • (1:D)+b • w+c • j+d • (w*j)) * (a • (1:D)-b • w-c • j-d • (w*j)) =
      (a^2+3*b^2+c^2+3*d^2) • (1:D) := by
  have ww : w*w = -((3 : ℚ) • (1:D)) := by
    rw [← pow_two, hw, Algebra.smul_def, mul_one, map_ofNat]
  have jj : j*j = -(1:D) := by rw [← pow_two, hj]
  have kw : (w*j)*w = -(w*(w*j)) := by
    rw [mul_assoc, ha, mul_neg]
  have jk : j*(w*j) = -((w*j)*j) := by
    rw [← mul_assoc, ha, neg_mul]
  have kk : (w*j)*(w*j) = -((3 : ℚ) • (1:D)) := by
    rw [← mul_assoc, kw, neg_mul, mul_assoc w (w*j) j, mul_assoc w j j,
      jj, mul_neg, mul_one, mul_neg, neg_neg, ww]
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
    one_mul, mul_one, ww, jj, kk, kw, jk, ha, smul_neg]
  module

#print axioms quatNorm

end Q484.Crystal.NeroFirstCopy
