import Mathlib

open Matrix

namespace Q484.N22Tangent

variable {K : Type*} [Field K]
variable {A C : Matrix (Fin 2) (Fin 2) K} {v w : Fin 2 → K}

theorem recover (ha : IsUnit A.det) (hc : IsUnit C.det)
    (h : (A * C⁻¹).mulVec v = w) : (C * A⁻¹).mulVec w = v := by
  rw [← h, Matrix.mulVec_mulVec, ← mul_assoc, mul_assoc C A⁻¹ A,
    Matrix.nonsing_inv_mul A ha, mul_one, Matrix.mul_nonsing_inv C hc, Matrix.one_mulVec]

theorem transport (ha : IsUnit A.det) (hc : IsUnit C.det)
    (h : (A * C⁻¹).mulVec v = w) (D : Matrix (Fin 2) (Fin 2) K) :
    (D * A⁻¹).mulVec w = (D * C⁻¹).mulVec v := by
  conv_rhs => rw [← recover ha hc h]
  rw [Matrix.mulVec_mulVec, ← mul_assoc, mul_assoc D C⁻¹ C,
    Matrix.nonsing_inv_mul C hc, mul_one]

end Q484.N22Tangent
