import Mathlib

namespace Q484.N28

variable {K : Type*} [Field K] [CharZero K]

/-- The coefficient of the exact differential in units of dx/(2y). -/
theorem exactDifferential (x a y : K) (hx : x - a ≠ 0)
    (curve : y ^ 2 = x * (x - 1) * (x - a)) :
    (((2 * x - 1) * (x - a) + x * (x - 1)) * (x - a) - 2 * y ^ 2) /
      (x - a) ^ 2 = x - a - a * (a - 1) / (x - a) := by
  rw [curve]
  field_simp
  <;> ring

/-- The connection applied to the second representative. -/
theorem secondRepresentative (x a : K) (hx : x - a ≠ 0) :
    -(2 * a * (a - 1)) + (x - a) * (a * (a - 1) / (x - a)) =
      -(a * (a - 1)) := by
  field_simp
  <;> ring

theorem firstClass {V : Type*} [AddCommGroup V] (cl : K →+ V)
    (x a y : K) (hx : x - a ≠ 0) (curve : y ^ 2 = x * (x - 1) * (x - a))
    (exactZero : cl ((((2 * x - 1) * (x - a) + x * (x - 1)) * (x - a) -
      2 * y ^ 2) / (x - a) ^ 2) = 0) :
    cl (a * (a - 1) / (x - a)) = cl (x - a) := by
  rw [exactDifferential x a y hx curve, map_sub, sub_eq_zero] at exactZero
  exact exactZero.symm

theorem frameAtCenter (R : Matrix (Fin 2) (Fin 2) K)
    (hR : IsUnit R.det) (e : K) :
    R * (1 : Matrix (Fin 2) (Fin 2) K) * R⁻¹ * !![1, 0; e, 1] =
      !![1, 0; e, 1] := by
  rw [mul_one, Matrix.mul_nonsing_inv R hR, one_mul]

theorem recoverInverseComparison (R S B : Matrix (Fin 2) (Fin 2) K)
    (hR : IsUnit R.det) (hS : IsUnit S.det) (e : K) :
    R⁻¹ * (R * B⁻¹ * S⁻¹ * !![1, 0; e, 1]) * !![1, 0; -e, 1] * S = B⁻¹ := by
  have hi : (!![1, 0; e, 1] : Matrix (Fin 2) (Fin 2) K) * !![1, 0; -e, 1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, Matrix.nonsing_inv_mul R hR, one_mul,
    mul_assoc (B⁻¹ * S⁻¹), hi, mul_one, mul_assoc, Matrix.nonsing_inv_mul S hS, mul_one]

end Q484.N28
