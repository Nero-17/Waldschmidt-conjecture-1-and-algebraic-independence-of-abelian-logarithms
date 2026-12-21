import Mathlib

namespace Q484.N22Short
variable {K : Type*} [Field K]
open Matrix

def gauge (c : K) : Matrix (Fin 2) (Fin 2) K := !![1, 0; -c, 1]

@[simp] theorem gauge_cancel (c : K) : gauge c * gauge (-c) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gauge, Matrix.mul_apply, Fin.sum_univ_two]

theorem gauge_inverse (c : K) : (gauge c)⁻¹ = gauge (-c) := by
  exact Matrix.inv_eq_right_inv (gauge_cancel c)

noncomputable def short (a z : K) (P : Matrix (Fin 2) (Fin 2) K) := gauge a * P * (gauge z)⁻¹

theorem short_inverse (a z : K) (P : Matrix (Fin 2) (Fin 2) K) (h : P * P⁻¹ = 1) :
    (short a z P)⁻¹ = gauge z * P⁻¹ * (gauge a)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  have hz : (gauge z)⁻¹ * gauge z = 1 := by
    rw [gauge_inverse]
    simpa only [neg_neg] using gauge_cancel (-z)
  unfold short
  rw [← mul_assoc, ← mul_assoc, mul_assoc (gauge a * P), hz, mul_one,
    mul_assoc (gauge a), h, mul_one, gauge_inverse, gauge_cancel]

theorem relative (a b z : K) (P Q : Matrix (Fin 2) (Fin 2) K) (h : P * P⁻¹ = 1) :
    short b z Q * (short a z P)⁻¹ = gauge b * (Q * P⁻¹) * (gauge a)⁻¹ := by
  rw [short_inverse a z P h]
  have hz : (gauge z)⁻¹ * gauge z = 1 := by
    rw [gauge_inverse]
    simpa only [neg_neg] using gauge_cancel (-z)
  unfold short
  rw [← mul_assoc, ← mul_assoc, mul_assoc (gauge b * Q), hz, mul_one, mul_assoc (gauge b) Q]

end Q484.N22Short
