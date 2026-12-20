import Mathlib
namespace Q484.Main
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
theorem shift_minor_unit_row (A : Matrix I I K) (h : A.det ≠ 0) (i j : I) :
    ∑ k, (A.det⁻¹ * A.adjugate i k) * A k j = if i = j then 1 else 0 := by
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h, one_mul, Matrix.one_apply]
theorem shift_minor_evaluation (A : Matrix I I K) (h : A.det ≠ 0) (v : I → K) (i : I) :
    ∑ k, (A.det⁻¹ * A.adjugate i k) * (∑ j, A k j * v j) = v i := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  simp [shift_minor_unit_row A h]
end Q484.Main
#print axioms Q484.Main.shift_minor_evaluation
