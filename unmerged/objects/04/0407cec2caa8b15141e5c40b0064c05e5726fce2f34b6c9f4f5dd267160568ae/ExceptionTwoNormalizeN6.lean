import Mathlib

namespace Q484.Crystal

/-- Normalize the swap coefficient independently of the leading entry of B. -/
theorem exceptionTwoNormalizeN6 {K : Type} [Field K]
    (B C T : Matrix (Fin 2) (Fin 2) K) (a c z w : K)
    (hd : B.det = 1) (ha : a ≠ 0) (hc : c = a ^ 2)
    (hC : B * C = !![z,0;0,w] * B)
    (hT : B * T = !![0,c;-c⁻¹,0] * B) :
    let X := !![a⁻¹,0;0,a] * B
    X.det = 1 ∧ X * C = !![z,0;0,w] * X ∧ X * T = !![0,1;-1,0] * X := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_mul, hd, mul_one, Matrix.det_fin_two]
    simp [ha]
  · rw [Matrix.mul_assoc, hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · rw [Matrix.mul_assoc, hT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring

#print axioms exceptionTwoNormalizeN6
end Q484.Crystal
