import Mathlib

namespace Q484.JointCrystal

theorem entry75DiscMatrix {F : Type*} [Field F] (a : ℤ) (d : ℕ)
    (A : Matrix (Fin 2) (Fin 2) F) (ht : A.trace = (a:F)) (hd : A.det = (d:F)) :
    A^2 - (a:F) • A + (d:F) • (1 : Matrix (Fin 2) (Fin 2) F) = 0 := by
  rw [← ht, ← hd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.det_fin_two, Matrix.one_apply] <;> ring

#print axioms entry75DiscMatrix
end Q484.JointCrystal
