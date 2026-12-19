import Mathlib
namespace Q484.Katz
open Matrix
theorem jinCommonCorrection26 {F I J K R : Type*} [Ring R]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (C : Matrix J J R) (P : F → Matrix I J R) (Q : F → Matrix J I R)
    (hPQ : ∀ v, P v * Q v = 1)
    (D : Bool → F → Matrix K I R) (L Dstar : F → Matrix K I R) :
    ∀ v, (L v - Dstar v) + D true v * (1 - P v * C * Q v) =
      (L v - Dstar v) + D true v * P v * (1 - C) * Q v := by
  intro v
  have h : (1 : Matrix I I R) - P v * C * Q v = P v * (1 - C) * Q v := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hPQ v]
  rw [h]
  simp only [Matrix.mul_assoc]
#print axioms jinCommonCorrection26
end Q484.Katz
