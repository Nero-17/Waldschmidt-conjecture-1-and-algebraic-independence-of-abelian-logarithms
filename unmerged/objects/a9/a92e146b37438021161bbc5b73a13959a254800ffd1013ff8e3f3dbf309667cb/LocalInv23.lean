import Q484.Mixed.ClosureField
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

namespace Q484.Crystal.NeroFirstCopy

theorem localInv23 {K : Type*} [Field K] (S : Subfield K)
    (M : Matrix (Fin 2) (Fin 2) K) (hM : ∀ i j, M i j ∈ S)
    (hdet : M.det = 1) : ∀ i j, M⁻¹ i j ∈ S := by
  intro i j
  rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact hM 1 1
  · exact S.neg_mem (hM 0 1)
  · exact S.neg_mem (hM 1 0)
  · exact hM 0 0

#print axioms localInv23

end Q484.Crystal.NeroFirstCopy
