import Q484.Crystal.ExceptionNeroFixedUniqueClosure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Q484.Crystal.NeroFirstCopy

theorem localModel23 {L D K I : Type*} [Field L] [Field D] [NormedField K]
    (σ : L →+* K) (d : D →+* K) (hd : ∀ x, d x ∈ fixedUniqueClosure σ)
    (M : I → Matrix (Fin 2) (Fin 2) D) (hM : ∀ a, (M a).det = 1)
    (V : I → Matrix (Fin 2) (Fin 2) K) (hV : ∀ a, V a = (M a).map d) :
    (∀ a, (V a).det = 1) ∧ (∀ a i j, V a i j ∈ fixedUniqueClosure σ) := by
  constructor
  · intro a
    rw [hV a, Matrix.det_fin_two]
    have h := congrArg d (hM a)
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, map_one] at h
    exact h
  · intro a i j
    rw [hV a]
    exact hd (M a i j)

#print axioms localModel23

end Q484.Crystal.NeroFirstCopy
