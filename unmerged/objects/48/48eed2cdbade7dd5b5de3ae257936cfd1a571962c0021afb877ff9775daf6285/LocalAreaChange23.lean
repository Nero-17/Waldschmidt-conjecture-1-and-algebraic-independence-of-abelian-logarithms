import Q484.Crystal.ExceptionNeroFixedUniqueClosure
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Q484.Crystal

theorem localAreaChange23 {F K H C E : Type*} [Field F] [NormedField K]
    [AddCommGroup H] [Module K H] [AddCommGroup C] [Module K C]
    [AddCommGroup E] [Module K E] (σ : F →+* K)
    (cm : H ≃ₗ[K] C) (x : H ≃ₗ[K] E) (comparison : E ≃ₗ[K] C)
    (w : Module.Basis (Fin 2) K C) (b : Module.Basis (Fin 2) K E)
    (v : Fin 2 → H) (comm : ∀ z, comparison (x z) = cm z)
    (href : ∀ j i, w.repr (cm (v j)) i ∈ NeroFirstCopy.fixedUniqueClosure σ)
    (hU : ∀ r c, LinearMap.toMatrix w b comparison.symm.toLinearMap r c ∈
      NeroFirstCopy.fixedUniqueClosure σ) :
    ∀ j i, b.repr (x (v j)) i ∈ NeroFirstCopy.fixedUniqueClosure σ := by
  intro j i
  have eq : x (v j) = comparison.symm (cm (v j)) := by
    rw [← comm, comparison.symm_apply_apply]
  have h := congrFun (LinearMap.toMatrix_mulVec_repr w b comparison.symm.toLinearMap
    (cm (v j))) i
  change _ = b.repr (comparison.symm (cm (v j))) i at h
  rw [eq, ← h, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact (NeroFirstCopy.fixedUniqueClosure σ).add_mem
    ((NeroFirstCopy.fixedUniqueClosure σ).mul_mem (hU i 0) (href j 0))
    ((NeroFirstCopy.fixedUniqueClosure σ).mul_mem (hU i 1) (href j 1))

#print axioms localAreaChange23
end Q484.Crystal
