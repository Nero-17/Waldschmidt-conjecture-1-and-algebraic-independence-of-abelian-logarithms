import Q484.Crystal.ExceptionNeroPeriodRows

namespace Q484.Crystal
open Q484.General

theorem exceptionNeroAlgebraicPullback {κ : Type} [Fintype κ] [DecidableEq κ]
    {k : ℕ} (A B : Matrix κ κ ℂ) (v h : (Fin k → κ) → ℂ)
    (sample : h = (tensorMatrix k B).mulVec v)
    (coeff : ∀ i j, IsAlgebraic ℚ ((A * B) i j))
    (alg : ∀ i, IsAlgebraic ℚ (v i)) :
    ∀ i, IsAlgebraic ℚ ((tensorMatrix k A).mulVec h i) := by
  rw [sample, Matrix.mulVec_mulVec, ← tensorMatrix_mul]
  intro i
  apply mem_algebraicClosure_iff.mp
  simp only [Matrix.mulVec, dotProduct, tensorMatrix, Matrix.of_apply]
  apply (algebraicClosure ℚ ℂ).sum_mem
  intro j _
  apply (algebraicClosure ℚ ℂ).mul_mem _ (mem_algebraicClosure_iff.mpr (alg j))
  apply (algebraicClosure ℚ ℂ).prod_mem
  intro t _
  exact mem_algebraicClosure_iff.mpr (coeff (i t) (j t))

#print axioms exceptionNeroAlgebraicPullback
end Q484.Crystal
