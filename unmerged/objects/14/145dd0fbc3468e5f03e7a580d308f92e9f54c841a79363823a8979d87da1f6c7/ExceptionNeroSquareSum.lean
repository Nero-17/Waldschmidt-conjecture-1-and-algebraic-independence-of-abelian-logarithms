import Q484.Crystal.ExceptionNeroSquareFunctional
namespace Q484.Crystal
open Q484.Readout Matrix

theorem exceptionNeroSquareSum {d : ℕ} (R : Matrix (Fin 2) (Fin d) ℚ)
    (b : Matrix (Fin 2) (Fin 2) ℚ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (W : Fin 3 → Matrix (Fin d) (Fin 2) ℂ)
    (hw : ∀ a, R.map (Rat.castHom ℂ) * W a = U)
    (β : ℂ) (read : ∀ v : Fin 2 → ℂ, ∑ i, ∑ j, (b i j : ℂ) *
      (U.mulVec v i * U.mulVec v j) = β * (v 0 * v 1))
    (α : Fin 3 → ℂ) (v : Fin 3 → Fin 2 → ℂ) :
    continuousRationalFunctional ℂ (neroSquareFunctional R b)
      (fun w => ∑ a, α a * ((W a).mulVec (v a) (w 0) * (W a).mulVec (v a) (w 1))) =
      β * ∑ a, α a * (v a 0 * v a 1) := by
  have eq : (fun w : Fin 2 → Fin d => ∑ a, α a *
      ((W a).mulVec (v a) (w 0) * (W a).mulVec (v a) (w 1))) =
      ∑ a, α a • (fun w : Fin 2 → Fin d =>
        (W a).mulVec (v a) (w 0) * (W a).mulVec (v a) (w 1)) := by
    funext w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [eq, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, smul_eq_mul, exceptionNeroSquareFunctional]
  simp only [Matrix.mulVec_mulVec,hw,read]
  ring

#print axioms exceptionNeroSquareSum
end Q484.Crystal
