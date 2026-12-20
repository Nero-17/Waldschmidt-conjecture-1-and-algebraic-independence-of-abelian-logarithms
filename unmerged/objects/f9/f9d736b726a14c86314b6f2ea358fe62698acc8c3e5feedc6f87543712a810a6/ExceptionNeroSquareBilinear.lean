import Q484.Crystal.ExceptionNeroSquareDescent
namespace Q484.Crystal
open Matrix

theorem exceptionNeroSquareBilinear (P U : Matrix (Fin 2) (Fin 2) ℂ)
    (b : Matrix (Fin 2) (Fin 2) ℚ)
    (hb : ∀ i j, (b i j : ℂ) = P.det^2 *
      (P⁻¹ 0 i * P⁻¹ 1 j + P⁻¹ 1 i * P⁻¹ 0 j))
    (a b' τ : ℂ) (hp : P.det ≠ 0) (hu : U = P * !![a,0;0,b']) (ht : U.det = τ)
    (v : Fin 2 → ℂ) :
    (∑ i, ∑ j, (b i j : ℂ) * (U.mulVec v i * U.mulVec v j)) =
      (2*P.det*τ)*(v 0 * v 1) := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i _ => v i
  have col (i : Fin 2) : (U * X) i 0 = U.mulVec v i := rfl
  have h := exceptionNeroSquareRead P U X X a b' τ hp hu ht 0 0
  have e (i : Fin 2) : (P⁻¹ * (U * X)) i 0 =
      P⁻¹ i 0 * U.mulVec v 0 + P⁻¹ i 1 * U.mulVec v 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, col, col]
  simp only [e, X, Matrix.of_apply] at h
  simp only [Fin.sum_univ_two, hb]
  linear_combination h

#print axioms exceptionNeroSquareBilinear
end Q484.Crystal
