import Q484.Crystal.ExceptionNeroSquareZero

namespace Q484.Crystal
open MvPolynomial

theorem exceptionNeroSquareRows {F L : Type} [Field F] [Algebra F ℂ] [Field L]
    (τ : F →+* L) (Γ : Fin 3 × Fin 5 → L)
    (α : Fin 3 → F) (A G : Fin 3 → Matrix (Fin 2) (Fin 2) F)
    (X : Matrix (Fin 2) (Fin 2) L) (y : Fin 2 → F)
    (zero : ∀ δ : ℂ, ∑ i, algebraMap F ℂ (α i) *
      (δ * algebraMap F ℂ ((G i).mulVec y 0)) *
      (δ * algebraMap F ℂ ((G i).mulVec y 1)) = 0)
    (t s : L) (hs : s ≠ 0) (col : ∀ j, X j 0 = t * τ (y j))
    (compare : ∀ i, fiveShears (fun j => Γ (i,j)) * τ.mapMatrix (A i) =
      !![s,0;0,s⁻¹] * τ.mapMatrix (G i) * X) :
    eval₂Hom τ Γ (neroSquarePolynomial α (fun i j => A i j 0)) = 0 := by
  have row (i : Fin 3) (r : Fin 2) :
      (fiveShears (fun j => Γ (i,j))).mulVec (fun j => τ (A i j 0)) r =
        (!![s,0;0,s⁻¹] * (τ.mapMatrix (G i) * X)) r 0 := by
    rw [← Matrix.mul_assoc, ← compare]
    rfl
  have right (i : Fin 3) (r : Fin 2) :
      (τ.mapMatrix (G i) * X) r 0 = t * τ ((G i).mulVec y r) := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, col]
    <;> ring
  refine exceptionNeroSquareZero τ Γ α (fun i j => A i j 0)
    (fun i => (G i).mulVec y) zero t s hs ?_ ?_
  · intro i
    rw [row, Matrix.mul_apply, Fin.sum_univ_two, right, right]
    simp
  · intro i
    rw [row, Matrix.mul_apply, Fin.sum_univ_two, right, right]
    simp

#print axioms exceptionNeroSquareRows
end Q484.Crystal
