import Q484.Crystal.ExceptionNeroSquareTransfer
import Q484.Crystal.ExceptionNeroSquarePolynomial

namespace Q484.Crystal
open MvPolynomial

theorem exceptionNeroSquareZero {F L : Type} [Field F] [Algebra F ℂ] [Field L]
    (τ : F →+* L) (Γ : Fin 3 × Fin 5 → L)
    (α : Fin 3 → F) (v y : Fin 3 → Fin 2 → F)
    (zero : ∀ δ : ℂ, ∑ i, algebraMap F ℂ (α i) *
      (δ * algebraMap F ℂ (y i 0)) * (δ * algebraMap F ℂ (y i 1)) = 0)
    (t s : L) (hs : s ≠ 0)
    (row₀ : ∀ i, (fiveShears (fun j => Γ (i,j))).mulVec (fun j => τ (v i j)) 0 =
      s * (t * τ (y i 0)))
    (row₁ : ∀ i, (fiveShears (fun j => Γ (i,j))).mulVec (fun j => τ (v i j)) 1 =
      s⁻¹ * (t * τ (y i 1))) :
    eval₂Hom τ Γ (neroSquarePolynomial α v) = 0 := by
  rw [exceptionNeroSquarePolynomialEval]
  simp only [row₀, row₁]
  exact exceptionNeroSquareTransfer τ α y zero t s hs

#print axioms exceptionNeroSquareZero
end Q484.Crystal
