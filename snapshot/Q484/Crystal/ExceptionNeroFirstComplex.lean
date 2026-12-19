import Q484.Crystal.ExceptionNeroFirstRead
import Q484.MixedSlots.PolynomialH
import Q484.Readout.Continuous

namespace Q484.Crystal.NeroFirstCopy
open Classical Q484.Tensor Q484.Readout MvPolynomial
noncomputable section

variable {I J E θ : Type} [Fintype J] [Field E] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    (K₀ : Matrix (Fin d) (Fin d) (MvPolynomial θ E)) (y : (Fin k → Fin d) → E)
    (Φ : J → (Fin k → Fin 2) → E)

def firstComplexPoly : MvPolynomial θ E :=
  ∑ j, ∑ a, C (Φ j a) *
    (tensorMatrix k K₀).mulVec (fun i => C (y i)) (e ∘ address w first j a)

theorem firstComplexEval {K : Type} [Field K] (τ : E →+* K) (z : θ → K) :
    eval₂Hom τ z (firstComplexPoly w first e K₀ y Φ) =
      readWords w first e (fun j a => τ (Φ j a))
        ((tensorMatrix k (K₀.map (eval₂Hom τ z))).mulVec (τ ∘ y)) := by
  simp only [firstComplexPoly, readWords, Matrix.mulVec, dotProduct, tensorMatrix,
    Matrix.of_apply, map_sum, map_mul, map_prod, eval₂Hom_C, Matrix.map_apply,
    Function.comp_apply]

#print axioms firstComplexEval
end
end Q484.Crystal.NeroFirstCopy
