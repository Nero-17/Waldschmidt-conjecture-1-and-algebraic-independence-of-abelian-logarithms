import Q484.Crystal.ExceptionNeroFirstComplex

namespace Q484.Crystal.NeroFirstCopy
open Classical Q484.Tensor Q484.Readout Q484.MixedSlots MvPolynomial
noncomputable section

variable {I J E θ : Type} [Fintype J] [Field E] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    (Ψ : J → (Fin k → Fin 2) → ℚ)

def firstComplexRow (i : Fin k → Fin d) : ℚ :=
  ∑ j, ∑ a, if i = e ∘ address w first j a then Ψ j a else 0

theorem firstComplexRow_apply (y : (Fin k → Fin d) → ℂ) :
    continuousRationalFunctional ℂ (firstComplexRow w first e Ψ) y =
      readWords w first e (fun j a => (Ψ j a : ℂ)) y := by
  change (∑ i, (firstComplexRow w first e Ψ i : ℂ) * y i) = _
  simp only [firstComplexRow, Rat.cast_sum, Finset.sum_mul, readWords]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (e ∘ address w first j a)]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem firstComplexRead
    (K₀ : Matrix (Fin d) (Fin d) (MvPolynomial θ E)) (y : (Fin k → Fin d) → E)
    (Φ : J → (Fin k → Fin 2) → E) (σ : E →+* ℂ)
    (c : ℂ) (G : Label I J → Matrix (Fin 2) (Fin 2) ℂ) (β : ℂ)
    (norm : ∀ j b, (∑ a, (Ψ j a : ℂ) * wordTensor w first G j a b) = β * σ (Φ j b)) :
    ∀ z, continuousRationalFunctional ℂ (firstComplexRow w first e Ψ)
      (slotPolynomialSample k K₀ y σ (receiveMatrix e c G) z) =
      β * eval₂Hom σ z (firstComplexPoly w first e K₀ y Φ) := by
  intro z
  rw [firstComplexRow_apply, firstComplexEval]
  let v := (tensorMatrix k (K₀.map (eval₂Hom σ z))).mulVec (σ ∘ y)
  have sample : slotPolynomialSample k K₀ y σ (receiveMatrix e c G) z =
      (tensorMatrix k (receiveMatrix e c G)).mulVec v := by
    change (tensorMatrix k (receiveMatrix e c G * K₀.map (eval₂Hom σ z))).mulVec (σ ∘ y) = _
    rw [tensorMatrix_mul, ← Matrix.mulVec_mulVec]
  rw [sample]
  unfold readWords
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [receive_word w first e c G v j]
  change (∑ a, (Ψ j a : ℂ) * (∑ b, wordTensor w first G j a b *
    v (e ∘ address w first j b))) =
    β * ∑ b, σ (Φ j b) * v (e ∘ address w first j b)
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, norm]

#print axioms firstComplexRead
end
end Q484.Crystal.NeroFirstCopy
