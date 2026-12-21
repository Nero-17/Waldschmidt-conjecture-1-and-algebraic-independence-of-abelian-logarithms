import Q484.Crystal.ExceptionNeroFirstPreserve
import Q484.MixedSlots.PolynomialH

namespace Q484.Crystal.NeroFirstCopy
open Q484.General Q484.MixedSlots MvPolynomial
open scoped Classical
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem firstInside {I J Y E : Type} [Fintype J] [Field E] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    (B C : I × Fin 4 → M₂) (inv : ∀ l, B l * C l = 1)
    (K₀ : Matrix (Fin d) (Fin d) (MvPolynomial Y E))
    (e₀ : (Fin k → Fin d) → E) (σ : E →+* ℂ)
    (start : ∀ t, ¬ selected w first e t → e₀ t = 0)
    (c : ℂ) (D : Label I J → M₂)
    (shape : ∀ z, ∃ P : Label I J → M₂,
      K₀.map (eval₂Hom σ z) = receiveMatrix e 1 P) :
    ∀ z, slotPolynomialSample k K₀ e₀ σ (receiveMatrix e c D) z ∈
      LinearMap.range (firstA w first B e) := by
  intro z
  obtain ⟨P,hP⟩ := shape z
  have hy (t) (ht : ¬ selected w first e t) : (σ ∘ e₀) t = 0 := by
    simp only [Function.comp_apply, start t ht, map_zero]
  have hs := receive_preserve w first e 1 P (σ ∘ e₀) hy
  have ht := receive_preserve w first e c D _ hs
  change (tensorMatrix k (receiveMatrix e c D * K₀.map (eval₂Hom σ z))).mulVec (σ ∘ e₀) ∈ _
  rw [hP, tensorMatrix_mul, ← Matrix.mulVec_mulVec]
  exact (firstA_range_of_inverse w first B e C inv _).mpr ht

#print axioms firstInside
end Q484.Crystal.NeroFirstCopy
