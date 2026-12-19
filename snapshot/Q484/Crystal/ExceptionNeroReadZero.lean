import Q484.Crystal.ExceptionNeroReadPoly
import Q484.Crystal.ExceptionNeroGateTransfer
import Q484.Crystal.ExceptionNeroEvenPoly

namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial

theorem gateReadZero {I J L K : Type} [Field L] [Infinite L] [Field K]
    [Fintype I] [Fintype J] {k : ℕ}
    (w : J → Fin k → I × Fin 4) (Φ : J → (Fin k → Fin 2) → L)
    (B : Fin 4 → Matrix (Fin 2) (Fin 2) L) (V : J × (Fin k → Fin 2) → L)
    (M : I → ℕ) (F₀ P : (I → NeroSL L) → L) (hP : P ∈ neroEvenProducts L M)
    (hV : gateRead w Φ B V = F₀ * P)
    (Q : MvPolynomial (I × Fin 2 × Fin 2) L)
    (hQ : ∀ g, F₀ g = eval (neroEvenCoordinates g) Q)
    (τ : L →+* K) (X : I → NeroSL K) (hz : eval₂Hom τ (neroEvenCoordinates X) Q = 0) :
    (∑ j, ∑ a, τ (Φ j a) * (localTensor w
      (fun l => (B l.2).map τ * (X l.1).val) j).mulVec (fun b => τ (V (j,b))) a) = 0 := by
  obtain ⟨R,hR⟩ := exceptionNeroEvenPoly M P hP
  have eq (g : I → NeroSL L) :
      eval (neroEvenCoordinates g) (gateReadPoly w Φ B V) =
      eval (neroEvenCoordinates g) (Q * R) := by
    have h : eval (neroEvenCoordinates g) (gateReadPoly w Φ B V) = gateRead w Φ B V g :=
      gateReadPoly_sl w Φ B V g
    rw [h,hV,Pi.mul_apply,hQ g,hR g,map_mul]
  have h : eval₂Hom τ (neroEvenCoordinates X) (gateReadPoly w Φ B V) =
      eval₂Hom τ (neroEvenCoordinates X) (Q * R) :=
    exceptionNeroGateTransfer τ _ _ eq X
  rw [map_mul,hz,zero_mul] at h
  exact (gateReadPoly_eval w Φ B V τ (fun i => (X i).val)).symm.trans h

#print axioms gateReadZero
end Q484.Crystal.NeroFirstCopy
