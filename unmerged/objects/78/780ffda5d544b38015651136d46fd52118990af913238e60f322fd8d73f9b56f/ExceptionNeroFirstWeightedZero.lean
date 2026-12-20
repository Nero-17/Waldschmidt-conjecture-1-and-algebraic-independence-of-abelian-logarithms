import Q484.Crystal.ExceptionNeroReadZero

namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
open scoped Classical

theorem firstWeightedZero {I J H L E K : Type} [Field L] [Infinite L] [Field E] [Field K]
    [Fintype I] [Fintype J] [Fintype H] {k : ℕ}
    (w : J → Fin k → I × Fin 4) (Φ : J → (Fin k → Fin 2) → L)
    (B : Fin 4 → Matrix (Fin 2) (Fin 2) L) (V : H → J × (Fin k → Fin 2) → L)
    (M : I → ℕ) (F₀ : (I → NeroSL L) → L)
    (hv : ∀ j, ∃ P ∈ neroEvenProducts L M, gateRead w Φ B (V j) = F₀ * P)
    (Q : MvPolynomial (I × Fin 2 × Fin 2) L)
    (hQ : ∀ g, F₀ g = eval (neroEvenCoordinates g) Q)
    (σ : L →+* E) (τ : E →+* K) (X : I → NeroSL K)
    (hz : eval₂Hom (τ.comp σ) (neroEvenCoordinates X) Q = 0)
    (β : H → E) (u : J × (Fin k → Fin 2) → E)
    (hu : ∀ i, u i = ∑ r, σ (V r i) * β r)
    (Ψ : J → (Fin k → Fin 2) → E) (hΨ : ∀ j a, Ψ j a = σ (Φ j a)) :
    (∑ j, ∑ t, τ (Ψ j t) * (localTensor w
      (fun l => (B l.2).map (τ.comp σ) * (X l.1).val) j).mulVec
      (fun b => τ (u (j,b))) t) = 0 := by
  let T := gateRead w (fun j t => (τ.comp σ) (Φ j t)) (fun a => (B a).map (τ.comp σ))
  let v := fun r i => (τ.comp σ) (V r i)
  have zero (r : H) : T (v r) X = 0 := by
    obtain ⟨P,hP,eq⟩ := hv r
    exact gateReadZero w Φ B (V r) M F₀ P hP eq Q hQ (τ.comp σ) X hz
  have sum : (fun i => τ (u i)) = ∑ r, τ (β r) • v r := by
    funext i
    rw [hu,map_sum]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,RingHom.comp_apply,map_mul]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  simp only [hΨ]
  change T (fun i => τ (u i)) X = 0
  rw [sum,map_sum,Finset.sum_apply]
  exact Finset.sum_eq_zero fun r _ => by rw [map_smul,Pi.smul_apply,zero,smul_zero]
#print axioms firstWeightedZero
end Q484.Crystal.NeroFirstCopy
