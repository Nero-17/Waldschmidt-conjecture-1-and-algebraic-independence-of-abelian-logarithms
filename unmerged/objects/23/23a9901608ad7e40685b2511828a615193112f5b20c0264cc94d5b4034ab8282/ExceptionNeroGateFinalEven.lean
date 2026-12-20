import Q484.Crystal.ExceptionNeroGateGlobal
import Q484.Crystal.ExceptionNeroGateDoubleSafe
import Q484.Crystal.ExceptionNeroGateReadEven
import Q484.Crystal.ExceptionNeroGateModeCast
namespace Q484.Crystal.NeroFirstCopy
open scoped Classical
open Finset
variable {L I Ω : Type} [Field L] [CharZero L] [Algebra L ℂ] [Fintype I] [DecidableEq I] [Fintype Ω]
set_option maxHeartbeats 1800000

theorem gateFinalEven (bar : L ≃+* L) (hb : ∀ x, bar (bar x) = x)
    (w₀ : L) (hw : w₀^2 = -3) (hbar : bar w₀ = -w₀)
    (ℓ : Ω → I → (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (c : Ω → ℂ)
    (d : I → ℕ) (t k : Ω → I → ℕ)
    (ht : ∀ ω i, t ω i ≤ d i) (et : ∀ ω i, Even (t ω i)) (hk : ∀ ω i, k ω i ≤ t ω i)
    (F₀ : (I → NeroSL L) → L)
    (fixed : ∀ g, bar (F₀ (fun i => neroMateSL bar (g i))) = F₀ g)
    (hc : ∀ x, neroPolarFunction t k ℓ c (fun i => neroGateCast (x i)) = algebraMap L ℂ (F₀ x))
    (Q : MvPolynomial (I × Fin 2 × Fin 2) ℂ)
    (hf : ∀ x, neroPolarFunction t k ℓ c x = MvPolynomial.eval (neroCoordinates x) Q) :
    let n := ∑ i, 4*d i
    let B := neroModeMatrix (neroConcreteNormalize (neroConcreteP w₀))
      (neroConcreteNormalize (neroConcreteQ w₀))
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (word : J → Fin n → I × Fin 4)
      (Φ : J → (Fin n → Fin 2) → L),
      let w := doubleWord word
      let Ψ := doubleRow w₀ Φ (fun j => neroFlatMate bar (Φ j))
      (∀ j i, Fintype.card {s // (w j s).1 = i} = 4*d i) ∧
      (∀ j u, Ψ j u ≠ 0 → ∀ i,
        ((univ.filter fun t => (w j t).1 = i).filter fun t => u t = 0).card =
        ((univ.filter fun t => (w j t).1 = i).filter fun t => u t = 1).card) ∧
      ∃ (D : Type) (_ : Fintype D) (V : D → (Bool × J) × (Fin n → Fin 2) → L),
        (∃ j, gateRead w Ψ B (V j) = F₀) ∧
        (∀ j, ∃ P ∈ neroEvenProducts L (fun i => 3*d i), gateRead w Ψ B (V j) = F₀ * P) ∧
        ∀ W : Submodule L ((Bool × J) × (Fin n → Fin 2) → L), (∀ j, V j ∈ W) →
          (∀ g : I → NeroSL L, ∀ x, x ∈ W → firstAct w (fun i => (g i).val) x ∈ W) →
          ∀ i, Pi.single i 1 ∈ W := by
  intro n B
  have hc₀ : algebraMap L ℂ w₀ ^ 2 = -3 := by rw [← map_pow,hw,map_neg,map_ofNat]
  obtain ⟨J,fj,word,Φ,count,bal,safe,cover⟩ :=
    exceptionNeroGateGlobal _ hc₀ ℓ c d t k ht et hk _ _
      (exceptionNeroGateCastP w₀) (exceptionNeroGateCastQ w₀) F₀ hc Q hf
  letI : DecidableEq J := Classical.typeDecidableEq J
  refine ⟨J,fj,inferInstance,word,Φ,fun j i => count j.2 i,?_,?_⟩
  · apply doubleBalance
    · exact fun j u hu i => exceptionNeroGateBalancedCard _ _ _ (bal j u hu i)
    · intro j u hu i
      exact exceptionNeroGateBalancedCard _ _ _
        (exceptionNeroFlatMateBal (word j) bar (Φ j) (bal j) u hu i)
  · obtain ⟨h₁,h₂⟩ := gateDoubleSafe word Φ bar hb w₀ hw hbar
      (fun i => 3*d i) F₀ fixed bal safe cover
    exact gateRead_cols_even _ _ B (fun i => 3*d i) F₀ h₁ h₂
#print axioms gateFinalEven
end Q484.Crystal.NeroFirstCopy
