import Q484.Crystal.ExceptionNeroGateAugment
import Q484.Crystal.ExceptionNeroGateInject
import Q484.Crystal.ExceptionNeroGateAmbientShift

namespace Q484.Crystal
open scoped Classical
variable {L I H Ω : Type} [Field L] [Algebra L ℂ] [Fintype I] [DecidableEq I] [Fintype Ω]
set_option maxHeartbeats 1800000

theorem exceptionNeroGateSeparate (w : ℂ) (hw : w^2 = -3)
    (ℓ : Ω → I → (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (c : Ω → ℂ)
    (d : I → ℕ) (t k : Ω → I → ℕ)
    (ht : ∀ ω i, t ω i ≤ d i) (et : ∀ ω i, Even (t ω i)) (hk : ∀ ω i, k ω i ≤ t ω i)
    (p q : Fin 4 → L × L)
    (hp : neroModeCast p = neroConcreteNormalize (neroConcreteP w))
    (hq : neroModeCast q = neroConcreteNormalize (neroConcreteQ w))
    (F₀ : (I → NeroSL L) → L)
    (hc : ∀ x, neroPolarFunction t k ℓ c (fun i => neroGateCast (x i)) = algebraMap L ℂ (F₀ x))
    (Q : MvPolynomial (I × Fin 2 × Fin 2) ℂ)
    (hf : ∀ x, neroPolarFunction t k ℓ c x = MvPolynomial.eval (neroCoordinates x) Q)
    : ∃ (H : Type) (_ : Fintype H) (G : H → I → NeroSL L),
      (∀ f ∈ neroGateAmbient L I (∑ i,4*d i), (∀ h, f (G h) = 0) → f = 0) ∧
      neroGateSpan (fun i => 3*d i) F₀ ≤ neroGateAmbient L I (∑ i,4*d i) := by
  let A := neroGateAmbient L I (∑ i,4*d i)
  letI : FiniteDimensional L A := exceptionNeroGateAmbientFinite L I _
  obtain ⟨D,fd,G,sep⟩ := exceptionNeroGateInject A
  refine ⟨D,fd,G,sep,exceptionNeroGateAmbient_le _ _ _ ?_⟩
  intro P hP
  apply exceptionNeroGateAugment A G sep
  intro X fx Y
  apply exceptionNeroGateRestrict A Y (fun h => (F₀ * P) (Y h))
  refine Submodule.span_mono ?_
    (exceptionNeroGateFamily w hw ℓ c d t k ht et hk p q hp hq Y F₀ hc Q hf P hP)
  intro f hf'
  obtain ⟨word,Φ,_,_,_,a,eq⟩ := exceptionNeroGateFlat d p q Y F₀ f hf'
  exact ⟨⟨_,exceptionNeroGateAmbient word Φ (neroModeMatrix p q) a⟩,eq.symm⟩
#print axioms exceptionNeroGateSeparate
end Q484.Crystal
