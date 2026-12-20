import Q484.Crystal.ExceptionNeroGateSelect
import Q484.Crystal.ExceptionNeroGateFlat

namespace Q484.Crystal
open scoped Classical
variable {L I H Ω : Type} [Field L] [Algebra L ℂ] [Fintype I] [DecidableEq I] [Fintype Ω]
set_option maxHeartbeats 1800000

theorem exceptionNeroGateChosen [Fintype H] (w : ℂ) (hw : w^2 = -3)
    (ℓ : Ω → I → (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (c : Ω → ℂ)
    (d : I → ℕ) (t k : Ω → I → ℕ)
    (ht : ∀ ω i, t ω i ≤ d i) (et : ∀ ω i, Even (t ω i)) (hk : ∀ ω i, k ω i ≤ t ω i)
    (p q : Fin 4 → L × L)
    (hp : neroModeCast p = neroConcreteNormalize (neroConcreteP w))
    (hq : neroModeCast q = neroConcreteNormalize (neroConcreteQ w))
    (G : H → I → NeroSL L) (F₀ : (I → NeroSL L) → L)
    (hc : ∀ x, neroPolarFunction t k ℓ c (fun i => neroGateCast (x i)) = algebraMap L ℂ (F₀ x))
    (Q : MvPolynomial (I × Fin 2 × Fin 2) ℂ)
    (hf : ∀ x, neroPolarFunction t k ℓ c x = MvPolynomial.eval (neroCoordinates x) Q)
    : ∃ (J : Type) (_ : Fintype J) (word : J → Fin (∑ i, 4*d i) → I × Fin 4)
        (Φ : J → (Fin (∑ i, 4*d i) → Fin 2) → L),
      Fintype.card J ≤ Fintype.card H ∧
      (∀ j i, Fintype.card {s // (word j s).1 = i} = 4*d i) ∧
      (∀ j u, Φ j u ≠ 0 → ∀ i, (∑ s, if (word j s).1 = i then
        (if u s = 0 then (1 : ℤ) else -1) else 0) = 0) ∧
      (∀ j a, (fun h => neroGateFlatRead (word j) (Φ j)
          (fun l => neroModeMatrix p q l.2 * (G h l.1).val) a)
        ∈ Submodule.span L (Set.range fun z : ↥(neroGateSpan (fun i => 3*d i) F₀) =>
          fun h => z.val (G h))) ∧
      ∀ P ∈ neroEvenProducts L (fun i => 3*d i),
        (fun h => F₀ (G h) * P (G h)) ∈ Submodule.span L
          (Set.range fun z : J × (Fin (∑ i, 4*d i) → Fin 2) =>
            fun h => neroGateFlatRead (word z.1) (Φ z.1)
              (fun l => neroModeMatrix p q l.2 * (G h l.1).val) z.2) := by
  obtain ⟨J,inst,v,size,mem,_,_,cover⟩ :=
    exceptionNeroGateSelect w hw ℓ c d t k ht et hk p q hp hq G F₀ hc Q hf
  choose word Φ count bal safe col eq using fun j =>
    exceptionNeroGateFlat d p q G F₀ (v j) (mem j)
  refine ⟨J,inst,word,Φ,size,count,bal,safe,?_⟩
  intro P hP
  refine Submodule.span_mono ?_ (cover P hP)
  rintro _ ⟨j,rfl⟩
  exact ⟨(j,col j),(eq j).symm⟩

#print axioms exceptionNeroGateChosen
end Q484.Crystal
