import Q484.Crystal.ExceptionNeroGateFamily

namespace Q484.Crystal
open scoped Classical
variable {L I H Ω : Type} [Field L] [Algebra L ℂ] [Fintype I] [DecidableEq I] [Fintype Ω]
set_option maxHeartbeats 1800000

theorem exceptionNeroGateSelect [Fintype H] (w : ℂ) (hw : w^2 = -3)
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
    : ∃ (J : Type) (_ : Fintype J) (v : J → H → L),
      Fintype.card J ≤ Fintype.card H ∧
      (∀ j, v j ∈ neroGateFamily d p q G F₀) ∧ LinearIndependent L v ∧
      Submodule.span L (Set.range v) = Submodule.span L (neroGateFamily d p q G F₀) ∧
      ∀ P ∈ neroEvenProducts L (fun i => 3*d i),
        (fun j => F₀ (G j) * P (G j)) ∈ Submodule.span L (Set.range v) := by
  let V := neroGateFamily d p q G F₀
  let read : ↥V → H → L := fun z => z.val
  obtain ⟨J,a,_,hs,hi⟩ := exists_linearIndependent' L read
  letI : Finite J := hi.finite
  letI := Fintype.ofFinite J
  have he : Submodule.span L (Set.range (read ∘ a)) = Submodule.span L V := by
    rw [hs]
    apply congrArg (Submodule.span L)
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact z.property
    · intro hy
      exact ⟨⟨y,hy⟩,rfl⟩
  refine ⟨J,inferInstance,read ∘ a,?_,fun j => (a j).property,hi,he,?_⟩
  · simpa only [Module.finrank_pi] using hi.fintype_card_le_finrank
  intro P hP
  rw [he]
  exact exceptionNeroGateFamily w hw ℓ c d t k ht et hk p q hp hq G F₀ hc Q hf P hP

#print axioms exceptionNeroGateSelect
end Q484.Crystal

