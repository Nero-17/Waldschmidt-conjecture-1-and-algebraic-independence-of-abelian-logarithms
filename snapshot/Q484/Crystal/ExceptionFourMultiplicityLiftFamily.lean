import Q484.Crystal.ExceptionFourMultiplicityLiftResult

namespace Q484.Crystal
open Module

/-- All types use the very same multiplier coefficients. The remaining
parameters form a disjoint union of the right-coordinate kernel bases. -/
theorem exceptionFourMultiplicityLiftFamily
    {E : Type} [Field E] [CharZero E] [Algebra E ℂ] [Algebra.IsAlgebraic ℚ E]
    {Λ J γ : Type} [Fintype Λ] [Fintype J] [Nonempty J]
    {ι C V : Λ → Type} [∀ l, Fintype (ι l)] [∀ l, DecidableEq (ι l)]
    [∀ l, Fintype (C l)] [∀ l, Nonempty (C l)]
    [∀ l, AddCommGroup (V l)] [∀ l, Module E (V l)]
    (P : ∀ l, (ι l → E) →ₗ[E] V l)
    (v : ∀ l, C l → J → V l) (hv : ∀ l a j, v l a j ∈ LinearMap.range (P l))
    (σ : γ → E ≃+* E) (A : ∀ l, γ → V l →+ V l)
    (hA : ∀ l s (a : E) w, A l s (a • w) = σ s a • A l s w)
    (hP : ∀ l s i, A l s (P l (Pi.single i 1)) = P l (Pi.single i 1))
    (hmin : ∀ l (W : Submodule E (V l)), (∀ a j, v l a j ∈ W) →
      (∀ s w, w ∈ W → A l s w ∈ W) → LinearMap.range (P l) ≤ W)
    (weights : ∀ (I : Type) [Fintype I], ∃ c : I → ℂ, LinearIndependent E c ∧
      ∀ z, IsAlgebraic ℚ (c z)) :
    ∃ (g : J → ℂ) (H : ∀ l, ι l → C l → ℂ), g ≠ 0 ∧
      (∀ j, IsAlgebraic ℚ (g j)) ∧
      ∀ l, LinearIndependent ℚ (H l) ∧ (∀ i a, IsAlgebraic ℚ (H l i a)) ∧
      ∀ (d : V l →ₗ[E] E) (a : C l),
        (∑ i, d (P l (Pi.single i 1)) • H l i a) = ∑ j, d (v l a j) • g j := by
  classical
  let T := Σ l, C l × Fin (finrank E (LinearMap.ker (P l)))
  obtain ⟨c,hc,ha⟩ := weights (J ⊕ T)
  let slot (l : Λ) : C l × Fin (finrank E (LinearMap.ker (P l))) ↪ T :=
    ⟨fun z => ⟨l,z⟩, fun _ _ e => by cases e; rfl⟩
  have each (l : Λ) := exceptionFourMultiplicityLiftResult (P l) (v l) (hv l)
    (slot l) c hc ha σ (A l) (hA l) (hP l) (hmin l)
  choose H hH using each
  refine ⟨fun j => c (.inl j), H, ?_, fun j => ha (.inl j), hH⟩
  intro eq
  let j := Classical.arbitrary J
  exact hc.ne_zero (.inl j) (congrFun eq j)

#print axioms exceptionFourMultiplicityLiftFamily
end Q484.Crystal
