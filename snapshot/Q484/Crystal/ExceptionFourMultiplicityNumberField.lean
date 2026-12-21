import Q484.Crystal.ExceptionFourMultiplicityLiftFamily
import Q484.Crystal.ExceptionFourAlgebraicWeights

namespace Q484.Crystal

/-- Simultaneous algebraic multiplicity matrices for all types over the
chosen number field. No auxiliary extension or weights are inputs. -/
theorem exceptionFourMultiplicityNumberField
    {E : Type} [Field E] [NumberField E] [Algebra E ℂ]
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
      (∀ s w, w ∈ W → A l s w ∈ W) → LinearMap.range (P l) ≤ W) :
    ∃ (g : J → ℂ) (H : ∀ l, ι l → C l → ℂ), g ≠ 0 ∧
      (∀ j, IsAlgebraic ℚ (g j)) ∧
      ∀ l, LinearIndependent ℚ (H l) ∧ (∀ i a, IsAlgebraic ℚ (H l i a)) ∧
      ∀ (d : V l →ₗ[E] E) (a : C l),
        (∑ i, d (P l (Pi.single i 1)) • H l i a) = ∑ j, d (v l a j) • g j :=
  exceptionFourMultiplicityLiftFamily P v hv σ A hA hP hmin
    (fun I _ => exceptionFourAlgebraicWeights E I)

#print axioms exceptionFourMultiplicityNumberField
end Q484.Crystal
