import Q484.Crystal.ExceptionFourSourceUnits
import Q484.Crystal.ExceptionFourMultiplicityNumberField

namespace Q484.Crystal

/-- Combine the common multiplicity multiplier with the source-unit
decomposition. The same multiplier coefficients are used for every source
type; the source units only choose vectors in the span of the original
operator family. -/
theorem exceptionFourSourceFamily
    {E : Type} [Field E] [NumberField E] [Algebra E ℂ]
    {Λ J γ ι U : Type} [Fintype Λ] [Fintype J] [Nonempty J]
    [Fintype ι] [DecidableEq ι] [Fintype U]
    {C V : Λ → Type} [∀ l, Fintype (C l)] [∀ l, Nonempty (C l)]
    [∀ l, AddCommGroup (V l)] [∀ l, Module E (V l)]
    (P : ∀ l, (ι → E) →ₗ[E] V l)
    (v : ∀ l, C l → J → V l) (hv : ∀ l a j, v l a j ∈ LinearMap.range (P l))
    (σ : γ → E ≃+* E) (A : ∀ l, γ → V l →+ V l)
    (hA : ∀ l s (a : E) w, A l s (a • w) = σ s a • A l s w)
    (hP : ∀ l s i, A l s (P l (Pi.single i 1)) = P l (Pi.single i 1))
    (hmin : ∀ l (W : Submodule E (V l)), (∀ a j, v l a j ∈ W) →
      (∀ s w, w ∈ W → A l s w ∈ W) → LinearMap.range (P l) ≤ W)
    (h : ι → ℂ) (T : U → ((ι → ℂ) →L[ℂ] (ι → ℂ)))
    (b : ∀ l, J → ι → ℚ) (f : (Σ l, C l) → U → ℂ)
    (hf : LinearIndependent ℂ f)
    (coord : ∀ l, V l →ₗ[E] E)
    (source : ∀ u, T u h = ∑ z : Σ l, C l, f z u •
      (fun i => ∑ j, algebraMap E ℂ (coord z.1 (v z.1 z.2 j)) * (b z.1 j i : ℂ))) :
    ∃ g : J → ℂ, ∃ H : ∀ l, ι → C l → ℂ,
      g ≠ 0 ∧ (∀ j, IsAlgebraic ℚ (g j)) ∧
      (∀ l, LinearIndependent ℚ (H l)) ∧
      (∀ l i a, IsAlgebraic ℚ (H l i a)) ∧
      (∀ l a, ∃ A' ∈ Submodule.span ℂ (Set.range T),
        A' h = fun i => ∑ j, algebraMap E ℂ (coord l (v l a j)) * (b l j i : ℂ)) ∧
      ∀ l (d : V l →ₗ[E] E) (a : C l),
        (∑ i, d (P l (Pi.single i 1)) • H l i a) =
          ∑ j, d (v l a j) • g j := by
  obtain ⟨g,H,hg,halg,hrest⟩ :=
    exceptionFourMultiplicityNumberField (ι := fun _ : Λ => ι) P v hv σ A hA hP hmin
  refine ⟨g,H,hg,halg,?_,?_,?_,?_⟩
  · exact fun l => hrest l |>.1
  · exact fun l i a => hrest l |>.2.1 i a
  · intro l a
    exact exceptionFourSourceUnits (M := fun _ : Λ => J) h T b
      (fun l j a => algebraMap E ℂ (coord l (v l a j))) f hf source l a
  · exact fun l d a => hrest l |>.2.2 d a

#print axioms exceptionFourSourceFamily
end Q484.Crystal

