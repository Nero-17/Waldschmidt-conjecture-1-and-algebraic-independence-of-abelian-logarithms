import Q484.HeightComplex.EnvelopeFixed

namespace Q484.Height
open NumberField Q484.Local MvPolynomial

theorem vectorCoefficients {K : Type} [Field K] [NumberField K] (a : Fin 5 → K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      ∃ (f : FinitePlace F → ℝ) (g : InfinitePlace F → ℝ),
        (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ g v) ∧ (∀ s, coefficientCost s f g ≤ B) ∧
        (∀ (v : FinitePlace F) i, v (algebraMap K F (a i)) ≤ Real.exp (f v)) ∧
        (∀ (v : InfinitePlace F) i, v (algebraMap K F (a i)) ≤ Real.exp (g v)) := by
  classical
  let W : Fin 5 → Unit → MvPolynomial Unit K := fun i _ => C (a i)
  obtain ⟨_,_,B,_,hB,h⟩ := fixedW_envelope W
  refine ⟨B,hB,?_⟩
  intro F _ _ _
  obtain ⟨_,⟨f,g,hf,hg,fin,arch,cost⟩,_,_⟩ := h F
  have mem (i : Fin 5) : ∃ j t m, (MvPolynomial.map (algebraMap K F) (W j t)).coeff m =
      algebraMap K F (a i) := by
    exact ⟨i,(),0,by simp [W]⟩
  refine ⟨f,g,hf,hg,cost,fun v i => fin v _ (mem i),?_⟩
  intro v i
  rw [← InfinitePlace.norm_embedding_eq]
  exact arch v _ (mem i)

#print axioms vectorCoefficients
end Q484.Height

