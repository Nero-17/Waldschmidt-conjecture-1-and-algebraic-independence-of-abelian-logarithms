import Q484.Crystal.ExceptionFourWitness

namespace Q484.Crystal

theorem exceptionNeroRect {I K T : Type} [Fintype I] [DecidableEq I] [CommSemiring K]
    {A B : I → Type} [∀ i, Fintype (B i)] (M : ∀ i, Matrix (A i) (B i) K)
    (s : Finset T) (w : T → K) (f : T → ∀ i, A i → K)
    (hf : ∀ t ∈ s, ∀ i, ∃ u : B i → K, ∀ a, ∑ b, M i a b * u b = f t i a) :
    ∃ x : ((i : I) → B i) → K, ∀ a : (i : I) → A i,
      ∑ b : (i : I) → B i, (∏ i, M i (a i) (b i)) * x b =
        ∑ t ∈ s, (∏ i, f t i (a i)) * w t := by
  classical
  have full : ∀ t i, ∃ u : B i → K, t ∈ s → ∀ a, ∑ b, M i a b * u b = f t i a := by
    intro t i
    by_cases ht : t ∈ s
    · obtain ⟨u, hu⟩ := hf t ht i
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose u hu using full
  refine ⟨fun b => ∑ t ∈ s, (∏ i, u t i (b i)) * w t, ?_⟩
  intro a
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro t ht
  rw [← Finset.sum_mul]
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := B) (fun i j => M i (a i) j * u t i j)]
  simp only [fun i => hu t i ht (a i)]

#print axioms exceptionNeroRect
end Q484.Crystal
