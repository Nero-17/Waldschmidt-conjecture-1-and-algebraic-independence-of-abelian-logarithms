import Q484.Crystal.ExceptionNeroFixedUniqueClosure

namespace Q484.Crystal.NeroFirstCopy

theorem localRoot23 {F K : Type*} [Field F] [NormedField K]
    (σ : F →+* K) (a : F) (π : K) (hπ : π ^ 2 = σ (a ^ 2)) :
    π ∈ fixedUniqueClosure σ := by
  have ha : σ a ∈ fixedUniqueClosure σ := (fixedUniqueClosureMap σ a).property
  rw [map_pow] at hπ
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hπ with h | h
  · exact h.symm ▸ ha
  · rw [h]
    exact (fixedUniqueClosure σ).neg_mem ha

#print axioms localRoot23

end Q484.Crystal.NeroFirstCopy
