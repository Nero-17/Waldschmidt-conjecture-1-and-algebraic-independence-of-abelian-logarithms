import Q484.Crystal.ExceptionNeroFixedUniqueClosure

namespace Q484.Crystal

theorem localImage23 {F D K : Type*} [Field F] [NormedField D] [NormedField K]
    (i : F →+* D) (d : D →+* K) (σ : F →+* K) (hi : DenseRange i)
    (hd : Continuous d) (hs : σ = d.comp i) (x : D) :
    d x ∈ NeroFirstCopy.fixedUniqueClosure σ := by
  change d x ∈ closure (Set.range σ)
  change x ∈ d ⁻¹' closure (Set.range σ)
  refine DenseRange.induction_on hi x (isClosed_closure.preimage hd) ?_
  intro a
  exact subset_closure ⟨a, by rw [hs]; rfl⟩

#print axioms localImage23
end Q484.Crystal
