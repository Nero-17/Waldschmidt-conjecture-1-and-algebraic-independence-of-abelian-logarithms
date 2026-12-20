import Q484.Rank.StructuralRank

namespace Q484.TenBridge

variable (k : Type*) [Field k] {E ι σ : Type*} [Field E] [Algebra k E]
    [Fintype σ]

/-- §10.3. A linearly independent family of flattened matrices preserves
the span of the coefficients. The empty family is allowed. -/
theorem coefficient_span_eq (x : ι → E) (b : σ → E) (M : σ → ι → k)
    (hM : LinearIndependent k M)
    (hx : ∀ i, x i = ∑ j, algebraMap k E (M j i) * b j) :
    Submodule.span k (Set.range b) = Submodule.span k (Set.range x) := by
  have he (i : ι) : x i = ∑ j, M j i • b j := by
    simp only [Algebra.smul_def, hx]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro φ hφ
    apply Fintype.linearIndependent_iff.mp hM (fun t => φ (b t)) _ j
    funext i
    have hz := (Submodule.mem_dualAnnihilator φ).mp hφ (x i)
      (Submodule.subset_span (Set.mem_range_self i))
    rw [he i, map_sum] at hz
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa only [map_smul, smul_eq_mul, mul_comm] using hz
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [he i]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

#print axioms coefficient_span_eq
end Q484.TenBridge
