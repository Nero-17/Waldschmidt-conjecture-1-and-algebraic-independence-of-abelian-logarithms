import Q484.Refs25.TorsionClosed

namespace Q484.Local

/-- The geometric components can use different constants and dimensions.
The bound on each dimension is inherited from the same original closed set. -/
theorem fw_component_sum_of_base_dimension
    {ι : Type} (s : Finset ι) (a C : ι → ℕ) {d N : ℕ}
    (hN : 0 < N)
    {X : Type} [TopologicalSpace X]
    (hX : topologicalKrullDim X ≤ d)
    (ha : ∀ i ∈ s, (a i : WithBot ℕ∞) ≤ topologicalKrullDim X) :
    (∑ i ∈ s, C i * N ^ (2 * a i)) ≤ (∑ i ∈ s, C i) * N ^ (2 * d) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
  have h : (a i : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := (ha i hi).trans hX
  have had : a i ≤ d := by exact_mod_cast h
  exact Nat.pow_le_pow_right hN (Nat.mul_le_mul_left 2 had)

end Q484.Local
