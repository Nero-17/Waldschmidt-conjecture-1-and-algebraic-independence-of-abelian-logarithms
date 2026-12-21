import JQNRankQuot

namespace Q484.AddChange

theorem finite_power_divided_nodes {R K α : Type*} [CommRing R] [Field K]
    (f : R →+* K) (D : R) (hD : f D ≠ 0)
    (P : α → Ideal R) (cop : ∀ i j, i ≠ j → IsCoprime (P i) (P j))
    (m d : α → ℕ) (x : α → R) (s : Finset α)
    (factor : (∏ i ∈ s, P i ^ d i) = Ideal.span ({D} : Set R)) :
    ∃ z : R, ∀ u : K, (∃ t ∈ ∏ i ∈ s, P i ^ m i, u = f z / f D + f t) →
      ∃ w : R, u = f w / f D ∧ ∀ i ∈ s, w - x i ∈ P i ^ (m i + d i) := by
  obtain ⟨z, hz⟩ := crt_finite_power_coset P cop m d x s
  refine ⟨z, ?_⟩
  rintro u ⟨t, ht, rfl⟩
  refine ⟨z + D * t, ?_, (hz _).mpr ?_⟩
  · rw [map_add, map_mul, add_div, mul_div_cancel_left₀ _ hD]
  · simp only [add_sub_cancel_left, pow_add, Finset.prod_mul_distrib, factor]
    rw [mul_comm D t]
    exact Ideal.mul_mem_mul ht (Ideal.subset_span (Set.mem_singleton D))

end Q484.AddChange
