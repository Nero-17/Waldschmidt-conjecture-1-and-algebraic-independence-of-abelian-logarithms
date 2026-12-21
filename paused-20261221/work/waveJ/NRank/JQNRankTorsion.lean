import JQNRankQuot

namespace Q484.AddChange

theorem divided_nodes {R K : Type*} [CommRing R] [Field K] (f : R →+* K)
    (d z : R) (hd : f d ≠ 0) (I U V : Ideal R) (x y : R)
    (crt : ∀ w, (w - x ∈ U ∧ w - y ∈ V) ↔ w - z ∈ Ideal.span ({d} : Set R) * I)
    (u : K) (hu : ∃ t ∈ I, u = f z / f d + f t) :
    ∃ w : R, w - x ∈ U ∧ w - y ∈ V ∧ u = f w / f d := by
  obtain ⟨t, ht, rfl⟩ := hu
  have hm : z + d * t - z ∈ Ideal.span ({d} : Set R) * I := by
    rw [add_sub_cancel_left]
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton d)) ht
  obtain ⟨hx, hy⟩ := (crt _).mpr hm
  refine ⟨z + d * t, hx, hy, ?_⟩
  rw [map_add, map_mul, add_div, mul_div_cancel_left₀ _ hd]

theorem divided_power_nodes {R K : Type*} [CommRing R] [Field K] (f : R →+* K)
    (d : R) (hd : f d ≠ 0) (I U V : Ideal R) (cop : IsCoprime U V)
    (a b : ℕ) (x y : R) (h : U ^ a * V ^ b = Ideal.span ({d} : Set R) * I) :
    ∃ z : R, ∀ u : K, (∃ t ∈ I, u = f z / f d + f t) →
      ∃ w : R, w - x ∈ U ^ a ∧ w - y ∈ V ^ b ∧ u = f w / f d := by
  obtain ⟨z, hz⟩ := crt_power_coset U V cop a b x y
  rw [h] at hz
  exact ⟨z, divided_nodes f d z hd I (U ^ a) (V ^ b) x y hz⟩

end Q484.AddChange