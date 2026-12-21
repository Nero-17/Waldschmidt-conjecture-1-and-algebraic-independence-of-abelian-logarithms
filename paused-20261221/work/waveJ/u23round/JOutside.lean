import Mathlib

namespace Q484.U23

/-- At an unselected place, use the denominator witnesses for all entries. -/
theorem outside_integral_entries {K I J : Type*} [CommRing K]
    (O : Subring K) (q : ℕ) (samples : Finset J)
    (ξ : K) (coeff : J → K) (T : I → K) (sample : J → I → K)
    (hξ : ∃ d : K, ξ = 2 ^ q * d ∧ ∀ i, d * T i ∈ O)
    (hcoeff : ∀ j ∈ samples, ∃ d : K,
      coeff j = 2 ^ q * d ∧ ∀ i, d * sample j i ∈ O) :
    ∃ z : I → K, (∀ i, z i ∈ O) ∧ ∀ i,
      ξ * T i - ∑ j ∈ samples, coeff j * sample j i = 2 ^ q * z i := by
  classical
  obtain ⟨d, rfl, hd⟩ := hξ
  have h : ∀ j, ∃ b : K, j ∈ samples →
      coeff j = 2 ^ q * b ∧ ∀ i, b * sample j i ∈ O := by
    intro j
    by_cases hj : j ∈ samples
    · obtain ⟨b, hb⟩ := hcoeff j hj
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun hmem => (hj hmem).elim⟩
  choose b hb using h
  refine ⟨fun i => d * T i - ∑ j ∈ samples, b j * sample j i, ?_, ?_⟩
  · intro i
    exact O.sub_mem (hd i) (O.sum_mem fun j hj => (hb j hj).2 i)
  · intro i
    simp only [mul_sub, Finset.mul_sum, mul_assoc]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [(hb j hj).1, mul_assoc]

end Q484.U23
