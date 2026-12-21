import Mathlib

namespace Q484.Crystal

theorem transportTorsorUnit21 {R ι : Type*} [CommRing R] [Fintype ι]
    (d : ι → R) (hd : Ideal.span (Set.range d) = ⊤) (N : ℕ) :
    ∃ w : ι → R, ∑ k, w k * d k ^ N = 1 := by
  let J := Ideal.span (Set.range (fun k => d k ^ N))
  have h : Ideal.span (Set.range d) ≤ J.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact ⟨N, Ideal.subset_span ⟨k,rfl⟩⟩
  rw [hd] at h
  obtain ⟨n,hn⟩ := h (show (1 : R) ∈ (⊤ : Ideal R) from trivial)
  rw [one_pow] at hn
  exact Ideal.mem_span_range_iff_exists_fun.mp hn

#print axioms transportTorsorUnit21
end Q484.Crystal
