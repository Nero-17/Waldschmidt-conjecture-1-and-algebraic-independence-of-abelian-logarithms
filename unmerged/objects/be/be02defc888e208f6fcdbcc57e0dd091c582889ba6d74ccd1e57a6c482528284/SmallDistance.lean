import Mathlib

namespace Q484.Unnumbered20

/-- A nearest vector in the complex span supplies a single coefficient
family for all tensor coordinates, even at the closed error bound. -/
theorem small_distance {κ : Type} [Fintype κ] {n : ℕ}
    (a : Fin n → κ → ℤ) (x : κ → ℂ) {δ : ℝ}
    (h : Metric.infDist x
      (Submodule.span ℂ (Set.range fun j => fun i => (a j i : ℂ)) : Set (κ → ℂ)) ≤ δ) :
    ∃ s : Fin n → ℂ, ∀ i, ‖x i - ∑ j, s j * (a j i : ℂ)‖ ≤ δ := by
  classical
  let W := Submodule.span ℂ (Set.range fun j => fun i => (a j i : ℂ))
  change Metric.infDist x (W : Set (κ → ℂ)) ≤ δ at h
  obtain ⟨y,hy,he⟩ := W.isClosed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0,W.zero_mem⟩ x
  rw [he,dist_eq_norm] at h
  change y ∈ Submodule.span ℂ (Set.range fun j => fun i => (a j i : ℂ)) at hy
  obtain ⟨s,hs⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hy
  refine ⟨s,fun i => ?_⟩
  have hi : ∑ j, s j * (a j i : ℂ) = y i := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hs i
  rw [hi]
  exact (norm_le_pi_norm (x-y) i).trans h

#print axioms small_distance
end Q484.Unnumbered20
