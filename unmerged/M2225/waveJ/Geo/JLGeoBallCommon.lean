import Ball

open NumberField Q484.Local Module
open scoped Classical
namespace Q484.Refs25

/-- At every finite place the narrowest of a finite family of compatible
balls suffices. The minimizing index may vary with the place. -/
theorem simultaneous_finite_ball_families (h : FanWan52)
    (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [Nonempty I]
    (s : Finset (FinitePlace K)) (center : I → FinitePlace K → K)
    (radius : I → FinitePlace K → ℝ) (c : InfinitePlace K → ℂ)
    (r : InfinitePlace K → ℝ)
    (hr : ∀ i, ∀ v ∈ s, ∃ b : K, b ≠ 0 ∧ v b = radius i v)
    (compat : ∀ v ∈ s, ∀ i j, radius i v ≤ radius j v →
      v (center i v - center j v) ≤ radius j v)
    (hc : ∀ w, w.IsReal → (c w).im = 0) (hp : ∀ w, 0 < r w)
    (ht : ballThreshold K ≤
      (∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) +
      ∑ v ∈ s, Real.log (Finset.univ.inf' Finset.univ_nonempty
        (fun i : I => radius i v)) / finrank ℚ K) :
    ∃ x : K, (∀ v ∉ s, v x ≤ 1) ∧
      (∀ i, ∀ v ∈ s, v (x - center i v) ≤ radius i v) ∧
      ∀ w : InfinitePlace K, ‖w.embedding x - c w‖ ≤ r w := by
  classical
  have pick (v : FinitePlace K) := Finset.exists_min_image
    (Finset.univ : Finset I) (fun i => radius i v) Finset.univ_nonempty
  choose idx _mem least using pick
  have he (v : FinitePlace K) :
      Finset.univ.inf' Finset.univ_nonempty (fun i : I => radius i v) =
        radius (idx v) v := by
    apply le_antisymm
    · exact Finset.inf'_le _ (Finset.mem_univ (idx v))
    · apply Finset.le_inf'
      exact least v
  simp only [he] at ht
  obtain ⟨x, outside, inside, arch⟩ := h K s (fun v => center (idx v) v)
    (fun v => radius (idx v) v) c r (fun v hv => hr (idx v) v hv) hc hp ht
  refine ⟨x, outside, ?_, arch⟩
  intro i v hv
  have le : radius (idx v) v ≤ radius i v := least v i (Finset.mem_univ _)
  have h₁ : v (x - center (idx v) v) ≤ radius i v := (inside v hv).trans le
  have h₂ := compat v hv (idx v) i le
  rw [← FinitePlace.norm_embedding_eq v, map_sub, ← dist_eq_norm] at h₁ h₂ ⊢
  exact (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le h₁ h₂)

#print axioms simultaneous_finite_ball_families
end Q484.Refs25
