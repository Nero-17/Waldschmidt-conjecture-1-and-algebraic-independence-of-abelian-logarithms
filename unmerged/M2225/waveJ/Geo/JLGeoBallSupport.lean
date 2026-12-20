import Ball

open NumberField Q484.Local Module
open scoped Classical

namespace Q484.Refs25

/-- It suffices to handle supports containing any prescribed finite set. -/
theorem fanWan52_of_support_superset
    (extra : ∀ (K : Type) [Field K] [NumberField K], Finset (FinitePlace K))
    (h : ∀ (K : Type) [Field K] [NumberField K],
      ∀ (s : Finset (FinitePlace K)) (center : FinitePlace K → K)
        (radius : FinitePlace K → ℝ) (c : InfinitePlace K → ℂ) (r : InfinitePlace K → ℝ),
        extra K ⊆ s →
        (∀ v ∈ s, ∃ b : K, b ≠ 0 ∧ v b = radius v) →
        (∀ w, w.IsReal → (c w).im = 0) → (∀ w, 0 < r w) →
        ballThreshold K ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) +
          ∑ v ∈ s, Real.log (radius v) / finrank ℚ K →
        ∃ x : K, (∀ v ∉ s, v x ≤ 1) ∧ (∀ v ∈ s, v (x - center v) ≤ radius v) ∧
          ∀ w : InfinitePlace K, ‖w.embedding x - c w‖ ≤ r w) : FanWan52 := by
  intro K _ _ s center radius c r hr hc hp ht
  let t := s ∪ extra K
  let center' : FinitePlace K → K := fun v => if v ∈ s then center v else 0
  let radius' : FinitePlace K → ℝ := fun v => if v ∈ s then radius v else 1
  have sub : s ⊆ t := fun _ hv => Finset.mem_union.mpr (Or.inl hv)
  have hr' : ∀ v ∈ t, ∃ b : K, b ≠ 0 ∧ v b = radius' v := by
    intro v _
    by_cases hv : v ∈ s
    · simpa only [radius', if_pos hv] using hr v hv
    · exact ⟨1, one_ne_zero, by simp [radius', hv]⟩
  have hs : (∑ v ∈ s, Real.log (radius v) / finrank ℚ K) =
      ∑ v ∈ t, Real.log (radius' v) / finrank ℚ K := by
    calc
      _ = ∑ v ∈ s, Real.log (radius' v) / finrank ℚ K := by
        apply Finset.sum_congr rfl
        intro v hv
        simp [radius', hv]
      _ = _ := Finset.sum_subset sub (by
        intro v _ hv
        simp [radius', hv])
  rw [hs] at ht
  obtain ⟨x, hx, hb, ha⟩ := h K t center' radius' c r
    (fun _ hv => Finset.mem_union.mpr (Or.inr hv)) hr' hc hp ht
  refine ⟨x, ?_, ?_, ha⟩
  · intro v hv
    by_cases hv' : v ∈ t
    · simpa [center', radius', hv] using hb v hv'
    · exact hx v hv'
  · intro v hv
    simpa [center', radius', hv] using hb v (sub hv)

end Q484.Refs25
