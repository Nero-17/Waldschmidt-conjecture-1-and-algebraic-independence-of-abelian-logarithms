import Ball
open NumberField Q484.Local Module
open scoped Classical
namespace Q484.Refs25
def FanWan52Reduced : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
  ∀ (s : Finset (FinitePlace K)) (center : FinitePlace K → K)
    (radius : FinitePlace K → ℝ) (c : InfinitePlace K → ℂ) (r : InfinitePlace K → ℝ),
    (∀ v ∈ s, ¬ (radius v = 1 ∧ v (center v) ≤ 1)) →
    (∀ v ∈ s, ∃ b : K, b ≠ 0 ∧ v b = radius v) →
    (∀ w, w.IsReal → (c w).im = 0) → (∀ w, 0 < r w) →
    ballThreshold K ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) +
      ∑ v ∈ s, Real.log (radius v) / finrank ℚ K →
    ∃ x : K, (∀ v ∉ s, v x ≤ 1) ∧ (∀ v ∈ s, v (x - center v) ≤ radius v) ∧
      ∀ w : InfinitePlace K, ‖w.embedding x - c w‖ ≤ r w

theorem fanWan52_of_reduced (h : FanWan52Reduced) : FanWan52 := by
  intro K _ _ s center radius c r hr hc hp ht
  let t := s.filter fun v => ¬ (radius v = 1 ∧ v (center v) ≤ 1)
  have sub : t ⊆ s := Finset.filter_subset _ _
  have dropped : ∀ v ∈ s, v ∉ t → radius v = 1 ∧ v (center v) ≤ 1 := by
    intro v hv hn
    exact of_not_not fun hneg => hn (Finset.mem_filter.mpr ⟨hv, hneg⟩)
  have hs : (∑ v ∈ t, Real.log (radius v) / finrank ℚ K) =
      ∑ v ∈ s, Real.log (radius v) / finrank ℚ K := by
    apply Finset.sum_subset sub
    intro v hv hn
    rw [(dropped v hv hn).1, Real.log_one, zero_div]
  rw [← hs] at ht
  obtain ⟨x, hx, hb, ha⟩ := h K t center radius c r
    (fun _ hv => (Finset.mem_filter.mp hv).2) (fun v hv => hr v (sub hv)) hc hp ht
  refine ⟨x, fun v hv => hx v (fun hvt => hv (sub hvt)), ?_, ha⟩
  intro v hv
  by_cases hv' : v ∈ t
  · exact hb v hv'
  obtain ⟨he, hi⟩ := dropped v hv hv'
  rw [he, ← FinitePlace.norm_embedding_eq v, map_sub, ← dist_eq_norm]
  apply (IsUltrametricDist.dist_triangle_max _ 0 _).trans
  simpa only [dist_zero_right, dist_zero_left, FinitePlace.norm_embedding_eq] using
    (max_le (hx v hv') hi)

end Q484.Refs25
