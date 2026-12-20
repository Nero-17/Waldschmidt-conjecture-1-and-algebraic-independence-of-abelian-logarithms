import JKGeoBall
import Ball

open NumberField Q484.Local Module
open scoped Classical

namespace Q484.Refs25

theorem finitePlace_recenter_iff {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) {center replacement : K} {radius : ℝ}
    (h : v (replacement - center) ≤ radius) (x : K) :
    v (x - replacement) ≤ radius ↔ v (x - center) ≤ radius := by
  rw [← FinitePlace.norm_embedding_eq v, map_sub, ← dist_eq_norm] at h
  rw [← FinitePlace.norm_embedding_eq v, map_sub, ← dist_eq_norm,
      ← FinitePlace.norm_embedding_eq v, map_sub, ← dist_eq_norm]
  exact closedBall_recenter_iff h _

theorem fanWan52_recenter_candidates {K : Type} [Field K] [NumberField K]
    (s : Finset (FinitePlace K)) (center replacement : FinitePlace K → K)
    (radius : FinitePlace K → ℝ) (c : InfinitePlace K → ℂ) (r : InfinitePlace K → ℝ)
    (h : ∀ v ∈ s, v (replacement v - center v) ≤ radius v) (x : K) :
    ((∀ v ∉ s, v x ≤ 1) ∧ (∀ v ∈ s, v (x - replacement v) ≤ radius v) ∧
      ∀ w : InfinitePlace K, ‖w.embedding x - c w‖ ≤ r w) ↔
    ((∀ v ∉ s, v x ≤ 1) ∧ (∀ v ∈ s, v (x - center v) ≤ radius v) ∧
      ∀ w : InfinitePlace K, ‖w.embedding x - c w‖ ≤ r w) := by
  exact and_congr Iff.rfl (and_congr (forall_congr' fun v =>
    forall_congr' fun hv => finitePlace_recenter_iff v (h v hv) x) Iff.rfl)

theorem fanWan52_of_center_family
    (allowed : ∀ (K : Type) [Field K] [NumberField K], FinitePlace K → Set K)
    (cover : ∀ (K : Type) [Field K] [NumberField K] (v : FinitePlace K)
      (a b : K), b ≠ 0 → ∃ y ∈ allowed K v, v (y - a) ≤ v b)
    (approx : ∀ (K : Type) [Field K] [NumberField K]
      (s : Finset (FinitePlace K)) (center : FinitePlace K → K)
      (radius : FinitePlace K → ℝ) (c : InfinitePlace K → ℂ) (r : InfinitePlace K → ℝ),
      (∀ v ∈ s, center v ∈ allowed K v) →
      (∀ v ∈ s, ∃ b : K, b ≠ 0 ∧ v b = radius v) →
      (∀ w, w.IsReal → (c w).im = 0) → (∀ w, 0 < r w) →
      ballThreshold K ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) +
        ∑ v ∈ s, Real.log (radius v) / finrank ℚ K →
      ∃ x : K, (∀ v ∉ s, v x ≤ 1) ∧ (∀ v ∈ s, v (x - center v) ≤ radius v) ∧
        ∀ w : InfinitePlace K, ‖w.embedding x - c w‖ ≤ r w) : FanWan52 := by
  intro K _ _ s center radius c r hv hc hr ht
  have aux : ∀ v : FinitePlace K, ∃ y : K, v ∈ s →
      y ∈ allowed K v ∧ v (y - center v) ≤ radius v := by
    intro v
    by_cases hs : v ∈ s
    · obtain ⟨b, hb, he⟩ := hv v hs
      obtain ⟨y, hy, hd⟩ := cover K v (center v) b hb
      exact ⟨y, fun _ => ⟨hy, he ▸ hd⟩⟩
    · exact ⟨0, fun h => (hs h).elim⟩
  choose replacement hreplacement using aux
  obtain ⟨x, hx⟩ := approx K s replacement radius c r
    (fun v hs => (hreplacement v hs).1) hv hc hr ht
  exact ⟨x, (fanWan52_recenter_candidates s center replacement radius c r
    (fun v hs => (hreplacement v hs).2) x).mp hx⟩

end Q484.Refs25
