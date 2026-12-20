import Mathlib

namespace Q484.Refs25

theorem closedBall_recenter_iff {F : Type*} [MetricSpace F] [IsUltrametricDist F]
    {center replacement : F} {radius : ℝ} (h : dist replacement center ≤ radius)
    (x : F) :
    dist x replacement ≤ radius ↔ dist x center ≤ radius := by
  constructor
  · intro hx
    exact (IsUltrametricDist.dist_triangle_max x replacement center).trans (max_le hx h)
  · intro hx
    exact (IsUltrametricDist.dist_triangle_max x center replacement).trans
      (max_le hx (by rwa [dist_comm center replacement]))

/-- Choose global centers separately at each finite place. The same centers
work for every prospective simultaneous approximation. -/
theorem finitePlaces_dense_recenter {K ι : Type*} [Nonempty K]
    {F : ι → Type*} [∀ v, MetricSpace (F v)] [∀ v, IsUltrametricDist (F v)]
    (s : Finset ι) (embed : ∀ v, K → F v) (dense : ∀ v, DenseRange (embed v))
    (center : ∀ v, F v) (radius : ι → ℝ) (hr : ∀ v ∈ s, 0 < radius v) :
    ∃ replacement : ι → K, ∀ v ∈ s, ∀ x : K,
      dist (embed v x) (embed v (replacement v)) ≤ radius v ↔
        dist (embed v x) (center v) ≤ radius v := by
  classical
  have h : ∀ v, ∃ y : K, v ∈ s → dist (embed v y) (center v) ≤ radius v := by
    intro v
    by_cases hv : v ∈ s
    · obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp (dense v) (center v) (radius v) (hr v hv)
      exact ⟨y, fun _ => by simpa only [dist_comm] using hy.le⟩
    · exact ⟨Classical.arbitrary K, fun hs => (hv hs).elim⟩
  choose replacement hreplacement using h
  exact ⟨replacement, fun v hv x =>
    closedBall_recenter_iff (hreplacement v hv) (embed v x)⟩

end Q484.Refs25
