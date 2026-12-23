import Mathlib
open Filter Topology Metric
namespace Q484.PackSeven

theorem n7_recovery039_uniform_radius
    {X L Y : Type} [PseudoMetricSpace X] [NormedAddCommGroup L] [Finite Y]
    (origin : X) (a : Y → X → L) (ha : ∀ i, ContinuousAt (a i) origin)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ closedBall origin r, ∀ i,
      ‖a i x - a i origin‖ < δ := by
  have h : ∀ᶠ x in 𝓝 origin, ∀ i, ‖a i x - a i origin‖ < δ := by
    apply eventually_all.mpr
    intro i
    have ht : Tendsto (a i) (𝓝 origin) (𝓝 (a i origin)) := ha i
    filter_upwards [ht.eventually (ball_mem_nhds _ hδ)] with x hx
    simpa only [mem_ball, dist_eq_norm] using hx
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro x hx
  exact hs (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hx) (half_lt_self hr)))

end Q484.PackSeven
