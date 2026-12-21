import Mathlib
open Filter Topology
namespace Q484.PackSeven

theorem n7_closed_parameter_radius {V L K : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup L] [Fintype K] (Y : V → K → L)
    (hY : ∀ k, ContinuousAt (fun z => Y z k) 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : V, ‖z‖ ≤ r → ∀ k, ‖Y z k - Y 0 k‖ < δ := by
  have he : ∀ᶠ z in 𝓝 (0 : V), ∀ k, ‖Y z k - Y 0 k‖ < δ := by
    apply eventually_all.mpr
    intro k
    have h := (hY k).tendsto.eventually (Metric.ball_mem_nhds (Y 0 k) hδ)
    simpa only [Metric.mem_ball,dist_eq_norm] using h
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r / 2,half_pos hr,?_⟩
  intro z hz
  apply hball
  rw [Metric.mem_ball,dist_zero_right]
  exact hz.trans_lt (half_lt_self hr)

end Q484.PackSeven
