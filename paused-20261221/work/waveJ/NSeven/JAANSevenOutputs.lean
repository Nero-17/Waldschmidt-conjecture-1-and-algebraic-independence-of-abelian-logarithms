import JZNSevenOutputs
open Filter Topology
namespace Q484.AddGauss

theorem jaaNSeven_inverse_ball {V : Type*} [NormedAddCommGroup V] [IsUltrametricDist V]
    (F : V → V → V) (g e : V → V) (r : ℝ) (hr : 0 < r)
    (closed : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x y‖ ≤ r)
    (hg : g 0 = 0) (law : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → g (F x y) = g x + g y)
    (iso : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖g x - g y‖ = ‖x - y‖)
    (he : ContinuousAt e 0) (left : ∀ᶠ x in 𝓝 (0 : V), e (g x) = x)
    (right : ∀ᶠ x in 𝓝 (0 : V), g (e x) = x) :
    e 0 = 0 ∧ ∃ s : ℝ, 0 < s ∧ s < r ∧ ∀ x y, ‖x‖ ≤ s → ‖y‖ ≤ s →
      e (x+y) = F (e x) (e y) ∧ ‖e x - e y‖ = ‖x-y‖ := by
  have he0 : e 0 = 0 := by simpa only [hg] using left.self_of_nhds
  have ht : Tendsto e (𝓝 0) (𝓝 0) := by simpa only [ContinuousAt,he0] using he
  have hnear : ∀ᶠ z in 𝓝 (0 : V), ‖e z‖ ≤ r ∧ g (e z) = z := by
    filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : V) hr),right] with z hz h
    exact ⟨(show ‖e z‖ < r by simpa using hz).le,h⟩
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hnear
  have inside (z : V) (hz : ‖z‖ ≤ min δ r / 2) : ‖e z‖ ≤ r ∧ g (e z) = z := by
    apply hsub
    rw [Metric.mem_ball,dist_zero_right]
    linarith [min_le_left δ r]
  refine ⟨he0,min δ r / 2,by positivity,by linarith [min_le_right δ r],?_⟩
  intro x y hx hy
  obtain ⟨ax,bx⟩ := inside x hx
  obtain ⟨ay,by'⟩ := inside y hy
  obtain ⟨az,bz⟩ := inside (x+y) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy))
  constructor
  · have h := iso _ _ az (closed _ _ ax ay)
    rw [bz,law _ _ ax ay,bx,by',sub_self,norm_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp h.symm)
  · simpa only [bx,by'] using (iso _ _ ax ay).symm
end Q484.AddGauss
