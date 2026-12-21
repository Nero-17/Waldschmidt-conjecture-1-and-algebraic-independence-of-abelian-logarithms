import Mathlib
open Filter Topology Asymptotics
namespace Q484.AddGauss
variable {K E : Type*} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
theorem n7_quad_little_o (f : E → E) (C : ℝ)
    (h : ∀ᶠ z in 𝓝 (0 : E), ‖f z - z‖ ≤ C * ‖z‖ ^ 2) :
    (fun z => f z - z) =o[𝓝 (0 : E)] (fun z => z) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have ht : Tendsto (fun z : E => C * ‖z‖) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun z : E => C * ‖z‖) := continuous_const.mul continuous_id.norm
    simpa using hc.tendsto 0
  filter_upwards [h, ht.eventually (gt_mem_nhds hε)] with z hz hs
  exact hz.trans (by rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_of_lt hs) (norm_nonneg _))
theorem n7_quad_identity_deriv (f : E → E) (C : ℝ)
    (h : ∀ᶠ z in 𝓝 (0 : E), ‖f z - z‖ ≤ C * ‖z‖ ^ 2) :
    HasFDerivAt f (ContinuousLinearMap.id K E) 0 := by
  have h0 : f 0 = 0 := by simpa using h.self_of_nhds
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simpa [h0] using n7_quad_little_o f C h
end Q484.AddGauss
