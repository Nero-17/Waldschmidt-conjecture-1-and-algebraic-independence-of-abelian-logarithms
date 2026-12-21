import JPNSevenRadius

open Filter Topology Asymptotics
namespace Q484.AddGauss

theorem n7_strict_deriv_of_pair_bound
    {K E : Type*} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
    (f : E → E) (C : ℝ)
    (h : ∀ᶠ p in 𝓝 ((0 : E), (0 : E)),
      ‖f p.1 - f p.2 - (p.1 - p.2)‖ ≤
        C * max ‖p.1‖ ‖p.2‖ * ‖p.1 - p.2‖) :
    HasStrictFDerivAt f (ContinuousLinearMap.id K E) 0 := by
  change (fun p : E × E => f p.1 - f p.2 - (p.1 - p.2)) =o[𝓝 ((0 : E), (0 : E))]
    (fun p => p.1 - p.2)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have ht : Tendsto (fun p : E × E => C * max ‖p.1‖ ‖p.2‖)
      (𝓝 ((0 : E), (0 : E))) (𝓝 0) := by
    have hc : Continuous (fun p : E × E => C * max ‖p.1‖ ‖p.2‖) :=
      continuous_const.mul (continuous_fst.norm.max continuous_snd.norm)
    simpa using hc.tendsto ((0 : E), (0 : E))
  filter_upwards [h, ht.eventually (gt_mem_nhds hε)] with p hp hs
  exact hp.trans (mul_le_mul_of_nonneg_right (le_of_lt hs) (norm_nonneg _))

end Q484.AddGauss
