import JTNSevenDomain
import JTNSevenCoord

open Filter Topology Q484.Main
namespace Q484.AddGauss

variable {L V : Type*} [NontriviallyNormedField L] [NormedAddCommGroup V]
  [NormedSpace L V] [IsUltrametricDist V] {q : L} {f : V → V} {C r : ℝ}

theorem n7_iterates_uniform_remainder (hC : 0 ≤ C) (hr : C * r < ‖q‖)
    (hq : ‖q‖ < 1) (hf : ∀ z, ‖z‖ ≤ r → ‖f z - q • z‖ ≤ C * ‖z‖ ^ 2)
    {z : V} (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖(q ^ n)⁻¹ • f^[n] z - z‖ ≤ C / ‖q‖ * ‖z‖ ^ 2 := by
  simpa only [pow_zero, inv_one, one_smul, Function.iterate_zero_apply] using
    n7_quad_steps q hq.le (fun k => (q ^ k)⁻¹ • f^[k] z) z (C / ‖q‖)
      (div_nonneg hC (norm_nonneg q)) (jtNSeven_normalized_step hC hr hq hf hz) n

theorem n7_iterates_limit_deriv (hC : 0 ≤ C) (hr : C * r < ‖q‖) (hr0 : 0 < r)
    (hq : ‖q‖ < 1) (hf : ∀ z, ‖z‖ ≤ r → ‖f z - q • z‖ ≤ C * ‖z‖ ^ 2)
    (g : V → V)
    (lim : ∀ᶠ z in 𝓝 (0 : V), Tendsto (fun n : ℕ => (q ^ n)⁻¹ • f^[n] z)
      atTop (𝓝 (g z))) : HasFDerivAt g (ContinuousLinearMap.id L V) 0 := by
  apply n7_scaled_limit_deriv q (fun n => f^[n]) g (C / ‖q‖) lim
  filter_upwards [Metric.ball_mem_nhds (0 : V) hr0] with z hz
  have hz' : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  exact Eventually.of_forall (n7_iterates_uniform_remainder hC hr hq hf hz'.le)

end Q484.AddGauss
